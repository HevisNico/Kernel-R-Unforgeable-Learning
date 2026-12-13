#!/bin/sh
# One fresh libngspice invocation per case. Provide local pinned inputs.
set -eu
if [ "$#" -ne 3 ]; then
    echo "Usage: sh simulate.sh path/to/research/circuit path/to/pdk new-output-directory"
    exit 2
fi
cell=$(cd "$1" && pwd)
pdk=$(cd "$2" && pwd)
mkdir "$3"
out=$(cd "$3" && pwd)
cd "$(dirname "$0")"
sha256sum --quiet --check SHA256SUMS.txt
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 OMP_THREAD_LIMIT=1
export cell pdk out
python3 -B design.py > "$out/plan"
python3 -B -c 'from inputs import RUNS
for mode, seed in RUNS:
    print(mode, seed)' > "$out/common-plan"
simulate_cases() {
    xargs -P "${JOBS:-1}" -n 2 sh -c '
        echo "$0 $1 $2"
        file="$out/$1-$2"
        python3 -Bu "$0" "$cell" "$pdk" "$1" "$2" "$file.npz" \
          > "$file.log" 2>&1 || { cat "$file.log"; exit 1; }
        cat "$file.log"
    ' "$1" < "$2"
}
simulate_cases experiment.py "$out/plan"
simulate_cases common.py "$out/common-plan"
python3 -B reduce.py "$out"
python3 -B shared_trace.py "$out"
python3 -B check.py "$out"
python3 -B dither.py "$out"
