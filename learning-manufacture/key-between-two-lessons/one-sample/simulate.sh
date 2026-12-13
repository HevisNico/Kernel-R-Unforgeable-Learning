#!/bin/sh
# Replay the seven coupled decks in separate processes, no model downloads.
set -eu
if [ "$#" -ne 3 ]; then
    echo "Usage: sh simulate.sh path/to/research/circuit path/to/pdk new-output-directory"
    exit 2
fi
circuit=$(cd "$1" && pwd)
pdk=$(cd "$2" && pwd)
mkdir "$3"
out=$(cd "$3" && pwd)
cd "$(dirname "$0")"
sha256sum --quiet --check SHA256SUMS.txt
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 OMP_THREAD_LIMIT=1
python3 -B -c 'from plan import RUNS
print(*RUNS, sep="\n")' > "$out/plan.txt"
while read -r name; do
    echo "$name"
    python3 -Bu circuit.py "$circuit" "$pdk" "$name" "$out/$name.npz" \
      > "$out/$name.log" 2>&1 || { cat "$out/$name.log"; exit 1; }
    cat "$out/$name.log"
done < "$out/plan.txt"
python3 -B trace.py "$out"
python3 -B replay.py "$out"
python3 -B diagram.py "$out"
