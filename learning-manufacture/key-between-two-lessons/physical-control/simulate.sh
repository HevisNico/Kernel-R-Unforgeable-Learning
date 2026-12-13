#!/bin/sh
# Regenerate in a new directory. No models are downloaded or changed here.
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
python3 -B inventory.py "$circuit" "$pdk" > "$out/devices.csv"
diff -u devices.csv "$out/devices.csv"
python3 -B cases.py > "$out/plan.txt"
set -f
while read -r name args; do
    echo "$name"
    # The plan contains only unquoted identifiers, numeric settings and flags.
    # Each deck needs a fresh shared-library process.
    python3 -Bu bench.py "$circuit" "$pdk" $args --output "$out/$name.npz" \
      > "$out/$name.log" 2>&1 || { cat "$out/$name.log"; exit 1; }
    cat "$out/$name.log"
done < "$out/plan.txt"
python3 -B measure.py "$out" "$out"
python3 -B check.py "$out" > "$out/results.txt"
python3 -B figure.py "$out"
cat "$out/results.txt"
