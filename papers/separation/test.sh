#!/bin/sh
set -eu
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
actual=$(mktemp ./actual.XXXXXX)
trap 'rm -f "$actual"' EXIT
python3 -IB check.py > "$actual"
python3 -IB check_tiles.py >> "$actual"
diff -u checks.txt "$actual"
cat "$actual"
