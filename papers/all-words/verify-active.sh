#!/bin/sh
set -eu
cd "$(dirname "$0")"
temp=$(mktemp ./active.XXXXXX)
trap 'rm -f "$temp"' EXIT
for test in active dictionary core thresholds; do
    echo "$test" >> "$temp"
    python3 -B "$test.py" >> "$temp"
done
diff -u active-checks.txt "$temp"
echo "Finite checks agree with active-checks.txt."
