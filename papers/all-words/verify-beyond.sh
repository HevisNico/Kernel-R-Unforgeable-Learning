#!/bin/sh
set -eu
cd "$(dirname "$0")"
temp=$(mktemp ./beyond.XXXXXX)
trap 'rm -f "$temp"' EXIT
for test in twopass crossings minima; do
    echo "$test" >> "$temp"
    python3 -B "$test.py" >> "$temp"
done
diff -u beyond-checks.txt "$temp"
echo "Finite checks agree with beyond-checks.txt."
