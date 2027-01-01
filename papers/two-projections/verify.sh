#!/bin/sh
set -eu
cd "$(dirname "$0")"
temp=$(mktemp ./two-projections.XXXXXX)
trap 'rm -f "$temp"' EXIT
for test in projections charges pins disks width guards; do
    echo "$test" >> "$temp"
    python3 -B "$test.py" >> "$temp"
done
diff -u checks.txt "$temp"
echo "Finite checks agree with checks.txt."
