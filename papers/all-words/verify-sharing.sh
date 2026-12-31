#!/bin/sh
set -eu
cd "$(dirname "$0")"
temp=$(mktemp ./shared.XXXXXX)
trap 'rm -f "$temp"' EXIT
for test in sharing disks tables; do
    echo "$test" >> "$temp"
    python3 -B "$test.py" >> "$temp"
done
diff -u sharing-checks.txt "$temp"
echo "Finite checks agree with sharing-checks.txt."
