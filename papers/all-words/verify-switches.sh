#!/bin/sh
set -eu
cd "$(dirname "$0")"
temp=$(mktemp ./switches.XXXXXX)
trap 'rm -f "$temp"' EXIT
for test in supports tileproof matching; do
    echo "$test" >> "$temp"
    python3 -B "$test.py" >> "$temp"
done
diff -u switches-checks.txt "$temp"
echo "Finite checks agree with switches-checks.txt."
