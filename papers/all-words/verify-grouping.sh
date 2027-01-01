#!/bin/sh
set -eu
cd "$(dirname "$0")"
temp=$(mktemp ./grouping.XXXXXX)
trap 'rm -f "$temp"' EXIT
for test in pivots catalogue exchanges; do
    echo "$test" >> "$temp"
    python3 -B "$test.py" >> "$temp"
done
diff -u grouping-checks.txt "$temp"
echo "Finite checks agree with grouping-checks.txt."
