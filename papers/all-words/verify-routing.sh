#!/bin/sh
set -eu
cd "$(dirname "$0")"
temp=$(mktemp ./routing.XXXXXX)
trap 'rm -f "$temp"' EXIT
for test in routes spaces tagged; do
    echo "$test" >> "$temp"
    python3 -B "$test.py" >> "$temp"
done
diff -u routing-checks.txt "$temp"
echo "Finite checks agree with routing-checks.txt."
