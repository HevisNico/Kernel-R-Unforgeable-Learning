#!/bin/sh
set -eu
cd "$(dirname "$0")"
temp=$(mktemp ./repeated-recall.XXXXXX)
trap 'rm -f "$temp"' EXIT
for test in enclosures.py timing.py families.py thresholds.py disclosure.py persistence.py; do
    python3 -B "$test" >> "$temp"
done
diff -u checks.txt "$temp"
echo "Finite checks agree with checks.txt."
