#!/bin/sh
set -eu
cd "$(dirname "$0")"
temp=$(mktemp ./joint.XXXXXX)
trap 'rm -f "$temp"' EXIT
for test in frozen splice churn packets; do
    echo "$test" >> "$temp"
    python3 -B "$test.py" >> "$temp"
done
diff -u joint-checks.txt "$temp"
echo "Finite checks agree with joint-checks.txt."
