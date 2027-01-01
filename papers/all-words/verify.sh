#!/bin/sh
set -eu
cd "$(dirname "$0")"
temp=$(mktemp ./all-words.XXXXXX)
trap 'rm -f "$temp"' EXIT
for test in constants host planar spheres tails cores fanout layers traces; do
    echo "$test" >> "$temp"
    python3 -B "$test.py" >> "$temp"
done
diff -u checks.txt "$temp"
echo "Finite checks agree with checks.txt."
