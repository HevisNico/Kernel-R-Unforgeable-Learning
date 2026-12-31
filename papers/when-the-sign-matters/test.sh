#!/bin/sh
set -eu
cd "$(dirname "$0")"
out="$(mktemp ./check-output.XXXXXX)"
trap 'rm -f "$out"' EXIT
python3 check.py > "$out"
diff -u checks.txt "$out"
cat "$out"
