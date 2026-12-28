#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d ./verify.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
export PYTHONDONTWRITEBYTECODE=1
python3 check.py > "$work/actual.txt"
python3 protocols.py >> "$work/actual.txt"
diff -u checks.txt "$work/actual.txt"
echo "All finite checks match checks.txt."
