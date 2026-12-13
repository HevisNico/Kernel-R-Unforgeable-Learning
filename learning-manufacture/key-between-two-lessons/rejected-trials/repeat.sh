#!/bin/sh
# Compare standalone transcripts. A trusted PR 64 checkout enables the other checks.
set -eu
[ "$#" -le 1 ] || { echo "Pass at most one checkout root."; exit 2; }
if [ "$#" -eq 1 ]; then
    root=$(cd "$1" && pwd)
    ref="$root/learning-manufacture/key-between-two-lessons"
fi
cd "$(dirname "$0")"
sha256sum --quiet --check SHA256SUMS.txt
work=$(mktemp -d ./test.XXXXXXXX)
trap 'rm -f "$work/current" && rmdir "$work"' EXIT
compare () {
    name=$1
    shift
    python3 -B "$@" > "$work/current"
    diff -u "$name.txt" "$work/current"
    printf 'PASS  %s\n' "$name"
}
compare certificate certificate.py
compare checks check.py
compare tiny tiny.py
compare trials trials.py
if [ "$#" -eq 1 ]; then
    compare reference trials.py "$ref"
    compare power power.py "$ref"
    compare processes processes.py "$ref"
fi
