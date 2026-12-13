#!/bin/sh
# With a trusted checkout root, also exercise the pinned six-reader code.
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
compare checks checks.py
compare budget budget.py
compare standalone replay.py
if [ "$#" -eq 1 ]; then
    compare replay replay.py "$ref"
    compare fresh replay.py "$ref" --fresh
fi
