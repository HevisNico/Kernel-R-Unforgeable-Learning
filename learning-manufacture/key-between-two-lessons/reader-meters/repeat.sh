#!/bin/sh
# Use no arguments for the standalone proof checks. Pass the original
# key-between-two-lessons directory to run the pinned integration as well.
set -eu
case "$#" in
    0) ;;
    1) base=$(cd "$1" && pwd) ;;
    *) echo "Use no arguments or a trusted PR 64 source directory" >&2; exit 2 ;;
esac
cd "$(dirname "$0")"
sha256sum --quiet --check SHA256SUMS.txt
work=$(mktemp -d ./test.XXXXXXXX)
trap 'rm -f "$work/current" && rmdir "$work"' EXIT
check() {
    expected=$1
    shift
    python3 -B "$@" > "$work/current"
    diff -u "$expected.txt" "$work/current"
    printf 'PASS  %s\n' "$expected"
}
check bounds bounds.py
check checks checks.py
if [ "$#" -eq 1 ]; then
    check pr64 checks.py --pr64 "$base"
fi
