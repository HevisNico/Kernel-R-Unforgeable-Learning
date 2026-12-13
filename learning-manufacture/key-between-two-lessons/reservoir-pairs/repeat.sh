#!/bin/sh
# Compare every reproducible transcript and exercise fresh process runs.
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d ./run.XXXXXXXX)
trap 'rm -f "$work"/*.txt && rmdir "$work"' EXIT
reproduce () {
    out=$1
    shift
    "$@" > "$work/$out.txt"
    diff -u "$out.txt" "$work/$out.txt"
    printf 'PASS  %s\n' "$out"
}
reproduce checks python3 -B check.py
reproduce six python3 -B six.py
reproduce bounded python3 -B bounded.py
reproduce channel python3 -B channel.py
reproduce live python3 -B live.py
reproduce live-amplified python3 -B live.py --amplified
if [ "$#" -gt 0 ]; then
    reproduce reference python3 -B reference.py "$1"
fi
