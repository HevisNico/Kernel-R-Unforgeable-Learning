#!/bin/sh
# Compare the arithmetic, channel and six-reader transcripts.
set -eu
cd "$(dirname "$0")"
sha256sum --quiet --check SHA256SUMS.txt
work=$(mktemp -d ./check.XXXXXXXX)
trap 'rm -f "$work/actual" && rmdir "$work"' EXIT
check () {
    out=$1
    shift
    python3 -B "$@" > "$work/actual"
    diff -u "$out.txt" "$work/actual"
    printf 'PASS  %s\n' "$out"
}
check one_batch one_batch.py
check channel-check check_channel.py
check run compare.py ../reservoir-pairs
