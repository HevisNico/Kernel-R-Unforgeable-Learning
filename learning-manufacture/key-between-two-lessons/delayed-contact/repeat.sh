#!/bin/sh
set -eu
[ "$#" -eq 2 ] || { echo "Pass the UL and kernel-R roots, in that order."; exit 2; }
ul=$(cd "$1" && pwd)
kr=$(cd "$2" && pwd)
cd "$(dirname "$0")"
sha256sum --quiet --check SHA256SUMS.txt
d="$ul/learning-manufacture/key-between-two-lessons"
work=$(mktemp -d ./check.XXXXXXXX)
trap 'rm -f "$work"/actual && rmdir "$work"' EXIT
check () {
    out=$1
    shift
    python3 -B "$@" > "$work/actual"
    diff -u "$out.txt" "$work/actual"
    printf 'PASS  %s\n' "$out"
}
check certificate certificate.py
check ../one-batch/one_batch ../one-batch/one_batch.py
check native native_check.py "$d/private-sum"
check traces traces.py "$d/reservoir-pairs"
check readers readers.py "$d/reservoir-pairs"
check replay replay.py "$kr/research/circuit/results"
check transfer transfer.py "$kr/research/circuit"
check midpoint midpoint.py "$kr/research/circuit"
