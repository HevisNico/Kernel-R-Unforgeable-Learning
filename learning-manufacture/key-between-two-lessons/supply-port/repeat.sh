#!/bin/sh
# The default checks use the Python standard library. The optional waveform
# replay also uses NumPy and the trusted, pinned staggered-contact directory.
set -eu
case "$#" in
0) ;;
2) base=$(cd "$1" && pwd)
   waves=$(cd "$2" && pwd) ;;
*) echo "Use no arguments or pass staggered-contact and the waveform directory"; exit 2 ;;
esac
cd "$(dirname "$0")"
sha256sum --quiet --check SHA256SUMS.txt
export OPENBLAS_NUM_THREADS=1
work=$(mktemp -d ./test.XXXXXXXX)
trap 'rm -f "$work/current" "$work/events.csv" "$work/matched.csv" "$work/periods.csv" && rmdir "$work"' EXIT
check() {
    expected=$1
    shift
    python3 -B "$@" > "$work/current"
    diff -u "$expected.txt" "$work/current"
    printf 'PASS  %s\n' "$expected"
}
check budget budget.py
check cycle cycle.py "$work/events.csv"
cmp events.csv "$work/events.csv"
check summary summary.py
if [ "$#" -eq 2 ]; then
    (cd "$waves" && sha256sum --quiet --check -) < waves.sha256
    check observe observe.py "$base" "$waves" "$work"
    cmp periods.csv "$work/periods.csv"
    cmp matched.csv "$work/matched.csv"
fi
