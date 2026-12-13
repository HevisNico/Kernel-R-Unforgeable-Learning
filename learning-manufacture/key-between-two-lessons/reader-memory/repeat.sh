#!/bin/sh
# Run from a trusted checkout of this branch. No network access or optional data.
set -eu
cd "$(dirname "$0")"
sha256sum --quiet --check SHA256SUMS.txt
work=$(mktemp -d ./test.XXXXXXXX)
trap 'rm -f "$work/current" && rmdir "$work"' EXIT
for suite in readout memory linear_check stream early early_bounds early_stream; do
    python3 -B "$suite.py" > "$work/current"
    diff -u "$suite.txt" "$work/current"
    printf 'PASS  %s\n' "$suite"
done
