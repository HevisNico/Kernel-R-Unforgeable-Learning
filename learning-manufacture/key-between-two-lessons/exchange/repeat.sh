#!/bin/sh
# Verify the published reductions and finite arguments without a PDK.
set -eu
cd "$(dirname "$0")"
sha256sum --quiet --check SHA256SUMS.txt
log=$(mktemp ./exchange.XXXXXXXX)
trap 'rm -f "$log"' EXIT
python3 -B check.py > "$log"
python3 -B budget.py >> "$log"
python3 -B posterior.py >> "$log"
python3 -B dither.py >> "$log"
diff -u results.txt "$log"
python3 -B -c 'from pathlib import Path
from diagram import figure
assert figure() == Path("common.svg").read_text()'
cat "$log"
