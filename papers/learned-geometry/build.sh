#!/bin/sh
set -eu
cd "$(dirname "$0")"
for pass in 1 2; do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex > paper-build.log || {
        tail -40 paper-build.log
        exit 1
    }
done
grep 'Output written' paper.log
if grep -E 'Overfull|^!|Missing character' paper.log; then
    exit 1
fi
