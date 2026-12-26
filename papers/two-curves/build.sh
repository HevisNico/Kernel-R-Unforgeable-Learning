#!/bin/sh
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH="${SOURCE_DATE_EPOCH:-1798070400}"
for pass in 1 2; do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex > build.log || {
        tail -40 build.log
        exit 1
    }
done
if grep -E 'Overfull|^!|Warning:|Missing character|^pdfTeX warning' paper.log; then
    exit 1
fi
grep 'Output written' paper.log
