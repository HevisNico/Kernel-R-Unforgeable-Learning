#!/bin/sh
set -eu
cd "$(dirname "$0")"
for paper in paper circuits promise sharing active joint grouping beyond switches routing; do
    for pass in 1 2; do
        pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error "$paper.tex" > "$paper.build.log" || {
            tail -40 "$paper.build.log"
            exit 1
        }
    done
    if grep -E 'Overfull|^!|Warning:|Missing character' "$paper.log"; then
        exit 1
    fi
    grep 'Output written' "$paper.log"
done
