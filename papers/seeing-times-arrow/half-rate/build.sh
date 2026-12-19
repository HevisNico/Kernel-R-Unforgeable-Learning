#!/bin/sh
set -eu
for target in paper extensions; do
    for run in 1 2; do
        pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error "$target.tex" > "$target.build.log" || { tail -32 "$target.build.log"; exit 1; }
    done
    grep -E 'Overfull|^!|Warning|Output written' "$target.build.log" || true
done
