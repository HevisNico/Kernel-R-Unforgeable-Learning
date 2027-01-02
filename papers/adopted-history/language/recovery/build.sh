#!/bin/sh
# Build the manuscript using a TeX Live installation with pdfLaTeX.
set -eu
cd "$(dirname "$0")"
for pass in 1 2
do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
done
