#!/bin/sh
set -eu
cd "$(dirname "$0")"
for pass in 1 2
do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex
done
if grep -E 'Overfull|undefined references|Citation .* undefined|multiply defined' paper.log
then
    exit 1
fi
