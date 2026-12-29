#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ "$#" -eq 0 ]; then
    set -- paper priority cycles movie clock bridge
fi
for doc in "$@"; do
    case "$doc" in
        paper|priority|cycles|movie|clock|bridge) ;;
        *) echo "Use sh build.sh [paper] [priority] [cycles] [movie] [clock] [bridge]" >&2; exit 2 ;;
    esac
    for pass in 1 2; do
        pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error "$doc.tex" > "$doc-build.log" || {
            tail -40 "$doc-build.log"
            exit 1
        }
    done
    if grep -E 'Overfull|^!|Warning:|Missing character' "$doc.log"; then
        exit 1
    fi
    grep 'Output written' "$doc.log"
done
