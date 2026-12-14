#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
pdflatex -interaction=nonstopmode -halt-on-error OptConstants6a.tex
pdflatex -interaction=nonstopmode -halt-on-error OptConstants6a.tex
rm -f OptConstants6a.aux OptConstants6a.log OptConstants6a.out
echo "Built $(pwd)/OptConstants6a.pdf"
