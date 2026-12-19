#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake/paper
export SOURCE_DATE_EPOCH=1797552000
pandoc edge_proof.md --standalone -V geometry:margin=23mm -V papersize=a4 -V fontsize=11pt \
  -V 'header-includes=\AtBeginDocument{\hypersetup{pdfauthor={Grigory I. Rubtsov},pdftitle={Two-step contraction for proper five-colorings of the square lattice}}}' \
  -V colorlinks -V urlcolor=teal -V linkcolor=teal \
  -V 'header-includes=\setlength{\emergencystretch}{2em}' -o .lake/paper/edge_proof.tex
for pass in 1 2; do
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory .lake/paper .lake/paper/edge_proof.tex >.lake/paper/pdf.log
done
cp .lake/paper/edge_proof.tex edge_proof.tex
cp .lake/paper/edge_proof.pdf edge_proof.pdf
