export SOURCE_DATE_EPOCH = 1798243200
export FORCE_SOURCE_DATE = 1

.PHONY: pdf check
pdf:
	mkdir -p build
	cd paper && latexmk -g -pdf -halt-on-error -interaction=nonstopmode -outdir=../build weight.tex
	cp build/weight.pdf paper/weight.pdf

check:
	python3 -B check.py $(LEAN)
