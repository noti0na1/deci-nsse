# Build the paper and notes with latexmk. Use "make upper" or "make lower" for one note.
MAIN    := main
UPPER   := upper-bound
LOWER   := lower-bound
OUT     := ../output/pdf
LATEXMK := latexmk
FLAGS   := -pdf -interaction=nonstopmode -halt-on-error -file-line-error

.PHONY: all upper lower watch clean distclean

all: $(MAIN).pdf upper lower

$(MAIN).pdf: $(MAIN).tex macros.tex refs.bib $(wildcard sections/*.tex) $(wildcard figures/*.tex)
	$(LATEXMK) $(FLAGS) $(MAIN).tex

upper: $(OUT)/$(UPPER).pdf

lower: $(OUT)/$(LOWER).pdf

$(OUT)/$(UPPER).pdf: sections/upper-bound.tex sections/signed-paths.tex
$(OUT)/$(LOWER).pdf: sections/lower-bound.tex sections/signed-encoding.tex

$(OUT)/%.pdf: %.tex
	$(LATEXMK) $(FLAGS) -outdir=.build $<
	mkdir -p $(OUT)
	cp .build/$*.pdf $@

watch:
	$(LATEXMK) $(FLAGS) -pvc $(MAIN).tex

clean:
	$(LATEXMK) -c $(MAIN).tex
	$(LATEXMK) -outdir=.build -C $(UPPER).tex $(LOWER).tex
	rm -f $(MAIN).bbl $(MAIN).run.xml comment.cut

distclean: clean
	$(LATEXMK) -C $(MAIN).tex
	rm -f $(OUT)/$(UPPER).pdf $(OUT)/$(LOWER).pdf
