export SOURCE_DATE_EPOCH = 1767225600
export FORCE_SOURCE_DATE = 1

TEXSHELL ?= nix develop .\#manuscript --command
PDFLATEX ?= $(TEXSHELL) pdflatex -interaction=nonstopmode -halt-on-error
PDFSHELL ?= nix develop .\#manuscript-pdf --command
UV ?= uv
SOURCE := main.tex

.PHONY: all check verify verify-formal verify-sources verify-diagnostics manuscript illustrated visual visual-check clean

all: verify verify-formal manuscript illustrated visual

check: verify verify-formal verify-sources manuscript

verify:
	python3 verification/verify.py --check

verify-formal:
	python3 lean/verification/check_formal_artifact.py --source-only

verify-sources:
	$(UV) run --frozen python verification/evidence/ten_mode_metastability.py --check
	python3 verification/evidence/ten_mode_metastability_replay.py
	$(UV) run --frozen python verification/evidence/six_mode_dodecahedron.py --check
	python3 verification/evidence/six_mode_dodecahedron_replay.py
	python3 verification/evidence/paley25_binary_states.py --check
	python3 verification/evidence/paley25_binary_states_replay.py

verify-diagnostics:
	$(UV) run --frozen python verification/evidence/numerical_diagnostics.py

manuscript:
	$(PDFLATEX) $(SOURCE)
	$(PDFLATEX) $(SOURCE)
	$(PDFLATEX) $(SOURCE)

illustrated:
	$(PDFLATEX) main_illustrated.tex
	$(PDFLATEX) main_illustrated.tex

# Nix sets its own epoch when entering the shell. Pass the paper's epoch to TeX.
visual visual-check: TEXSHELL += env SOURCE_DATE_EPOCH=$(SOURCE_DATE_EPOCH) FORCE_SOURCE_DATE=$(FORCE_SOURCE_DATE)
visual visual-check:
	@set -eu; \
	build=$$(mktemp -d); trap 'rm -rf "$$build"' EXIT; \
	mkdir -p "$$build/visual_proof/pages"; \
	$(PDFLATEX) -output-directory="$$build/visual_proof" visual_proof/noise_visual_proof.tex; \
	$(PDFLATEX) -output-directory="$$build/visual_proof" visual_proof/noise_visual_proof.tex; \
	$(PDFSHELL) pdftoppm -r 180 -png "$$build/visual_proof/noise_visual_proof.pdf" "$$build/visual_proof/pages/page"; \
	set -- "$$build/visual_proof/pages"/page-*.png; test "$$#" -eq 6; \
	if [ "$@" = visual-check ]; then \
		cmp "$$build/visual_proof/noise_visual_proof.pdf" visual_proof/noise_visual_proof.pdf; \
		diff -qr "$$build/visual_proof/pages" visual_proof/pages; \
	else \
		cp "$$build/visual_proof/noise_visual_proof.pdf" visual_proof/; \
		mkdir -p visual_proof/pages; \
		rm -f visual_proof/pages/page-*.png; \
		cp "$$@" visual_proof/pages/; \
	fi

clean:
	rm -f main.aux main.log main.out main.toc main_illustrated.aux main_illustrated.log main_illustrated.out main_illustrated.toc visual_proof/noise_visual_proof.aux visual_proof/noise_visual_proof.log visual_proof/noise_visual_proof.out
