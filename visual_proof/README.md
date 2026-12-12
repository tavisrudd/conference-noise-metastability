# Visual companion

Visual companion with a cover and five plates (`noise_visual_proof.tex`, `noise_visual_proof.pdf`)
to *Noise Chooses Six States: Barrierless Switching of Ten Kuramoto Oscillators*
(`../main.tex`). Rebuild from the parent paper directory with `make visual`, which also renders the
pages as 180 dpi PNG images in `pages/` (shown in the paper README). Run `make visual-check` to rebuild in isolation and compare
the PDF and all six PNGs byte for byte.

The two-dimensional quartic slice shown is a coordinate section, not a
projection of the full four-dimensional sublevel geometry. The mean hitting
time applies to the capacitary boundary starting law and the stated order of
limits; Section 7 of `../main.tex` establishes the local Poincaré inequality
and finite-dimensional Markov-chain convergence (Skorokhod tightness and
deterministic starts remain open). The figures illustrate, but do not replace,
the analytic estimates in `../main.tex`.
