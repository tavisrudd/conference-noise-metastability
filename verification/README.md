# Evidence supplement

This directory is the paper-local reproducibility package for the finite and
symbolic claims used in `conference-noise-metastability`. The analytic proofs of
the ground-state classification, uniform quartic comparison, singular Laplace
asymptotics, two-sided capacity limit, and capacitary hitting-time identity
remain primary in the manuscript.

The publication-facing files use mathematical names only. Internal workflow
identifiers and host-specific paths are excluded and rejected by `verify.py`.

Run the compact standard-library gate from the paper directory:

```text
python3 verification/verify.py --check
```

Run all three generators in `--check` mode (two SymPy, one standard-library
order-26 count) and all three independent stdlib replays with:

```text
make verify-sources
```

Run the optional numerical diagnostics, which no proof uses (quasi-Monte Carlo estimate of $K$
and 1000-start local search), with:

```text
make verify-diagnostics
```

The illustrative switching simulation and its figure live in `evidence/simulation/`; see its
`README.md`. No proof uses it.

## Formal-annotation and Lean claim-map audit

Checked coverage snapshot: 28 claims; 22 absent; 5 fragmentary; 0 conditional; 1 complete; 98 interface terminals, of which 5 are machinery serving no current manuscript claim.

Dependency-graph coverage: every theorem-like environment in `body.tex` carries `\coverage`. The `\uses`, `\imports` and `\evidence` annotations are filled for every statement and proof of the main text (including the merged mechanism theorem `thm:general` and the hypothesis check `lem:ten-check`), for the order-six census and for `lem:general-cyl`; the other lemmas of the Poincaré appendix carry `\coverage` only, and their mutual dependencies are stated in the appendix prose. The order-six application of `Michel:witten-laplacian` is Proposition `prop:six-arrhenius` (equation `eq:sixgap`); its proof carries the `\imports` annotation, recorded in `verification/imported-sources.json`.

Check manuscript annotations, imported-source and evidence registries, the deterministic dependency graph (`verification/dependency-graph.dot`), and the Lean claim map with:

```text
python3 lean/verification/check_formal_artifact.py --source-only
```
