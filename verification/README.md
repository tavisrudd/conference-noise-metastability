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

Run the optional non-load-bearing numerical diagnostics (QMC estimate of $K$ and
1000-start local search) with:

```text
make verify-diagnostics
```

## Formal-annotation and Lean claim-map audit

Checked coverage snapshot: 21 claims; 15 absent; 5 fragmentary; 0 conditional; 1 complete; 98 reviewer terminals, of which 5 are machinery serving no current manuscript claim.

Dependency-graph coverage: `\uses`, `\imports`, and `\evidence` annotations have been authored for all 10 theorem-like environments and their proofs in `body.tex` (`thm:graph`, `thm:bridge`, `lem:comparison`, `thm:mass`, `thm:cap`, `thm:time`, `thm:general`, `thm:poincare`, `thm:markov`, `thm:six-census`). The Section 9 prose application of `Michel:witten-laplacian` (equation `eq:sixgap`) sits outside a theorem environment and is recorded in `verification/imported-sources.json`.

Check manuscript annotations, imported-source and evidence registries, the deterministic dependency graph (`verification/dependency-graph.dot`), and the Lean claim map with:

```text
python3 lean/verification/check_formal_artifact.py --source-only
```
