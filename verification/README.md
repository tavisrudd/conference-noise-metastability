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

Run both symbolic generators in `--check` mode and both independent stdlib
replays with:

```text
make verify-sources
```

Run the optional non-load-bearing numerical diagnostics (QMC estimate of $K$ and
1000-start local search) with:

```text
make verify-diagnostics
```
