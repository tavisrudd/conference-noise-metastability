# Lean companion for `conference-noise-metastability`

Paper-local Lean 4 package for the finite algebraic and combinatorial
identities underlying *Noise Chooses Six States: Barrierless Metastability in a
Conference Network*.

## Toolchain

- Lean: `leanprover/lean4:v4.36.0` (pinned in `lean-toolchain`)
- Mathlib: `v4.36.0` commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (pinned in `lakefile.toml`)
- Nix shell: `flake.nix` + `flake.lock`

## Modules

- `ConferenceNoiseMetastability.OrderTenMatrix` — definitions of the order-ten
  signed symmetric conference matrix `orderTenConference` and its six binary
  `+3` eigenstates `binaryEigenstate`.

## Scope and trust boundary

This package targets only the finite algebraic and combinatorial identities of
the ten-mode and six-mode conference models (`C^2 = 9 I`, eigenstate Gram and
outer-product relations, pair-cut spectra, `K_5` incidence quartic, and the
six-mode dodecahedral graph). The analytic Laplace asymptotics, two-sided
Dirichlet-form capacity limit, and capacitary hitting-time proofs live in the
manuscript.
