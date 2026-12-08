# Lean companion to *Noise Chooses Six States: Barrierless Switching of Ten Kuramoto Oscillators*

This Lean 4 package (core Lean only; no module imports Mathlib) is a **partial formal companion** — not a
complete formalization — for *Noise Chooses Six States: Barrierless Switching
of Ten Kuramoto Oscillators*. Its reviewer-facing entry point is

```text
TavisRudd.Papers.ConferenceNoiseMetastability.PaperInterface
```

and its axiom audit is

```text
TavisRudd.Papers.ConferenceNoiseMetastability.Verification.AxiomAudit
```

## Coverage

This is a partial formal companion, not a complete formalization. The machine-checked claim inventory (`verification/claims.json`)
lists all ten labelled theorem-like environments in the manuscript and
classifies each as `absent`, `fragment`, `conditional_deduction`, or
`complete`.

Checked coverage snapshot: 10 claims; 9 absent; 1 fragmentary; 0 conditional; 0 complete; 6 reviewer terminals, of which 0 are machinery serving no current manuscript claim.

What Lean certifies:
- **`thm:graph` (`fragment`):** only the finite integer matrix identities for
  the order-ten signed symmetric conference matrix `orderTenConference` and its
  six binary `+3` eigenstates `binaryEigenstate` (`C_{ii} = 0`, `C = C^T`,
  `C^2 = 9 I_10`, `C V = 3 V`, `V^T V = 12 I_6 - 2 J_6`, `V V^T = 6 I_10 + 2 C`).
  The unit-modulus classification of all ground states on `T^10 / S^1`, the
  fifteen quadrature circles, and the doubled-`K_6` topology remain proved in
  the manuscript.

What Lean does **not** certify (`absent`, 9 of 10 claims):
- **Finite algebraic and combinatorial claims verified only by the
  manuscript and the symbolic/stdlib bundles under `../verification/`:** the 15
  pair-cut `4 + 6` blocks and optical eigenvalues `h_1 = h_2 = h_3 = 8/9`
  (`thm:bridge`), the `K_5` incidence quartic `Q(u)` and its transverse Hessian
  `100 I` (`lem:comparison`), the exact conductance algebra
  `g = sqrt(30) pi^4 / 96` and doubled-`K_6` Laplacian spectrum (`thm:cap`),
  and the order-six conference matrix `C_6`, binary/boundary/saddle census, and
  `G(10,2)` dodecahedral graph isomorphism (`thm:six-census`).
- **Analytic, geometric, and stochastic-process theorems primary in the
  manuscript:** the general optical-dynamical identity (`thm:bridge`), uniform
  quartic comparison (`lem:comparison`), singular Laplace mass law
  (`thm:mass`), two-sided Dirichlet-form capacity limit (`thm:cap`),
  capacitary first-passage law (`thm:time`), general quartic-junction graph
  principle (`thm:general`), local Poincaré inequality (`thm:poincare`),
  `L^2` resolvent and finite-dimensional Markov-chain convergence
  (`thm:markov`), and Bézout degree saturation plus 2D gradient-flow trapping
  (`thm:six-census`).

## Toolchain

- Lean: `leanprover/lean4:v4.36.0` (pinned in `lean-toolchain`)
- Mathlib: `v4.36.0` commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (pinned in `lakefile.toml`)
- Nix shell: `flake.nix` + `flake.lock`

## Modules

- `TavisRudd.Papers.ConferenceNoiseMetastability.OrderTenMatrix` — definitions
  of the order-ten signed symmetric conference matrix `orderTenConference` and
  its six binary `+3` eigenstates `binaryEigenstate`, with kernel-checked
  proofs of `C_{ii} = 0`, `C = C^T`, `C^2 = 9 I_10`, `C V = 3 V`,
  `V^T V = 12 I_6 - 2 J_6`, and `V V^T = 6 I_10 + 2 C`.
- `TavisRudd.Papers.ConferenceNoiseMetastability.PaperInterface` — thin
  reviewer-facing aggregate of public paper terminals.
- `TavisRudd.Papers.ConferenceNoiseMetastability.Verification.AxiomAudit` —
  `#print axioms` audit of every public terminal.

## Scope and trust boundary

All six theorems in `OrderTenMatrix` are proved by Lean kernel reduction over
finite index sets (`Fin 10`, `Fin 6`), with no `sorry`, no custom axioms, and
no `native_decide` (each depends only on `propext` and `Quot.sound`, checked
against `verification/expected_axioms.txt`).

From the paper root, check the static claim-map, annotation, docstring, and dependency-graph gate with:

```text
python3 lean/verification/check_formal_artifact.py --source-only
```
