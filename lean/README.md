# Lean companion to *Noise Chooses Six States: Barrierless Switching of Ten Kuramoto Oscillators*

This Lean 4 package (built on Mathlib) is a **partial formal companion** — not a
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

Checked coverage snapshot: 10 claims; 9 absent; 1 fragmentary; 0 conditional; 0 complete; 16 reviewer terminals, of which 0 are machinery serving no current manuscript claim.

What Lean certifies:
- **`thm:graph` (`fragment`):** for the order-ten signed symmetric conference
  matrix `C` (`orderTenConference`) and its six binary `+3` eigenvectors `s_a`
  (`binaryEigenstate`): the integer identities `C_{ii} = 0`, `C = C^T`,
  `C^2 = 9 I_10`, `C s_a = 3 s_a`, `V^T V = 12 I_6 - 2 J_6`,
  `V V^T = 6 I_10 + 2 C`; and, for the Kuramoto energy
  `E(z) = -(1/2) Re (z^* C z)` on vectors `z : Fin 10 → ℂ` with unit-modulus
  coordinates, the spectral-defect identity `E(z) + 15 = 3 ‖P_- z‖^2` with
  `P_- = (I - C/3)/2`, the bound `E(z) ≥ -15`, the equivalence
  `E(z) = -15 ⇔ C z = 3 z`, and the fact that every point
  `s_a cos τ + i s_b sin τ` of a quadrature circle has unit-modulus
  coordinates and energy `-15`. This is the energy value, the eigenspace
  description of the ground states, and the inclusion of the fifteen circles in
  the ground-state locus. The converse classification (every ground state is a
  common phase times a circle point), the fact that distinct circles meet only
  at the six binary vertices, and the doubled-`K_6` topology with first Betti
  number `25` are proved in the manuscript only.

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
- `TavisRudd.Papers.ConferenceNoiseMetastability.GroundStateEnergy` —
  correspondence lemmas from the fold sums of `OrderTenMatrix` to Mathlib
  `Finset` sums and matrices (`C * C = 9 I`, `C s_a = 3 s_a` over every
  commutative ring); the Kuramoto energy `phaseEnergy`, the matrix
  `negativeProjection`, the circle points `quadratureCircle`, and the energy
  theorems listed above.
- `TavisRudd.Papers.ConferenceNoiseMetastability.PaperInterface` — thin
  reviewer-facing aggregate of public paper terminals.
- `TavisRudd.Papers.ConferenceNoiseMetastability.Verification.AxiomAudit` —
  `#print axioms` audit of every public terminal.

## Scope and trust boundary

The six theorems in `OrderTenMatrix`, and the coordinate identity `s_a(k)^2 = 1`
in `GroundStateEnergy`, are proved by Lean kernel reduction (`decide`) over
the finite index sets `Fin 10` and `Fin 6`; each `OrderTenMatrix` theorem
depends only on `propext` and `Quot.sound`. The theorems of
`GroundStateEnergy` combine those identities with Mathlib algebra over `ℂ` and
`ℝ` and depend on `propext`, `Classical.choice`, and `Quot.sound`. There is no
`sorry`, no project axiom, and no `native_decide`; the kernel's axiom report
for every terminal is checked against `verification/expected_axioms.txt`.

## Reproducing the checks

Run every command below from the paper root (the directory containing
`main.tex`). The static gate checks the claim map, the manuscript annotations
and their digests, the docstrings, the forbidden-token list, and the dependency
graph; it needs no Lean build:

```text
python3 lean/verification/check_formal_artifact.py --source-only
```

The axiom audit builds the package, elaborates the audit module, which runs
`#print axioms` on every reviewer terminal, and compares the kernel's report
with `verification/expected_axioms.txt`:

```text
cd lean
lake exe cache get
lake build ConferenceNoiseMetastability
lake env lean TavisRudd/Papers/ConferenceNoiseMetastability/Verification/AxiomAudit.lean > .lake/axiom-audit.log
cd ..
python3 lean/verification/check_formal_artifact.py --axiom-log lean/.lake/axiom-audit.log
```

`lake exe cache get` downloads the prebuilt Mathlib pinned in `lakefile.toml`;
omitting it builds Mathlib from source. The final command fails unless every
terminal reports exactly the axioms listed for it.
