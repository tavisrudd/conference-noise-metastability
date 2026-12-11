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
lists every labelled theorem-like environment in the manuscript and
classifies each as `absent`, `fragment`, `conditional_deduction`, or
`complete`.

Checked coverage snapshot: 28 claims; 22 absent; 5 fragmentary; 0 conditional; 1 complete; 98 interface terminals, of which 5 are machinery serving no current manuscript claim.

What Lean certifies:
- **`thm:graph` (`complete`):** for the order-ten conference matrix `C`
  (`orderTenConference`) and its six binary `+3` eigenvectors `s_a`
  (`binaryEigenstate`), with the Kuramoto energy `E(z) = -(1/2) Re (z^* C z)` on
  vectors `z : Fin 10 → ℂ` with unit-modulus coordinates: `E(z) ≥ -15`, with
  equality exactly when `C z = 3 z`; every point of every circle
  `γ_ab(τ) = s_a cos τ + i s_b sin τ` is a ground state, and conversely every
  ground state is a common phase times such a point (`groundState_onCircle`);
  modulo phase each circle is traced once by `τ ∈ ℝ/πℤ`; circles for different
  pairs meet only at a shared binary state (`quadratureCircles_meet`); each
  circle minus its two binary points is two open arcs whose coordinate phases
  are affine in `τ`; and modulo phase the ground-state locus is the disjoint
  union of the six binary states and thirty open arcs, two joining each pair
  (`groundStateLocus_decomposition`). Modulo common phase is expressed through
  unit complex multiples, and "geodesic" through the affine phases; the
  homeomorphism of the locus with the geometric realization of the doubled
  `K_6` and its first Betti number `25`, stated after the theorem, are proved
  in the manuscript only. Setup identities: `C_{ii} = 0`, `C = C^T`,
  `C^2 = 9 I_10`, `C s_a = 3 s_a`, `V^T V = 12 I_6 - 2 J_6`,
  `V V^T = 6 I_10 + 2 C`.
- **`thm:bridge` (`fragment`):** the order-ten instance of the algebraic core.
  For each of the thirty ordered pairs `a ≠ b`, switch `C` by `s_a`, cut
  `Fin 10` into the agreement set `S = {k : s_a(k) = s_b(k)}` and its
  complement, and write `W_0` and `W_1` for the block-diagonal and
  off-diagonal parts and `G = W_1^2 = diag(R R^T, R^T R)`. Lean proves
  `|S| = 4`, `W_0 W_1 + W_1 W_0 = 0`, `W_0^2 + W_1^2 = 9 I`, `W_1^3 = 8 W_1`,
  `G^2 = 8 G`, `tr G = 48`, `tr_S G = 24`, and
  `(W_0 + c W_1)^2 = 9 I - (1 - c^2) G`, in particular
  `W(cos 2τ)^2 = 9 I - sin^2(2τ) G`. The deduction `k = 3`,
  `h_1 = h_2 = h_3 = 8/9` from these identities, the identification of the
  Hessian of the energy with `3 I - W(cos 2τ)`, the eigenvalue formula, the
  transverse volume `w(τ)`, and the general order-`n` statement are proved in
  the manuscript only.
- **`lem:comparison` (`fragment`):** at each binary vertex `s_i`, the ten
  coordinates are the edges of `K_5` on the other five labels
  (`s_i s_j = 2 M_{·, j} - 1`, `M^T M = 3 I_5 + J_5`). For the junction quartic
  `Q(u) = (13 p_2^2 - 20 p_4) / 8` on `∑_a u_a = 0`: an explicit
  sum-of-squares form, `Q ≥ 0`, `Q(u) = 0` exactly on the five lines through
  the permutations of `(4, -1, -1, -1, -1)`, and the expansion
  `Q(zeroRay a + s v) = 50 s^2 p_2(v) + 10 s^3 p_3(v) + s^4 Q(v)` on the normal
  space, so the normal Hessian is `100 I`. The two-sided bound
  `c ‖x‖^2 dist(x, L)^2 ≤ q(x) ≤ C ‖x‖^2 dist(x, L)^2`, the expansion of the
  effective energy to `Q`, and the comparison inequalities for `U_eff` and `U`
  are proved in the manuscript only.

- **`thm:six-census` (`fragment`):** for the order-six conference matrix
  `C_6`: symmetry, zero diagonal and `C_6^2 = 5 I_6`; the thirty-two binary
  configurations have energies `-5, -3, +3, +5` with multiplicities
  `6, 10, 10, 6`; the finite block facts of the boundary argument (exactly
  thirty ordered disjoint `(2, 2)` pairs with `det C_6[T, S] = 0`, two per `S`;
  every disjoint `(2, 3)` block injective; every disjoint `(3, 3)` block
  nonsingular); twenty three-phase phase vectors, distinct modulo rotation,
  each of energy `-6`, forming a graph isomorphic to `G(10, 2)` when two are
  joined if they differ by a total circular phase change of `2π/3` after the
  best common rotation, with the manuscript's representative pair an edge; and
  `E(θ(ψ, φ)) + 6 = 2 (cos ψ - cos φ)^2 + (2 sin φ + 1)^2` on the invariant
  two-torus. The scheme and its degree `252`, the three-phase and quartic
  point counts, criticality, Morse indices, global minimality, the saddle
  energies, the trapping argument, and the identification of this adjacency
  with the descending saddle connections are proved in the manuscript only.
  Machinery serving the Section 9 prose rather than a theorem: an eigenvector
  certificate for the Laplacian of `G(10, 2)`, which with standard linear
  algebra gives its characteristic polynomial
  `λ (λ - 5)^4 (λ - 3)^4 (λ - 2)^5 (λ^2 - 6 λ + 4)^3`.

- **`thm:time` (`fragment`):** the limit arithmetic of the first-passage law,
  for abstract real functions of `ε`: if `T Cap = N`,
  `massA ≤ N ≤ massA + rest`, `massA / ε^{7/2} → K w`, `rest / ε^{7/2} → 0` and
  `Cap / ε^5 → G > 0`, then `ε^{3/2} T → K w / G` (and `K / (10 g)` when ten
  arcs of conductance `g` meet at the vertex). The diffusion, hitting time,
  capacity and measure are not defined in Lean; the capacitary identity and
  the mass and capacity asymptotics that make these premises true are proved
  in the manuscript only. The label is `fragment`, not `conditional_deduction`,
  because the Lean conclusion concerns an abstract `T`, not the hitting time.
- **`thm:markov` (`fragment`):** the six-state limit chain
  `(Q a)_i = (1/m_i) ∑_j c_{ij} (a_j - a_i)`: its Dirichlet form,
  reversibility, invariant law `π ∝ m`, invertibility of `λ - Q` for `λ > 0`,
  and at `V = 0` the semigroup `mean(a) + e^{-12 g t / K}(a - mean(a))` with
  stationary autocorrelation `1/6 + (5/6) e^{-12 g t / K}`. The resolvent
  convergence in `L^2(μ_{ε,V})` and the finite-dimensional distribution limit
  are proved in the manuscript only.

What Lean does **not** certify (`absent`, 22 of 28 claims):
- **Finite algebraic and combinatorial claims verified only by the
  manuscript and the symbolic/stdlib bundles under `../verification/`:** the exact conductance algebra
  `g = sqrt(30) pi^4 / 96` and doubled-`K_6` Laplacian spectrum (`thm:cap`).
- **Analytic, geometric, and stochastic-process theorems primary in the
  manuscript:** singular Laplace mass law
  (`thm:mass`), two-sided Dirichlet-form capacity limit (`thm:cap`) and its
  general-graph form (`thm:general-cap`), general quartic-junction graph principle with its Markov-chain limit
  (`thm:general`), local Poincaré inequality (`thm:poincare`), the
  hypothesis check for ten oscillators (`lem:ten-check`), the local structure and static asymptotics (`lem:static`), and the supporting lemmas of Appendix
  `app:poincare` (`lem:neumann` through `lem:profile`, and `lem:general-cyl`).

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
- `TavisRudd.Papers.ConferenceNoiseMetastability.PairCuts` — the switched
  matrices, cuts and parts `W_0`, `W_1`, `G` for each ordered pair of binary
  eigenvectors, the coupled matrix `switchedCoupling`, and the pair-cut
  identities listed above.
- `TavisRudd.Papers.ConferenceNoiseMetastability.K5Quartic` — the junction
  incidence `junctionIncidence`, the quartic `junctionQuartic`, its pair values
  `pairDefect`, the zero rays `zeroRay`, and the junction identities listed
  above.
- `TavisRudd.Papers.ConferenceNoiseMetastability.OrderSixConference` — the
  order-six matrix `orderSixConference`, the binary census, and the boundary
  block facts.
- `TavisRudd.Papers.ConferenceNoiseMetastability.DodecahedronData` — generated
  witness tables (definitions only; generator
  `verification/generate_dodecahedron_data.py`): the twenty three-phase phase
  vectors, the map to `G(10, 2)`, and the Laplacian eigenvector families.
- `TavisRudd.Papers.ConferenceNoiseMetastability.DodecahedralSpectrum` —
  `G(10, 2)`, its Laplacian, and the eigenvector certificate.
- `TavisRudd.Papers.ConferenceNoiseMetastability.DodecahedralGraph` — energies,
  distinctness and adjacency of the twenty minima, and the isomorphism with
  `G(10, 2)`.
- `TavisRudd.Papers.ConferenceNoiseMetastability.OrderSixEnergy` — the real
  energy `sixPhaseEnergy`, its exact values at phases in `(π/3) ℤ`, and the
  two-torus identity.
- `TavisRudd.Papers.ConferenceNoiseMetastability.FiniteChain` — the
  first-passage limit arithmetic and the six-state chain `chainGenerator`,
  its resolvent map, and the symmetric semigroup at `V = 0`.
- `TavisRudd.Papers.ConferenceNoiseMetastability.GroundStateClassification` —
  grid coordinates, the unit-triple and quadrature lemmas, and the
  one-direction case of the ground-state classification.
- `TavisRudd.Papers.ConferenceNoiseMetastability.GroundStateRectangle` — the
  additive form of `+3` eigenvectors, the rectangle case, and the full
  converse classification `groundState_onCircle`.
- `TavisRudd.Papers.ConferenceNoiseMetastability.GroundStateCircles` — linear
  relations among the binary eigenvectors and the intersections of the
  circles.
- `TavisRudd.Papers.ConferenceNoiseMetastability.GroundStateGraph` — circle
  parametrization modulo phase, straight arcs, the thirty arcs `arcPoint`, and
  the decomposition of the ground-state locus.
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
`ℝ` and depend on `propext`, `Classical.choice`, and `Quot.sound`. The integer
pair-cut identities in `PairCuts` are proved by kernel reduction over
`Fin 6 × Fin 10 × Fin 10` (`decide`; `W_1^3 = 8 W_1` by `decide +kernel`,
which is still checked by the kernel) and depend only on `propext` and
`Quot.sound`; its matrix statements use Mathlib algebra and also depend on
`Classical.choice`. In `K5Quartic` the incidence identities are kernel
reductions (`propext`, `Quot.sound`) and the quartic identities are Mathlib
polynomial algebra over `ℝ` (`propext`, `Classical.choice`, `Quot.sound`).
The order-six finite statements are kernel reductions (`decide`) over the
listed index sets and the witness tables; their axiom reports range from none
to `propext`, `Classical.choice`, `Quot.sound` (from core list and arithmetic
lemmas), and the real-energy statements use Mathlib's values of `cos`. The
witness tables are generated, but every property used is checked by the
kernel, so the generator is not trusted. There is no
`sorry`, no project axiom, and no `native_decide`; the kernel's axiom report
for every terminal is checked against `verification/expected_axioms.txt`.

## Reproducing the checks

Run every command below from the paper root (the directory containing
`main.tex`). The static gate checks the claim map, the manuscript annotations
and their digests, the docstrings, the forbidden-token list, and the dependency
graph; it needs no Lean build:

```text
python3 lean/verification/check_formal_artifact.py --source-only
python3 lean/verification/generate_dodecahedron_data.py --check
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
