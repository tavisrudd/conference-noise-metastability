import TavisRudd.Papers.ConferenceNoiseMetastability.OrderTenMatrix
import TavisRudd.Papers.ConferenceNoiseMetastability.GroundStateEnergy
import TavisRudd.Papers.ConferenceNoiseMetastability.PairCuts
import TavisRudd.Papers.ConferenceNoiseMetastability.K5Quartic
import TavisRudd.Papers.ConferenceNoiseMetastability.OrderSixConference
import TavisRudd.Papers.ConferenceNoiseMetastability.DodecahedralSpectrum
import TavisRudd.Papers.ConferenceNoiseMetastability.DodecahedralGraph
import TavisRudd.Papers.ConferenceNoiseMetastability.OrderSixEnergy
import TavisRudd.Papers.ConferenceNoiseMetastability.FiniteChain
import TavisRudd.Papers.ConferenceNoiseMetastability.GroundStateClassification
import TavisRudd.Papers.ConferenceNoiseMetastability.GroundStateRectangle
import TavisRudd.Papers.ConferenceNoiseMetastability.GroundStateCircles
import TavisRudd.Papers.ConferenceNoiseMetastability.GroundStateGraph

/-!
# Reviewer-facing paper interface

Imports every module whose theorems are registered as reviewer terminals for
*Noise Chooses Six States: Barrierless Switching of Ten Kuramoto Oscillators*.

`OrderTenMatrix` proves six integer identities for the order-ten signed
symmetric conference matrix `C` and its six binary `+3` eigenvectors `s_a`:
zero diagonal, symmetry, `C^2 = 9 I_10`, the eigenvector relations, the Gram
identity `12 I_6 - 2 J_6`, and the outer-product identity `6 I_10 + 2 C`.

`GroundStateEnergy` transports these identities to Mathlib matrices and proves,
for the Kuramoto energy `E(z) = -(1/2) Re (z^* C z)` on vectors
`z : Fin 10 → ℂ` with unit-modulus coordinates: the spectral-defect identity
`E(z) + 15 = 3 ‖P_- z‖^2` with `P_- = (I - C/3)/2`; the bound `E(z) ≥ -15`;
that `E(z) = -15` exactly when `C z = 3 z`; and that every point
`s_a cos τ + i s_b sin τ` of a quadrature circle is such a minimizer.
`GroundStateClassification` proves the converse in the case where the grid
array depends on one direction only: a ground state constant along every row
(or every column) is a common phase times a point of the quadrature circle
through two row (or two column) eigenvectors. `GroundStateRectangle` treats
the remaining case and proves the full converse: every ground state is a
common phase times a point of one of the fifteen quadrature circles.
`GroundStateCircles` shows that circles for different pairs meet only at a
shared binary state, and `GroundStateGraph` shows that, modulo common phase,
the ground-state locus is the disjoint union of the six binary states and
thirty open arcs, two joining each pair, each arc a straight line in the phase
torus.

`PairCuts` treats, for each of the thirty ordered pairs `a ≠ b`, the matrix
switched by `s_a` and its cut into the agreement set `S` (four elements) and
its complement. With `W_0` its block-diagonal part, `W_1` its off-diagonal
part and `G = W_1^2 = diag(R R^T, R^T R)`, it proves `W_0 W_1 + W_1 W_0 = 0`,
`W_0^2 + W_1^2 = 9 I`, `W_1^3 = 8 W_1`, `G^2 = 8 G`, the traces `tr G = 48`
and `tr_S G = 24`, and `(W_0 + c W_1)^2 = 9 I - (1 - c^2) G`, in particular
`W(cos 2τ)^2 = 9 I - sin^2(2τ) G`.

`K5Quartic` identifies, at each binary vertex `s_i`, the ten coordinates with
the edges of `K_5` on the other five labels (switched binary vectors
`2 M_{·, j} - 1`, `M^T M = 3 I_5 + J_5`), and proves for the junction quartic
`Q(u) = (13 p_2^2 - 20 p_4) / 8` on `∑_a u_a = 0` an explicit sum-of-squares
form, `Q ≥ 0`, the zero set (the five lines through the permutations of
`(4, -1, -1, -1, -1)`), and the normal Hessian `100 I` along those lines.

`OrderSixConference`, `DodecahedralGraph`, `DodecahedralSpectrum` and
`OrderSixEnergy` treat the order-six matrix `C_6`: `C_6^2 = 5 I_6`, the
energies of the thirty-two binary configurations, the finite block facts of the
boundary-support argument, twenty three-phase vectors of energy `-6` forming a
graph isomorphic to `G(10, 2)` under an explicit phase-distance adjacency, an
eigenvector certificate for the Laplacian of `G(10, 2)`, and the
sum-of-squares form of the energy on the invariant two-torus.

`FiniteChain` proves the limit arithmetic of the first-passage law from typed
premises on abstract functions of `ε` (capacitary identity, mass sandwich, mass
and capacity asymptotics), and the finite facts about the six-state limit
chain: its Dirichlet form, reversibility, invariant law, invertibility of
`λ - Q` for `λ > 0`, and at `V = 0` its semigroup and stationary
autocorrelation `1/6 + (5/6) e^{-12 g t / K}`.

Scope and trust boundary: the energy statements are the energy bound, the
eigenspace description of the ground states, and the inclusion of the fifteen
circles in the ground-state locus, which are parts of the manuscript's
ground-state graph theorem together with its converse, the intersection pattern of the circles,
and the decomposition into six points and thirty arcs. The homeomorphism with
the geometric realization of the doubled complete graph and its first Betti
number, which the manuscript derives after the theorem, are not formalized. The pair-cut statements are the order-ten instance of the
algebraic core of the manuscript's optical-dynamical identity; the Hessian of
the energy, the deduction of the optical eigenvalues `h_j = 8/9`, the
eigenvalue formula, the general order-`n` statement, and the manuscript's
analytic and stochastic results are not formalized. The quartic statements are
the algebraic properties of `Q` used in the uniform quartic comparison lemma;
the identification of `Q` with the quartic part of the effective energy and
the two-sided comparison bounds are not formalized. The order-six statements are
parts of the manuscript's census theorem; its scheme, degree, Morse and
saddle statements, and the identification of the adjacency with saddle
connections are not formalized. The diffusion, its hitting times and
capacities, and the resolvent and finite-dimensional distribution limits are
not formalized; they enter `FiniteChain` only through the premises of its
theorems. The integer identities are
checked by Lean kernel reduction (`decide`, and `decide +kernel` for
`W_1^3 = 8 W_1`); the remaining proofs are Mathlib algebra over commutative
rings, `ℂ` and `ℝ`. No native evaluation, external certificate, or
project axiom is used.
-/
