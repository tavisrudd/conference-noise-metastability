import TavisRudd.Papers.ConferenceNoiseMetastability.OrderTenMatrix
import TavisRudd.Papers.ConferenceNoiseMetastability.GroundStateEnergy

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

Scope and trust boundary: these are the energy bound, the eigenspace
description of the ground states, and the inclusion of the fifteen circles in
the ground-state locus, which are parts of the manuscript's ground-state graph
theorem. The converse classification of ground states, the intersection
pattern of the circles, and the graph topology are not formalized, nor are the
manuscript's analytic and stochastic results. The integer identities are
checked by Lean kernel reduction (`decide`); the remaining proofs are Mathlib
algebra over `ℂ` and `ℝ`. No native evaluation, external certificate, or
project axiom is used.
-/
