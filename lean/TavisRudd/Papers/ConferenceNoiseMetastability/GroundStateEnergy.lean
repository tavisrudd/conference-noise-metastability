import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.NoncommRing
import TavisRudd.Papers.ConferenceNoiseMetastability.OrderTenMatrix

/-!
# Phase energy and ground states of the order-ten conference network

Let `C` be the order-ten signed symmetric conference matrix `orderTenConference`
and let `s_0, ..., s_5` be its six binary `+3` eigenvectors `binaryEigenstate`.
For `z : Fin 10 → ℂ` the Kuramoto phase energy is `E(z) = -(1/2) Re (z^* C z)`,
where `z^*` is the conjugate transpose; since `C` is real symmetric, `z^* C z`
is real, and on unit-modulus vectors `z_k = exp(i θ_k)` this is the energy of
the phase configuration `θ`. Write `P_- = (I - C/3)/2`.

The module first transports the integer identities of `OrderTenMatrix` to
Mathlib matrices:

- `sumFin10_eq_sum`, `sumFin6_eq_sum`: the fold sums used there are the
  `Finset` sums over `Fin 10` and `Fin 6`;
- `orderTenConferenceMatrix_mul_self`: `C * C = 9 I` over every commutative
  ring;
- `orderTenConferenceMatrix_mulVec_binaryEigenstate`: `C s_a = 3 s_a` over
  every commutative ring.

It then proves, for every `z : Fin 10 → ℂ` whose coordinates all have modulus
one:

- `phaseEnergy_add_fifteen_eq`: the spectral-defect identity
  `E(z) + 15 = 3 ∑_k |(P_- z)_k|^2`;
- `neg_fifteen_le_phaseEnergy`: `E(z) ≥ -15`;
- `phaseEnergy_eq_neg_fifteen_iff`: `E(z) = -15` exactly when `C z = 3 z`;

and, for all `a, b : Fin 6` and real `τ`, that the vector
`s_a cos τ + i s_b sin τ` has unit-modulus coordinates
(`quadratureCircle_normSq`), lies in the `+3` eigenspace
(`orderTenConferenceMatrix_mulVec_quadratureCircle`), and has energy `-15`
(`phaseEnergy_quadratureCircle`).

Together: the minimum of the energy over unit-modulus vectors is `-15`, its
minimizers are exactly the unit-modulus `+3` eigenvectors of `C`, and every
point of the fifteen quadrature circles (`a ≠ b`) is a minimizer. The converse
classification (every unit-modulus `+3` eigenvector is a common phase times a
quadrature-circle point), the intersection pattern of the circles, and the
resulting graph and its first Betti number are not formalized.

Scope and trust boundary: the integer identities are checked by kernel
reduction (`decide`) in `OrderTenMatrix`, and the square of each binary
coordinate is checked here the same way; everything else is Mathlib algebra
over `ℂ` and `ℝ`. No native evaluation, external certificate, or project axiom
is used.
-/

namespace TavisRudd.Papers.ConferenceNoiseMetastability

open Matrix Complex

/-- The fold sum `sumFin10` used in the integer identities agrees with the
    `Finset` sum over `Fin 10`: `sumFin10 f = ∑ k, f k` for every
    `f : Fin 10 → ℤ`. -/
theorem sumFin10_eq_sum (f : Fin 10 → ℤ) : sumFin10 f = ∑ k, f k := by
  simp [sumFin10, Fin.sum_univ_succ, List.finRange_succ]
  ring

/-- The fold sum `sumFin6` agrees with the `Finset` sum over `Fin 6`:
    `sumFin6 f = ∑ a, f a` for every `f : Fin 6 → ℤ`. -/
theorem sumFin6_eq_sum (f : Fin 6 → ℤ) : sumFin6 f = ∑ a, f a := by
  simp [sumFin6, Fin.sum_univ_succ, List.finRange_succ]
  ring

/-- The order-ten conference matrix `C` as a Mathlib matrix over a commutative
    ring `R`, with entry `(i, j)` the image of the integer
    `orderTenConference i j`. -/
def orderTenConferenceMatrix (R : Type*) [CommRing R] : Matrix (Fin 10) (Fin 10) R :=
  Matrix.of fun i j => (orderTenConference i j : R)

/-- Over every commutative ring `R`, the order-ten conference matrix squares
    to `9` times the identity: `C * C = 9 • 1`. -/
theorem orderTenConferenceMatrix_mul_self (R : Type*) [CommRing R] :
    orderTenConferenceMatrix R * orderTenConferenceMatrix R = (9 : R) • 1 := by
  ext i j
  have h := orderTenConference_sq i j
  rw [sumFin10_eq_sum] at h
  have hc := congrArg (Int.cast : ℤ → R) h
  push_cast at hc
  simp only [orderTenConferenceMatrix, Matrix.mul_apply, Matrix.of_apply]
  rw [hc]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Over every commutative ring `R`, each binary vector `s_a`, viewed in
    `Fin 10 → R`, is a `+3` eigenvector of the order-ten conference matrix:
    `C s_a = 3 s_a` for every `a : Fin 6`. -/
theorem orderTenConferenceMatrix_mulVec_binaryEigenstate (R : Type*) [CommRing R]
    (a : Fin 6) :
    orderTenConferenceMatrix R *ᵥ (fun k => (binaryEigenstate a k : R)) =
      fun k => 3 * (binaryEigenstate a k : R) := by
  funext i
  have h := orderTenConference_mul_binaryEigenstate a i
  rw [sumFin10_eq_sum] at h
  have hc := congrArg (Int.cast : ℤ → R) h
  push_cast at hc
  simpa [orderTenConferenceMatrix, Matrix.mulVec, dotProduct] using hc

/-- Kuramoto phase energy `E(z) = -(1/2) Re (z^* C z)` of `z : Fin 10 → ℂ` for
    the order-ten conference matrix `C`, where `z^*` is the conjugate
    transpose. For `z_k = exp(i θ_k)` it is the energy of the phase
    configuration `θ`. -/
noncomputable def phaseEnergy (z : Fin 10 → ℂ) : ℝ :=
  -(1 / 2) * (star z ⬝ᵥ (orderTenConferenceMatrix ℂ *ᵥ z)).re

/-- The matrix `P_- = (1/6) (3 I - C) = (I - C/3)/2` over `ℂ`. Because `C` is
    real symmetric with `C^2 = 9 I`, this matrix is the orthogonal projection
    onto the `-3` eigenspace of `C`; the theorems below use only its formula. -/
noncomputable def negativeProjection : Matrix (Fin 10) (Fin 10) ℂ :=
  (1 / 6 : ℂ) • ((3 : ℂ) • 1 - orderTenConferenceMatrix ℂ)

private theorem conjTranspose_conferenceMatrix :
    (orderTenConferenceMatrix ℂ)ᴴ = orderTenConferenceMatrix ℂ := by
  ext i j
  simp [orderTenConferenceMatrix, Matrix.conjTranspose_apply, orderTenConference_symm j i]

/- The defect matrix `D = 3 I - C` satisfies `D * D = 18 I - 6 C = 6 D`,
   because `C * C = 9 I`. -/
private theorem defect_mul_self :
    ((3 : ℂ) • 1 - orderTenConferenceMatrix ℂ) * ((3 : ℂ) • 1 - orderTenConferenceMatrix ℂ) =
      (6 : ℂ) • ((3 : ℂ) • 1 - orderTenConferenceMatrix ℂ) := by
  have h := orderTenConferenceMatrix_mul_self ℂ
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]
  module

private theorem conjTranspose_defect :
    ((3 : ℂ) • 1 - orderTenConferenceMatrix ℂ)ᴴ = (3 : ℂ) • 1 - orderTenConferenceMatrix ℂ := by
  rw [Matrix.conjTranspose_sub, conjTranspose_conferenceMatrix, Matrix.conjTranspose_smul]
  simp

/- `star w ⬝ᵥ w` is the real number `∑ |w_k|^2`. -/
private theorem star_dotProduct_self (w : Fin 10 → ℂ) :
    star w ⬝ᵥ w = ((∑ k, Complex.normSq (w k) : ℝ) : ℂ) := by
  simp [dotProduct, Complex.normSq_eq_conj_mul_self]

/- Quadratic-form version of the defect identity, valid for every `z`:
   `6 z^* D z = ‖D z‖^2` with `D = 3 I - C`. -/
private theorem defect_quadratic (z : Fin 10 → ℂ) :
    6 * (star z ⬝ᵥ (((3 : ℂ) • 1 - orderTenConferenceMatrix ℂ) *ᵥ z)) =
      star (((3 : ℂ) • 1 - orderTenConferenceMatrix ℂ) *ᵥ z) ⬝ᵥ
        (((3 : ℂ) • 1 - orderTenConferenceMatrix ℂ) *ᵥ z) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, conjTranspose_defect,
    Matrix.mulVec_mulVec, defect_mul_self, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Spectral-defect identity at order ten. For every `z : Fin 10 → ℂ` with
    `|z_k| = 1` for all `k`, `E(z) + 15 = 3 ∑_k |(P_- z)_k|^2`, where `E` is
    `phaseEnergy` and `P_- = (I - C/3)/2` is `negativeProjection`. -/
theorem phaseEnergy_add_fifteen_eq (z : Fin 10 → ℂ)
    (hz : ∀ k, Complex.normSq (z k) = 1) :
    phaseEnergy z + 15 = 3 * ∑ k, Complex.normSq ((negativeProjection *ᵥ z) k) := by
  set D : Matrix (Fin 10) (Fin 10) ℂ := (3 : ℂ) • 1 - orderTenConferenceMatrix ℂ with hD
  have hC : orderTenConferenceMatrix ℂ = (3 : ℂ) • 1 - D := by rw [hD]; abel
  have hnorm : star z ⬝ᵥ z = 10 := by
    rw [star_dotProduct_self]; simp [hz]
  have hquad := defect_quadratic z
  rw [← hD] at hquad
  rw [star_dotProduct_self] at hquad
  have hP : negativeProjection *ᵥ z = (1 / 6 : ℂ) • (D *ᵥ z) := by
    rw [negativeProjection, ← hD, Matrix.smul_mulVec]
  have hsum : ∑ k, Complex.normSq ((negativeProjection *ᵥ z) k) =
      (1 / 36) * ∑ k, Complex.normSq ((D *ᵥ z) k) := by
    rw [hP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]
    norm_num [Complex.normSq_apply]
  have hE : star z ⬝ᵥ (orderTenConferenceMatrix ℂ *ᵥ z) =
      30 - (1 / 6 : ℂ) * ((∑ k, Complex.normSq ((D *ᵥ z) k) : ℝ) : ℂ) := by
    rw [hC, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, hnorm, smul_eq_mul, ← hquad]
    ring
  rw [phaseEnergy, hE, hsum]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  norm_num
  ring

/-- Lower bound on the torus. For every `z : Fin 10 → ℂ` with `|z_k| = 1` for
    all `k`, the phase energy satisfies `-15 ≤ E(z)`. -/
theorem neg_fifteen_le_phaseEnergy (z : Fin 10 → ℂ)
    (hz : ∀ k, Complex.normSq (z k) = 1) :
    -15 ≤ phaseEnergy z := by
  have key := phaseEnergy_add_fifteen_eq z hz
  have hnonneg : 0 ≤ ∑ k, Complex.normSq ((negativeProjection *ᵥ z) k) :=
    Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
  linarith

/-- Ground states on the torus. For every `z : Fin 10 → ℂ` with `|z_k| = 1`
    for all `k`, `E(z) = -15` holds if and only if `C z = 3 z`, that is, if and
    only if `z` lies in the `+3` eigenspace of the order-ten conference
    matrix `C`. -/
theorem phaseEnergy_eq_neg_fifteen_iff (z : Fin 10 → ℂ)
    (hz : ∀ k, Complex.normSq (z k) = 1) :
    phaseEnergy z = -15 ↔ orderTenConferenceMatrix ℂ *ᵥ z = (3 : ℂ) • z := by
  have key := phaseEnergy_add_fifteen_eq z hz
  have h1 : phaseEnergy z = -15 ↔
      ∑ k, Complex.normSq ((negativeProjection *ᵥ z) k) = 0 := by
    constructor <;> intro h <;> linarith
  rw [h1, Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _]
  simp only [Finset.mem_univ, true_implies, Complex.normSq_eq_zero]
  rw [show (∀ k, (negativeProjection *ᵥ z) k = 0) ↔ negativeProjection *ᵥ z = 0 from
    ⟨funext, fun h k => by rw [h]; rfl⟩]
  rw [negativeProjection, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · norm_num at h
    · exact h.symm
  · intro h
    exact Or.inr h.symm

/-- Point `s_a cos τ + i s_b sin τ` of the quadrature circle through the
    binary `+3` eigenvectors `s_a` and `s_b` (`a, b : Fin 6`, `τ : ℝ`), as a
    vector in `Fin 10 → ℂ`. -/
noncomputable def quadratureCircle (a b : Fin 6) (τ : ℝ) : Fin 10 → ℂ :=
  fun k => ((Real.cos τ * binaryEigenstate a k : ℝ) : ℂ) +
    ((Real.sin τ * binaryEigenstate b k : ℝ) : ℂ) * Complex.I

/- Every coordinate of a binary eigenvector is `±1`, so its square is `1`. -/
private theorem binaryEigenstate_mul_self :
    ∀ (a : Fin 6) (k : Fin 10), binaryEigenstate a k * binaryEigenstate a k = 1 := by
  decide

/-- Every coordinate of every quadrature-circle point has modulus one: for all
    `a, b : Fin 6`, `τ : ℝ`, and `k : Fin 10`,
    `|(s_a cos τ + i s_b sin τ)_k| ^ 2 = 1`. -/
theorem quadratureCircle_normSq (a b : Fin 6) (τ : ℝ) (k : Fin 10) :
    Complex.normSq (quadratureCircle a b τ k) = 1 := by
  have ha : ((binaryEigenstate a k : ℝ)) ^ 2 = 1 := by
    have := congrArg (Int.cast : ℤ → ℝ) (binaryEigenstate_mul_self a k)
    push_cast at this
    nlinarith [this]
  have hb : ((binaryEigenstate b k : ℝ)) ^ 2 = 1 := by
    have := congrArg (Int.cast : ℤ → ℝ) (binaryEigenstate_mul_self b k)
    push_cast at this
    nlinarith [this]
  rw [quadratureCircle, Complex.normSq_add_mul_I, mul_pow, mul_pow, ha, hb, mul_one, mul_one,
    Real.cos_sq_add_sin_sq]

/-- Every quadrature-circle point is a `+3` eigenvector of the order-ten
    conference matrix: `C (s_a cos τ + i s_b sin τ) = 3 (s_a cos τ + i s_b sin τ)`
    for all `a, b : Fin 6` and `τ : ℝ`. -/
theorem orderTenConferenceMatrix_mulVec_quadratureCircle (a b : Fin 6) (τ : ℝ) :
    orderTenConferenceMatrix ℂ *ᵥ quadratureCircle a b τ =
      (3 : ℂ) • quadratureCircle a b τ := by
  have hrepr : quadratureCircle a b τ =
      (Real.cos τ : ℂ) • (fun k => (binaryEigenstate a k : ℂ)) +
        ((Real.sin τ : ℂ) * Complex.I) • (fun k => (binaryEigenstate b k : ℂ)) := by
    funext k
    simp [quadratureCircle]
    ring
  rw [hrepr, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    orderTenConferenceMatrix_mulVec_binaryEigenstate,
    orderTenConferenceMatrix_mulVec_binaryEigenstate]
  funext k
  simp
  ring

/-- Every point of every quadrature circle is a ground state of energy `-15`:
    `E(s_a cos τ + i s_b sin τ) = -15` for all `a, b : Fin 6` and `τ : ℝ`. For
    `a ≠ b` these are the fifteen circles of the ground-state graph; for
    `a = b` the point is the binary vector `s_a` up to the phase factor
    `exp(i τ)`. -/
theorem phaseEnergy_quadratureCircle (a b : Fin 6) (τ : ℝ) :
    phaseEnergy (quadratureCircle a b τ) = -15 :=
  (phaseEnergy_eq_neg_fifteen_iff _ (quadratureCircle_normSq a b τ)).mpr
    (orderTenConferenceMatrix_mulVec_quadratureCircle a b τ)

end TavisRudd.Papers.ConferenceNoiseMetastability
