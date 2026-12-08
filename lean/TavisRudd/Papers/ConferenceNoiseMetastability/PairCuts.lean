import TavisRudd.Papers.ConferenceNoiseMetastability.GroundStateEnergy

/-!
# Pair cuts of the order-ten conference matrix

Let `C` be the order-ten conference matrix `orderTenConference` and `s_0, ..., s_5`
its binary `+3` eigenvectors `binaryEigenstate`. For an ordered pair `a ≠ b` in
`Fin 6`, switch `C` by `s_a` (`switchedConference`: entries
`s_a(i) C_{ij} s_a(j)`) and split `Fin 10` into the agreement set
`S = {k : s_a(k) = s_b(k)}` and its complement `T` (`agrees`). With respect to
this cut the switched matrix has block form `[[A, R], [R^T, B]]`; write
`W_0 = A ⊕ B` (`cutDiagonalPart`) and `W_1` for the off-diagonal blocks `R`,
`R^T` (`cutOffDiagonalPart`), both as `10 × 10` matrices indexed by `Fin 10`
without reordering, and `G = W_1^2 = diag(R R^T, R^T R)` (`cutGram`). For a
scalar `c` the coupled matrix is `W(c) = W_0 + c W_1 = [[A, c R], [c R^T, B]]`
(`switchedCoupling`).

Integer identities, for all thirty ordered pairs `a ≠ b`:

- `agreementSet_card`: `|S| = 4`, so every cut is a `4 + 6` cut;
- `cutParts_anticommute`: `W_0 W_1 + W_1 W_0 = 0` (block form of `A R = -R B`);
- `cutParts_sq_add_sq`: `W_0^2 + W_1^2 = 9 I` (block form of `A^2 + R R^T = 9 I`
  and `B^2 + R^T R = 9 I`);
- `cutOffDiagonalPart_symm`: `W_1` is symmetric;
- `cutOffDiagonalPart_mul_cutGram`: `W_1 G = 8 W_1`, that is, `W_1^3 = 8 W_1`;
- `cutGram_trace`: `tr G = 48`, and the trace of `G` over `S` (the trace of
  `R R^T`) is `24`.

Matrix identities over every commutative ring (`cutMatrices_anticommute`,
`cutMatrices_sq_add_sq`, `cutOffDiagonalMatrix_cube`, `cutGramMatrix_sq`) and
the consequences

- `switchedCoupling_mul_self`: `W(c)^2 = 9 I - (1 - c^2) G` for every `c`;
- `switchedCoupling_cos_two_mul_sq`: `W(cos 2τ)^2 = 9 I - sin^2(2τ) G` for
  every real `τ`.

Since `G` is symmetric with `G^2 = 8 G`, `G/8` is an orthogonal projection, and
its trace on `S` is `3`; so `R R^T` has eigenvalue `8` with multiplicity `3` and
`0` with multiplicity `1`, which is `k = 3` and `h_1 = h_2 = h_3 = 8/9` in the
manuscript's optical-dynamical identity at `ℓ = 3`. This last deduction from the
stated identities is standard linear algebra and is not formalized; nor is the
identification of the Hessian of the Kuramoto energy at `s_a cos τ + i s_b sin τ`
with `3 I - W(cos 2τ)` after switching, nor the general order-`n` theorem, its
eigenvalue formula, or the transverse Gaussian volume.

Scope and trust boundary: the integer identities are checked by kernel
reduction over `Fin 6 × Fin 10 × Fin 10` (`decide`; `W_1^3 = 8 W_1` by
`decide +kernel`, which skips the elaborator's pre-evaluation but is still
checked by the kernel). The matrix statements transport them through the
correspondence `sumFin10_eq_sum` and Mathlib algebra. No native evaluation,
external certificate, or project axiom is used.
-/

namespace TavisRudd.Papers.ConferenceNoiseMetastability

/-- Entry `(i, j)` of the order-ten conference matrix switched by the binary
    eigenvector `s_a`: `s_a(i) C_{ij} s_a(j)`. -/
def switchedConference (a : Fin 6) (i j : Fin 10) : Int :=
  binaryEigenstate a i * orderTenConference i j * binaryEigenstate a j

/-- Whether coordinate `k` lies in the agreement set `S` of the ordered pair
    `(a, b)`, that is, `s_a(k) = s_b(k)`; the disagreement set `T` is the
    complement. -/
def agrees (a b : Fin 6) (k : Fin 10) : Bool :=
  decide (binaryEigenstate a k = binaryEigenstate b k)

/-- Block-diagonal part `A ⊕ B` of the switched matrix for the cut `(S, T)` of
    the pair `(a, b)`: entry `(i, j)` is the switched entry when `i` and `j`
    lie on the same side of the cut and `0` otherwise. -/
def cutDiagonalPart (a b : Fin 6) (i j : Fin 10) : Int :=
  if agrees a b i = agrees a b j then switchedConference a i j else 0

/-- Off-diagonal part of the switched matrix for the cut `(S, T)` of the pair
    `(a, b)`, the blocks `R` and `R^T`: entry `(i, j)` is the switched entry
    when `i` and `j` lie on opposite sides of the cut and `0` otherwise. -/
def cutOffDiagonalPart (a b : Fin 6) (i j : Fin 10) : Int :=
  if agrees a b i = agrees a b j then 0 else switchedConference a i j

/-- Entry `(i, j)` of the square of the off-diagonal part, the block-diagonal
    matrix `diag(R R^T, R^T R)`. -/
def cutGram (a b : Fin 6) (i j : Fin 10) : Int :=
  sumFin10 fun k => cutOffDiagonalPart a b i k * cutOffDiagonalPart a b k j

/-- For every ordered pair `a ≠ b`, the agreement set has four elements. -/
theorem agreementSet_card :
    ∀ a b : Fin 6, a ≠ b → sumFin10 (fun k => if agrees a b k then 1 else 0) = 4 := by
  decide

/-- For every ordered pair `a ≠ b`, the diagonal and off-diagonal parts
    anticommute: `W_0 W_1 + W_1 W_0 = 0`, the block form of `A R = -R B`. -/
theorem cutParts_anticommute :
    ∀ a b : Fin 6, a ≠ b → ∀ i j : Fin 10,
      sumFin10 (fun k => cutDiagonalPart a b i k * cutOffDiagonalPart a b k j +
        cutOffDiagonalPart a b i k * cutDiagonalPart a b k j) = 0 := by
  decide

/-- For every ordered pair `a ≠ b`, `W_0^2 + W_1^2 = 9 I`: the block form of
    the conference identity for the switched matrix, that is,
    `A^2 + R R^T = 9 I` and `B^2 + R^T R = 9 I`. -/
theorem cutParts_sq_add_sq :
    ∀ a b : Fin 6, a ≠ b → ∀ i j : Fin 10,
      sumFin10 (fun k => cutDiagonalPart a b i k * cutDiagonalPart a b k j +
        cutOffDiagonalPart a b i k * cutOffDiagonalPart a b k j) =
        if i = j then 9 else 0 := by
  decide

/-- For every ordered pair `(a, b)`, the off-diagonal part is symmetric:
    `W_1(i, j) = W_1(j, i)`. -/
theorem cutOffDiagonalPart_symm :
    ∀ a b : Fin 6, ∀ i j : Fin 10, cutOffDiagonalPart a b i j = cutOffDiagonalPart a b j i := by
  decide

/-- For every ordered pair `a ≠ b`, the off-diagonal part `W_1` satisfies
    `W_1 G = 8 W_1` with `G = W_1^2 = diag(R R^T, R^T R)`, that is,
    `W_1^3 = 8 W_1`; equivalently `R R^T R = 8 R`. -/
theorem cutOffDiagonalPart_mul_cutGram :
    ∀ a b : Fin 6, a ≠ b → ∀ i j : Fin 10,
      sumFin10 (fun k => cutOffDiagonalPart a b i k * cutGram a b k j) =
        8 * cutOffDiagonalPart a b i j := by
  decide +kernel

/-- For every ordered pair `a ≠ b`, the trace of `R R^T` (the agreement-set
    diagonal of `G`) is `24` and the trace of `G` is `48`. -/
theorem cutGram_trace :
    ∀ a b : Fin 6, a ≠ b →
      sumFin10 (fun k => if agrees a b k then cutGram a b k k else 0) = 24 ∧
        sumFin10 (fun k => cutGram a b k k) = 48 := by
  decide

open Matrix

/-- The diagonal part `W_0 = A ⊕ B` of the cut of the pair `(a, b)`, as a
    Mathlib matrix over a commutative ring `R`. -/
def cutDiagonalMatrix (a b : Fin 6) (R : Type*) [CommRing R] : Matrix (Fin 10) (Fin 10) R :=
  Matrix.of fun i j => (cutDiagonalPart a b i j : R)

/-- The off-diagonal part `W_1` (blocks `R`, `R^T`) of the cut of the pair
    `(a, b)`, as a Mathlib matrix over a commutative ring `R`. -/
def cutOffDiagonalMatrix (a b : Fin 6) (R : Type*) [CommRing R] : Matrix (Fin 10) (Fin 10) R :=
  Matrix.of fun i j => (cutOffDiagonalPart a b i j : R)

/-- The coupled block matrix `W(c) = W_0 + c W_1`, in block form
    `[[A, c R], [c R^T, B]]` with respect to the cut `(S, T)` of the pair
    `(a, b)`, for `c` in a commutative ring `R`. -/
def switchedCoupling (a b : Fin 6) {R : Type*} [CommRing R] (c : R) :
    Matrix (Fin 10) (Fin 10) R :=
  cutDiagonalMatrix a b R + c • cutOffDiagonalMatrix a b R

/- An integer identity `∑_k f(i,k) g(k,j) = h(i,j)` over `Fin 10`, checked with
   the fold sum `sumFin10`, gives the matrix identity `F G = H` for the images
   of `f`, `g`, `h` in any commutative ring. -/
private theorem castMatrix_mul {R : Type*} [CommRing R] (f g h : Fin 10 → Fin 10 → ℤ)
    (hfg : ∀ i j, sumFin10 (fun k => f i k * g k j) = h i j) :
    (Matrix.of fun i j => (f i j : R)) * (Matrix.of fun i j => (g i j : R)) =
      Matrix.of fun i j => (h i j : R) := by
  ext i j
  have hc := congrArg (Int.cast : ℤ → R) (hfg i j)
  rw [sumFin10_eq_sum] at hc
  push_cast at hc
  simpa [Matrix.mul_apply] using hc

private theorem castMatrix_add {R : Type*} [CommRing R] (f g : Fin 10 → Fin 10 → ℤ) :
    (Matrix.of fun i j => (f i j : R)) + (Matrix.of fun i j => (g i j : R)) =
      Matrix.of fun i j => ((f i j + g i j : ℤ) : R) := by
  ext i j
  simp

/-- Over every commutative ring, for every ordered pair `a ≠ b`,
    `W_0 W_1 + W_1 W_0 = 0`. -/
theorem cutMatrices_anticommute (a b : Fin 6) (hab : a ≠ b) (R : Type*) [CommRing R] :
    cutDiagonalMatrix a b R * cutOffDiagonalMatrix a b R +
      cutOffDiagonalMatrix a b R * cutDiagonalMatrix a b R = 0 := by
  have h := castMatrix_mul (R := R) (fun i k => cutDiagonalPart a b i k)
    (fun k j => cutOffDiagonalPart a b k j)
    (fun i j => sumFin10 fun k => cutDiagonalPart a b i k * cutOffDiagonalPart a b k j)
    (fun _ _ => rfl)
  have h' := castMatrix_mul (R := R) (fun i k => cutOffDiagonalPart a b i k)
    (fun k j => cutDiagonalPart a b k j)
    (fun i j => sumFin10 fun k => cutOffDiagonalPart a b i k * cutDiagonalPart a b k j)
    (fun _ _ => rfl)
  rw [cutDiagonalMatrix, cutOffDiagonalMatrix, h, h', castMatrix_add]
  ext i j
  have := cutParts_anticommute a b hab i j
  rw [sumFin10_eq_sum, Finset.sum_add_distrib, ← sumFin10_eq_sum, ← sumFin10_eq_sum] at this
  have hc := congrArg (Int.cast : ℤ → R) this
  push_cast at hc
  simpa using hc

/-- Over every commutative ring, for every ordered pair `a ≠ b`,
    `W_0^2 + W_1^2 = 9 I`. -/
theorem cutMatrices_sq_add_sq (a b : Fin 6) (hab : a ≠ b) (R : Type*) [CommRing R] :
    cutDiagonalMatrix a b R * cutDiagonalMatrix a b R +
      cutOffDiagonalMatrix a b R * cutOffDiagonalMatrix a b R = (9 : R) • 1 := by
  have h := castMatrix_mul (R := R) (fun i k => cutDiagonalPart a b i k)
    (fun k j => cutDiagonalPart a b k j)
    (fun i j => sumFin10 fun k => cutDiagonalPart a b i k * cutDiagonalPart a b k j)
    (fun _ _ => rfl)
  have h' := castMatrix_mul (R := R) (fun i k => cutOffDiagonalPart a b i k)
    (fun k j => cutOffDiagonalPart a b k j)
    (fun i j => sumFin10 fun k => cutOffDiagonalPart a b i k * cutOffDiagonalPart a b k j)
    (fun _ _ => rfl)
  rw [cutDiagonalMatrix, cutOffDiagonalMatrix, h, h', castMatrix_add]
  ext i j
  have := cutParts_sq_add_sq a b hab i j
  rw [sumFin10_eq_sum, Finset.sum_add_distrib, ← sumFin10_eq_sum, ← sumFin10_eq_sum] at this
  have hc := congrArg (Int.cast : ℤ → R) this
  push_cast at hc
  by_cases hij : i = j
  · subst hij; simpa using hc
  · simpa [hij] using hc

/-- Over every commutative ring, for every ordered pair `a ≠ b`,
    `W_1^3 = 8 W_1`, and hence `G^2 = 8 G` for `G = W_1^2 = diag(R R^T, R^T R)`. -/
theorem cutOffDiagonalMatrix_cube (a b : Fin 6) (hab : a ≠ b) (R : Type*) [CommRing R] :
    cutOffDiagonalMatrix a b R * (cutOffDiagonalMatrix a b R * cutOffDiagonalMatrix a b R) =
      (8 : R) • cutOffDiagonalMatrix a b R := by
  have hG := castMatrix_mul (R := R) (fun i k => cutOffDiagonalPart a b i k)
    (fun k j => cutOffDiagonalPart a b k j) (fun i j => cutGram a b i j) (fun _ _ => rfl)
  have h3 := castMatrix_mul (R := R) (fun i k => cutOffDiagonalPart a b i k)
    (fun k j => cutGram a b k j) (fun i j => 8 * cutOffDiagonalPart a b i j)
    (cutOffDiagonalPart_mul_cutGram a b hab)
  rw [cutOffDiagonalMatrix, hG, h3]
  ext i j
  simp

/-- Over every commutative ring, for every ordered pair `a ≠ b`, the square of
    `G = W_1^2 = diag(R R^T, R^T R)` is `8 G`. -/
theorem cutGramMatrix_sq (a b : Fin 6) (hab : a ≠ b) (R : Type*) [CommRing R] :
    (cutOffDiagonalMatrix a b R * cutOffDiagonalMatrix a b R) *
        (cutOffDiagonalMatrix a b R * cutOffDiagonalMatrix a b R) =
      (8 : R) • (cutOffDiagonalMatrix a b R * cutOffDiagonalMatrix a b R) := by
  rw [Matrix.mul_assoc, cutOffDiagonalMatrix_cube a b hab, Matrix.mul_smul]

/-- Squared coupled block matrix. Over every commutative ring `R`, for every
    ordered pair `a ≠ b` and every `c : R`,
    `W(c)^2 = 9 I - (1 - c^2) G` with `G = W_1^2 = diag(R R^T, R^T R)`. -/
theorem switchedCoupling_mul_self (a b : Fin 6) (hab : a ≠ b) {R : Type*} [CommRing R]
    (c : R) :
    switchedCoupling a b c * switchedCoupling a b c =
      (9 : R) • 1 - (1 - c ^ 2) •
        (cutOffDiagonalMatrix a b R * cutOffDiagonalMatrix a b R) := by
  have h0 := cutMatrices_sq_add_sq a b hab R
  have hx := cutMatrices_anticommute a b hab R
  have h00 : cutDiagonalMatrix a b R * cutDiagonalMatrix a b R =
      (9 : R) • 1 - cutOffDiagonalMatrix a b R * cutOffDiagonalMatrix a b R :=
    eq_sub_of_add_eq h0
  have h10 : cutOffDiagonalMatrix a b R * cutDiagonalMatrix a b R =
      -(cutDiagonalMatrix a b R * cutOffDiagonalMatrix a b R) :=
    eq_neg_of_add_eq_zero_right hx
  simp only [switchedCoupling, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h00,
    h10]
  module

/-- Order-ten instance of the optical--dynamical block identity along a
    quadrature arc. For every ordered pair `a ≠ b` and every real `τ`, the real
    matrix `W(cos 2τ)` satisfies
    `W(cos 2τ)^2 = 9 I - sin^2(2τ) G`, where `G = W_1^2 = diag(R R^T, R^T R)`
    satisfies `G^2 = 8 G` (`cutGramMatrix_sq`) and has trace `48`, with trace
    `24` on the agreement set (`cutGram_trace`). Hence `W(cos 2τ)^2` equals
    `9 (1 - (8/9) sin^2(2τ))` on the `8`-eigenspace of `G` and `9` on its
    kernel. -/
theorem switchedCoupling_cos_two_mul_sq (a b : Fin 6) (hab : a ≠ b) (τ : ℝ) :
    switchedCoupling a b (Real.cos (2 * τ)) * switchedCoupling a b (Real.cos (2 * τ)) =
      (9 : ℝ) • 1 - Real.sin (2 * τ) ^ 2 •
        (cutOffDiagonalMatrix a b ℝ * cutOffDiagonalMatrix a b ℝ) := by
  rw [switchedCoupling_mul_self a b hab]
  have : 1 - Real.cos (2 * τ) ^ 2 = Real.sin (2 * τ) ^ 2 := by
    have := Real.sin_sq_add_cos_sq (2 * τ)
    linarith
  rw [this]

end TavisRudd.Papers.ConferenceNoiseMetastability
