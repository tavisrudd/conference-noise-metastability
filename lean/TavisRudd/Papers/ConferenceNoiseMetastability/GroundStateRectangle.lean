import TavisRudd.Papers.ConferenceNoiseMetastability.GroundStateClassification

/-!
# Order-ten ground states: the rectangle case and the full converse

Continuing `GroundStateClassification`, this module proves the converse half of
the manuscript's ground-state graph theorem: every ground state, that is every
`z : Fin 10 → ℂ` with unit-modulus coordinates and energy `E(z) = -15`, is a
common phase times a point of one of the fifteen quadrature circles
`s_a cos τ + i s_b sin τ` (`groundState_onCircle`).

- `positiveEigenvector_additive`: a `+3` eigenvector has the additive form
  `z_{ij} = A_i + B_j` on the grid, with apex `z_0 = ∑ A_i + ∑ B_j`;
- `mixedDifference_orthogonal`: if `|A_i + B_j| = 1` for all `i, j`, then
  `Re((A_i - A_{i'}) conj(B_j - B_{j'})) = 0`;
- `collinear_unit_twoValues`: three points of the unit circle whose differences
  are orthogonal to a fixed nonzero vector are not pairwise distinct, so each of
  the lists `A`, `B` takes at most two values;
- `rectangle_centered`: a rectangle inscribed in the unit circle is centred at
  the origin;
- `rectangleGroundState_onCircle`: a ground state with a nonconstant row and a
  nonconstant column lies on a circle through one row and one column
  eigenvector;
- `groundState_onCircle`: combining this with the one-direction cases of
  `GroundStateClassification`.

Not formalized here: the intersection pattern of the circles and the
identification of the locus with the doubled complete graph `K_6`.

Scope and trust boundary: the sign patterns are checked by kernel reduction
(`decide`); everything else is Mathlib algebra over `ℂ` and `ℝ`. No native
evaluation, external certificate, or project axiom.
-/

namespace TavisRudd.Papers.ConferenceNoiseMetastability

open Complex Matrix

/-! ## Additive form of the `+3` eigenspace -/

/-- Additive form. Every `z : Fin 10 → ℂ` with `C z = 3 z` has the form
    `z_{ij} = A_i + B_j` on the grid cells, with apex `z_0 = ∑_i A_i + ∑_j B_j`.
    The proof writes `z = ∑_a w_a s_a` with `w_a = (1/12) ∑_l s_a(l) z_l`, using
    `∑_a s_a s_a^T = 6 I + 2 C`, and reads off the row and column parts. -/
theorem positiveEigenvector_additive (z : Fin 10 → ℂ)
    (heig : orderTenConferenceMatrix ℂ *ᵥ z = (3 : ℂ) • z) :
    ∃ A B : Fin 3 → ℂ, (∀ i j, z (gridCell i j) = A i + B j) ∧
      z 0 = (∑ i, A i) + ∑ j, B j := by
  set w : Fin 6 → ℂ := fun a => (1 / 12) * ∑ l, (binaryEigenstate a l : ℂ) * z l with hw
  have hrep : ∀ k, z k = ∑ a, (binaryEigenstate a k : ℂ) * w a := by
    intro k
    have hout : ∀ l, ∑ a, (binaryEigenstate a k : ℂ) * (binaryEigenstate a l : ℂ) =
        (if k = l then 6 else 0) + 2 * (orderTenConference k l : ℂ) := by
      intro l
      have h := binaryEigenstate_outer k l
      rw [sumFin6_eq_sum] at h
      have hc := congrArg (Int.cast : ℤ → ℂ) h
      push_cast at hc
      rw [hc]
    have hz := congrFun heig k
    simp only [Matrix.mulVec, dotProduct, orderTenConferenceMatrix, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul] at hz
    calc z k = (1 / 12) * ∑ l, ((if k = l then 6 else 0) + 2 * (orderTenConference k l : ℂ)) * z l := by
          simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, if_true, mul_assoc, ← Finset.mul_sum, hz]
          ring
      _ = ∑ a, (binaryEigenstate a k : ℂ) * w a := by
          simp only [hw, Finset.mul_sum, ← hout, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
          ring
  have hgrid : ∀ i j : Fin 3,
      binaryEigenstate 0 (gridCell i j) = (if i = 0 then -1 else 1) ∧
      binaryEigenstate 1 (gridCell i j) = (if i = 1 then -1 else 1) ∧
      binaryEigenstate 2 (gridCell i j) = (if i = 2 then -1 else 1) ∧
      binaryEigenstate 3 (gridCell i j) = (if j = 0 then 1 else -1) ∧
      binaryEigenstate 4 (gridCell i j) = (if j = 1 then 1 else -1) ∧
      binaryEigenstate 5 (gridCell i j) = (if j = 2 then 1 else -1) := by
    decide
  have hapex : binaryEigenstate 0 0 = 1 ∧ binaryEigenstate 1 0 = 1 ∧ binaryEigenstate 2 0 = 1 ∧
      binaryEigenstate 3 0 = -1 ∧ binaryEigenstate 4 0 = -1 ∧ binaryEigenstate 5 0 = -1 := by
    decide
  refine ⟨fun i => (if i = 0 then -w 0 else w 0) + (if i = 1 then -w 1 else w 1) +
      (if i = 2 then -w 2 else w 2),
    fun j => (if j = 0 then w 3 else -w 3) + (if j = 1 then w 4 else -w 4) +
      (if j = 2 then w 5 else -w 5), ?_, ?_⟩
  · intro i j
    obtain ⟨g0, g1, g2, g3, g4, g5⟩ := hgrid i j
    rw [hrep, Fin.sum_univ_six, g0, g1, g2, g3, g4, g5]
    simp only [apply_ite (fun x : ℤ => (x : ℂ)), Int.cast_neg, Int.cast_one, ite_mul, neg_mul,
      one_mul]
    ring
  · obtain ⟨g0, g1, g2, g3, g4, g5⟩ := hapex
    rw [hrep, Fin.sum_univ_six, g0, g1, g2, g3, g4, g5]
    simp [Fin.sum_univ_three]
    ring

/-! ## Mixed differences and collinear points on the unit circle -/

/-- Mixed differences. If `|A_i + B_j| = 1` for all `i, j`, then
    `Re((A_i - A_{i'}) conj(B_j - B_{j'})) = 0` for all `i, i', j, j'`. -/
theorem mixedDifference_orthogonal (A B : Fin 3 → ℂ) (h : ∀ i j, normSq (A i + B j) = 1)
    (i i' j j' : Fin 3) :
    ((A i - A i') * (starRingEnd ℂ) (B j - B j')).re = 0 := by
  have h1 := h i j; have h2 := h i' j; have h3 := h i j'; have h4 := h i' j'
  rw [Complex.normSq_add] at h1 h2 h3 h4
  simp only [map_sub, mul_sub, sub_mul, Complex.sub_re]
  linarith

/-- Three points of the unit circle on one line. Let `e ≠ 0`, and let `P`,
    `P + d_1`, `P + d_2` have modulus one with `d_1, d_2` orthogonal to `e`
    (`Re(d_k conj e) = 0`). Then `d_1 = 0`, `d_2 = 0`, or `d_1 = d_2`. -/
theorem collinear_unit_twoValues {P d₁ d₂ e : ℂ} (he : e ≠ 0)
    (h₁ : (d₁ * (starRingEnd ℂ) e).re = 0) (h₂ : (d₂ * (starRingEnd ℂ) e).re = 0)
    (hP : normSq P = 1) (hP₁ : normSq (P + d₁) = 1) (hP₂ : normSq (P + d₂) = 1) :
    d₁ = 0 ∨ d₂ = 0 ∨ d₁ = d₂ := by
  have hn : 0 < normSq e := Complex.normSq_pos.2 he
  rw [Complex.normSq_apply] at hn hP hP₁ hP₂
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
    Complex.add_im] at h₁ h₂ hP₁ hP₂
  set n := e.re * e.re + e.im * e.im with hndef
  set R := -P.re * e.im + P.im * e.re with hR
  -- the component `T` of `d` along the direction orthogonal to `e`
  have key : ∀ d : ℂ, d.re * e.re - d.im * -e.im = 0 →
      (P.re + d.re) * (P.re + d.re) + (P.im + d.im) * (P.im + d.im) = 1 →
      (e.re * d.im - e.im * d.re) * (2 * R + (e.re * d.im - e.im * d.re)) = 0 ∧
      n * d.re = -(e.re * d.im - e.im * d.re) * e.im ∧
      n * d.im = (e.re * d.im - e.im * d.re) * e.re := by
    intro d hd hPd
    have E1 : n * d.re = -(e.re * d.im - e.im * d.re) * e.im := by
      rw [hndef]; linear_combination e.re * hd
    have E2 : n * d.im = (e.re * d.im - e.im * d.re) * e.re := by
      rw [hndef]; linear_combination e.im * hd
    refine ⟨?_, E1, E2⟩
    have hz : n * ((e.re * d.im - e.im * d.re) * (2 * R + (e.re * d.im - e.im * d.re))) = 0 := by
      have hq : 2 * (P.re * d.re + P.im * d.im) + d.re * d.re + d.im * d.im = 0 := by
        linear_combination hPd - hP
      rw [hR]
      linear_combination (n ^ 2) * hq
        - (2 * n * P.re + n * d.re - (e.re * d.im - e.im * d.re) * e.im) * E1
        - (2 * n * P.im + n * d.im + (e.re * d.im - e.im * d.re) * e.re) * E2
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd h hn.ne'
    · exact h
  obtain ⟨q₁, a₁, b₁⟩ := key d₁ h₁ hP₁
  obtain ⟨q₂, a₂, b₂⟩ := key d₂ h₂ hP₂
  have zero_of : ∀ d : ℂ, n * d.re = -(e.re * d.im - e.im * d.re) * e.im →
      n * d.im = (e.re * d.im - e.im * d.re) * e.re →
      e.re * d.im - e.im * d.re = 0 → d = 0 := by
    intro d hre him hT
    rw [hT] at hre him
    apply Complex.ext
    · simpa [hn.ne'] using hre
    · simpa [hn.ne'] using him
  rcases mul_eq_zero.1 q₁ with t₁ | t₁
  · exact Or.inl (zero_of d₁ a₁ b₁ t₁)
  rcases mul_eq_zero.1 q₂ with t₂ | t₂
  · exact Or.inr (Or.inl (zero_of d₂ a₂ b₂ t₂))
  right; right
  have hT : e.re * d₁.im - e.im * d₁.re = e.re * d₂.im - e.im * d₂.re := by linarith
  apply Complex.ext
  · apply mul_left_cancel₀ hn.ne'
    rw [a₁, a₂, hT]
  · apply mul_left_cancel₀ hn.ne'
    rw [b₁, b₂, hT]

/-! ## Two-valued lists and inscribed rectangles -/

/- A list of three values with a repeated value that is not constant has one
   odd index. -/
private theorem oddIndex (A : Fin 3 → ℂ) (htri : A 1 = A 0 ∨ A 2 = A 0 ∨ A 1 = A 2)
    (hnc : ∃ i i', A i ≠ A i') :
    ∃ p : Fin 3, ∃ α α' : ℂ, α ≠ α' ∧ A p = α' ∧ ∀ i, i ≠ p → A i = α := by
  obtain ⟨i, i', hne⟩ := hnc
  have h3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases htri with h | h | h
  · refine ⟨2, A 0, A 2, fun h2 => hne ?_, rfl, fun k hk => ?_⟩
    · rcases h3 i with rfl | rfl | rfl <;> rcases h3 i' with rfl | rfl | rfl <;> simp_all
    · rcases h3 k with rfl | rfl | rfl
      · rfl
      · exact h
      · exact absurd rfl hk
  · refine ⟨1, A 0, A 1, fun h1 => hne ?_, rfl, fun k hk => ?_⟩
    · rcases h3 i with rfl | rfl | rfl <;> rcases h3 i' with rfl | rfl | rfl <;> simp_all
    · rcases h3 k with rfl | rfl | rfl
      · rfl
      · exact absurd rfl hk
      · exact h
  · refine ⟨0, A 1, A 0, fun h0 => hne ?_, rfl, fun k hk => ?_⟩
    · rcases h3 i with rfl | rfl | rfl <;> rcases h3 i' with rfl | rfl | rfl <;> simp_all
    · rcases h3 k with rfl | rfl | rfl
      · exact absurd rfl hk
      · rfl
      · exact h.symm

/- Sum of a list with one odd index. -/
private theorem sum_oddIndex (A : Fin 3 → ℂ) (p : Fin 3) (α α' : ℂ) (hp : A p = α')
    (ho : ∀ i, i ≠ p → A i = α) : ∑ i, A i = 2 * α + α' := by
  rw [Fin.sum_univ_three]
  rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) p with rfl | rfl | rfl
  · rw [hp, ho 1 (by decide), ho 2 (by decide)]; ring
  · rw [hp, ho 0 (by decide), ho 2 (by decide)]; ring
  · rw [hp, ho 0 (by decide), ho 1 (by decide)]; ring

/-- Inscribed rectangles are centred. Let `α ≠ α'`, `β ≠ β'` be complex numbers
    with `|α + β| = |α' + β| = |α + β'| = |α' + β'| = 1` and
    `Re((α - α') conj(β - β')) = 0`. Then `α + α' + β + β' = 0`: the four points
    are the vertices of a rectangle inscribed in the unit circle, whose diagonals
    meet at the origin. -/
theorem rectangle_centered {α α' β β' : ℂ} (hα : α ≠ α') (hβ : β ≠ β')
    (h1 : normSq (α + β) = 1) (h2 : normSq (α' + β) = 1) (h3 : normSq (α + β') = 1)
    (h4 : normSq (α' + β') = 1)
    (hperp : ((α - α') * (starRingEnd ℂ) (β - β')).re = 0) :
    α + α' + β + β' = 0 := by
  have ha : 0 < normSq (α - α') := Complex.normSq_pos.2 (sub_ne_zero.2 hα)
  have hb : 0 < normSq (β - β') := Complex.normSq_pos.2 (sub_ne_zero.2 hβ)
  rw [Complex.normSq_apply] at h1 h2 h3 h4 ha hb
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im] at h1 h2 h3 h4 ha hb hperp
  set S1 := α.re + α'.re + β.re + β'.re with hS1
  set S2 := α.im + α'.im + β.im + β'.im with hS2
  have hSa : S1 * (α.re - α'.re) + S2 * (α.im - α'.im) = 0 := by
    rw [hS1, hS2]; linear_combination (1 / 2 : ℝ) * (h1 - h4 + h3 - h2)
  have hSd : S1 * (β.re - β'.re) + S2 * (β.im - β'.im) = 0 := by
    rw [hS1, hS2]; linear_combination (1 / 2 : ℝ) * (h1 - h4 + h2 - h3)
  set D := (α.re - α'.re) * (β.im - β'.im) - (α.im - α'.im) * (β.re - β'.re) with hD
  have hDsq : D * D = ((α.re - α'.re) * (α.re - α'.re) + (α.im - α'.im) * (α.im - α'.im)) *
      ((β.re - β'.re) * (β.re - β'.re) + (β.im - β'.im) * (β.im - β'.im)) := by
    rw [hD]; linear_combination (-1 : ℝ) *
      ((α.re - α'.re) * (β.re - β'.re) - (α.im - α'.im) * -(β.im - β'.im)) * hperp
  have hDne : D ≠ 0 := by
    intro h; rw [h, mul_zero] at hDsq
    exact absurd hDsq.symm (mul_pos ha hb).ne'
  have hre : S1 * D = 0 := by
    rw [hD]; linear_combination (β.im - β'.im) * hSa - (α.im - α'.im) * hSd
  have him : S2 * D = 0 := by
    rw [hD]; linear_combination -(β.re - β'.re) * hSa + (α.re - α'.re) * hSd
  have e1 : S1 = 0 := (mul_eq_zero.1 hre).resolve_right hDne
  have e2 : S2 = 0 := (mul_eq_zero.1 him).resolve_right hDne
  apply Complex.ext
  · simp only [Complex.add_re, Complex.zero_re]; linarith
  · simp only [Complex.add_im, Complex.zero_im]; linarith

/-! ## The rectangle case and the full converse -/

/- `Re(x conj y) = Re(y conj x)`. -/
private theorem re_mul_conj_comm (x y : ℂ) :
    (x * (starRingEnd ℂ) y).re = (y * (starRingEnd ℂ) x).re := by
  simp [Complex.mul_re]; ring

/- Half sum and half difference of two unit complex numbers `u, v`:
   `|(v + u)/2|^2 + |(v - u)/2|^2 = 1` and `Re(((v + u)/2) conj((v - u)/2)) = 0`. -/
private theorem halfSumDiff_unit {u v : ℂ} (hu : normSq u = 1) (hv : normSq v = 1) :
    normSq ((v + u) / 2) + normSq ((v - u) / 2) = 1 ∧
      ((v + u) / 2 * (starRingEnd ℂ) ((v - u) / 2)).re = 0 := by
  rw [Complex.normSq_apply] at hu hv
  constructor
  · simp only [Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
    nlinarith [hu, hv]
  · simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.conj_re,
      Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, map_div₀,
      map_sub, map_ofNat]
    nlinarith [hu, hv]

/-- The rectangle case. Let `z : Fin 10 → ℂ` have unit-modulus coordinates and
    energy `E(z) = -15`, and suppose that some row and some column of the grid
    are not constant. Then `z = c (s_p cos τ + i s_{3+q} sin τ)` for a row
    eigenvector `s_p`, a column eigenvector `s_{3+q}`, a unit complex `c` and a
    real `τ`. -/
theorem rectangleGroundState_onCircle (z : Fin 10 → ℂ) (hz : ∀ k, normSq (z k) = 1)
    (hE : phaseEnergy z = -15)
    (hB : ∃ i j j' : Fin 3, z (gridCell i j) ≠ z (gridCell i j'))
    (hA : ∃ i i' j : Fin 3, z (gridCell i j) ≠ z (gridCell i' j)) :
    ∃ p q : Fin 3, ∃ c : ℂ, normSq c = 1 ∧ ∃ τ : ℝ,
      z = c • quadratureCircle (rowLabel p) (columnLabel q) τ := by
  have heig := (phaseEnergy_eq_neg_fifteen_iff z hz).1 hE
  obtain ⟨A, B, hcell, hapex⟩ := positiveEigenvector_additive z heig
  have hAB : ∀ i j, normSq (A i + B j) = 1 := fun i j => by rw [← hcell]; exact hz _
  have hmix := mixedDifference_orthogonal A B hAB
  obtain ⟨j1, j2, hj⟩ : ∃ j j', B j ≠ B j' := by
    obtain ⟨i, j, j', h⟩ := hB
    exact ⟨j, j', fun h' => h (by rw [hcell, hcell, h'])⟩
  obtain ⟨i1, i2, hi⟩ : ∃ i i', A i ≠ A i' := by
    obtain ⟨i, i', j, h⟩ := hA
    exact ⟨i, i', fun h' => h (by rw [hcell, hcell, h'])⟩
  have hAtri : A 1 = A 0 ∨ A 2 = A 0 ∨ A 1 = A 2 := by
    have := collinear_unit_twoValues (P := A 0 + B j1) (d₁ := A 1 - A 0) (d₂ := A 2 - A 0)
      (e := B j1 - B j2) (sub_ne_zero.2 hj) (hmix 1 0 j1 j2) (hmix 2 0 j1 j2) (hAB 0 j1)
      (by rw [show A 0 + B j1 + (A 1 - A 0) = A 1 + B j1 by ring]; exact hAB 1 j1)
      (by rw [show A 0 + B j1 + (A 2 - A 0) = A 2 + B j1 by ring]; exact hAB 2 j1)
    rcases this with h | h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (Or.inl (sub_eq_zero.1 h))
    · exact Or.inr (Or.inr (by linear_combination h))
  have hBtri : B 1 = B 0 ∨ B 2 = B 0 ∨ B 1 = B 2 := by
    have hmix' : ∀ j j' i i', ((B j - B j') * (starRingEnd ℂ) (A i - A i')).re = 0 :=
      fun j j' i i' => by rw [re_mul_conj_comm]; exact hmix i i' j j'
    have := collinear_unit_twoValues (P := A i1 + B 0) (d₁ := B 1 - B 0) (d₂ := B 2 - B 0)
      (e := A i1 - A i2) (sub_ne_zero.2 hi) (hmix' 1 0 i1 i2) (hmix' 2 0 i1 i2) (hAB i1 0)
      (by rw [show A i1 + B 0 + (B 1 - B 0) = A i1 + B 1 by ring]; exact hAB i1 1)
      (by rw [show A i1 + B 0 + (B 2 - B 0) = A i1 + B 2 by ring]; exact hAB i1 2)
    rcases this with h | h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (Or.inl (sub_eq_zero.1 h))
    · exact Or.inr (Or.inr (by linear_combination h))
  obtain ⟨p, α, α', hαne, hAp, hAo⟩ := oddIndex A hAtri ⟨i1, i2, hi⟩
  obtain ⟨q, β, β', hβne, hBq, hBo⟩ := oddIndex B hBtri ⟨j1, j2, hj⟩
  have hother : ∀ p : Fin 3, ∃ i, i ≠ p := by decide
  obtain ⟨i0, hi0⟩ := hother p
  obtain ⟨j0, hj0⟩ := hother q
  have h1 : normSq (α + β) = 1 := by rw [← hAo i0 hi0, ← hBo j0 hj0]; exact hAB _ _
  have h2 : normSq (α' + β) = 1 := by rw [← hAp, ← hBo j0 hj0]; exact hAB _ _
  have h3 : normSq (α + β') = 1 := by rw [← hAo i0 hi0, ← hBq]; exact hAB _ _
  have h4 : normSq (α' + β') = 1 := by rw [← hAp, ← hBq]; exact hAB _ _
  have hperp : ((α - α') * (starRingEnd ℂ) (β - β')).re = 0 := by
    rw [← hAo i0 hi0, ← hAp, ← hBo j0 hj0, ← hBq]; exact hmix _ _ _ _
  have hS := rectangle_centered hαne hβne h1 h2 h3 h4 hperp
  obtain ⟨hn, ho⟩ := halfSumDiff_unit h1 h3
  obtain ⟨c, hc, τ, hx, hy⟩ := quadrature_normalForm hn ho
  refine ⟨p, q, c, hc, τ, ?_⟩
  obtain ⟨hR0, hRc, hC0, hCc⟩ := binaryEigenstate_grid
  have hsumA := sum_oddIndex A p α α' hAp hAo
  have hsumB := sum_oddIndex B q β β' hBq hBo
  funext k
  rcases gridCell_cover k with rfl | ⟨i, j, rfl⟩
  · simp only [Pi.smul_apply, smul_eq_mul, quadratureCircle, hR0, hC0]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, Int.cast_neg,
      Int.cast_one, mul_one, mul_neg]
    rw [hapex, hsumA, hsumB]
    linear_combination hS + hx - hy
  · simp only [Pi.smul_apply, smul_eq_mul, quadratureCircle, hRc, hCc, hcell]
    by_cases hip : i = p <;> by_cases hjq : j = q
    · rw [if_pos hip, if_pos hjq, hip, hjq, hAp, hBq]
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, Int.cast_neg,
        Int.cast_one, mul_one, mul_neg]
      linear_combination hS - hx + hy
    · rw [if_pos hip, if_neg hjq, hip, hAp, hBo j hjq]
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, Int.cast_neg,
        Int.cast_one, mul_one, mul_neg]
      linear_combination hS - hx - hy
    · rw [if_neg hip, if_pos hjq, hjq, hAo i hip, hBq]
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, Int.cast_neg,
        Int.cast_one, mul_one, mul_neg]
      linear_combination hx + hy
    · rw [if_neg hip, if_neg hjq, hAo i hip, hBo j hjq]
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, Int.cast_neg,
        Int.cast_one, mul_one, mul_neg]
      linear_combination hx - hy

/-- Converse classification of order-ten ground states. Every `z : Fin 10 → ℂ`
    with unit-modulus coordinates and energy `E(z) = -15` equals
    `c (s_a cos τ + i s_b sin τ)` for two distinct binary eigenvectors `s_a, s_b`
    (`a ≠ b` in `Fin 6`), a unit complex `c` and a real `τ`: modulo common phase,
    every ground state lies on one of the fifteen quadrature circles. -/
theorem groundState_onCircle (z : Fin 10 → ℂ) (hz : ∀ k, normSq (z k) = 1)
    (hE : phaseEnergy z = -15) :
    ∃ a b : Fin 6, a ≠ b ∧ ∃ c : ℂ, normSq c = 1 ∧ ∃ τ : ℝ,
      z = c • quadratureCircle a b τ := by
  by_cases hrow : ∀ i j : Fin 3, z (gridCell i j) = z (gridCell i 0)
  · obtain ⟨p, q, hpq, c, hc, τ, h⟩ := rowGroundState_onCircle z hz hE hrow
    refine ⟨rowLabel p, rowLabel q, ?_, c, hc, τ, h⟩
    intro h'; apply hpq; ext; simpa [rowLabel, Fin.ext_iff] using h'
  by_cases hcol : ∀ i j : Fin 3, z (gridCell i j) = z (gridCell 0 j)
  · obtain ⟨p, q, hpq, c, hc, τ, h⟩ := columnGroundState_onCircle z hz hE hcol
    refine ⟨columnLabel p, columnLabel q, ?_, c, hc, τ, h⟩
    intro h'; apply hpq; ext; simpa [columnLabel, Fin.ext_iff] using h'
  simp only [not_forall] at hrow hcol
  obtain ⟨i, j, hij⟩ := hrow
  obtain ⟨i', j', hij'⟩ := hcol
  obtain ⟨p, q, c, hc, τ, h⟩ :=
    rectangleGroundState_onCircle z hz hE ⟨i, j, 0, hij⟩ ⟨i', 0, j', hij'⟩
  refine ⟨rowLabel p, columnLabel q, ?_, c, hc, τ, h⟩
  simp only [rowLabel, columnLabel, ne_eq, Fin.ext_iff]
  omega

end TavisRudd.Papers.ConferenceNoiseMetastability
