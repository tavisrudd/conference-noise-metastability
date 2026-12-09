import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TavisRudd.Papers.ConferenceNoiseMetastability.GroundStateEnergy

/-!
# Classification of order-ten ground states

Index `Fin 10` by an apex `0` and the cells `gridCell i j = 1 + 3 i + j` of a
`3 × 3` grid. The row eigenvector `s_p` (`rowLabel p`, `p < 3`) is `-1` on row
`p` and `+1` elsewhere, including the apex; the column eigenvector `s_{3+q}`
(`columnLabel q`) is `+1` on column `q` and `-1` elsewhere, including the apex
(`binaryEigenstate_grid`). A ground state is a vector `z : Fin 10 → ℂ` with
unit-modulus coordinates and Kuramoto energy `E(z) = -15`, equivalently
`C z = 3 z` (`phaseEnergy_eq_neg_fifteen_iff`).

This module proves the case of the manuscript's classification in which the
grid array depends on one direction only:

- `unitTriple_sum_one`: three unit complex numbers with sum `1` contain an
  opposite pair, and the third is `1`;
- `quadrature_normalForm`: `|x|^2 + |y|^2 = 1` and `Re(x conj y) = 0` give
  `x = c cos τ`, `y = c i sin τ` with `|c| = 1`;
- `apex_eq_cellSum`: a `+3` eigenvector has `3 z_0 = ∑_{i,j} z_{ij}`;
- `rowGroundState_onCircle`, `columnGroundState_onCircle`: a ground state that
  is constant along every row (respectively every column) of the grid equals
  `c (s_a cos τ + i s_b sin τ)` for two distinct row (respectively column)
  eigenvectors `s_a, s_b`, a unit complex `c` and a real `τ`.

Not formalized here: ground states whose array varies in both directions, the
intersections of the circles, and the graph structure.

Scope and trust boundary: the sign patterns are checked by kernel reduction
(`decide`); everything else is Mathlib algebra over `ℂ` and `ℝ`. No native
evaluation, external certificate, or project axiom.
-/

namespace TavisRudd.Papers.ConferenceNoiseMetastability

open Complex Matrix

/-! ## Two algebraic lemmas -/

/-- Three unit complex numbers summing to `1`. If `|u| = |v| = |w| = 1` and
    `u + v + w = 1`, then two of them are opposite and the third is `1`. The
    proof uses `conj u = 1/u`, so that `1/u + 1/v + 1/w = 1`, and the identity
    `(u + v)(v + w)(w + u) = (u + v + w)(uv + vw + wu) - uvw`. -/
theorem unitTriple_sum_one {u v w : ℂ} (hu : normSq u = 1) (hv : normSq v = 1)
    (hw : normSq w = 1) (h : u + v + w = 1) :
    (u + v = 0 ∧ w = 1) ∨ (v + w = 0 ∧ u = 1) ∨ (w + u = 0 ∧ v = 1) := by
  have nu : (starRingEnd ℂ) u * u = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, hu]; simp
  have nv : (starRingEnd ℂ) v * v = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, hv]; simp
  have nw : (starRingEnd ℂ) w * w = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, hw]; simp
  have hc : (starRingEnd ℂ) u + (starRingEnd ℂ) v + (starRingEnd ℂ) w = 1 := by
    rw [← map_add, ← map_add, h, map_one]
  have key : (u + v) * (v + w) * (w + u) = 0 := by
    linear_combination (u * v + v * w + w * u) * h + (u * v * w) * hc
      - v * w * nu - u * w * nv - u * v * nw
  rcases mul_eq_zero.1 key with h12 | h3
  · rcases mul_eq_zero.1 h12 with h1 | h2
    · exact Or.inl ⟨h1, by linear_combination h - h1⟩
    · exact Or.inr (Or.inl ⟨h2, by linear_combination h - h2⟩)
  · exact Or.inr (Or.inr ⟨h3, by linear_combination h - h3⟩)

/-- Quadrature normal form. If `x, y ∈ ℂ` satisfy `|x|^2 + |y|^2 = 1` and
    `Re(x conj y) = 0`, then `x = c cos τ` and `y = c i sin τ` for some unit
    complex `c` and real `τ`. -/
theorem quadrature_normalForm {x y : ℂ} (hn : normSq x + normSq y = 1)
    (ho : (x * (starRingEnd ℂ) y).re = 0) :
    ∃ c : ℂ, normSq c = 1 ∧ ∃ τ : ℝ,
      x = c * (Real.cos τ : ℂ) ∧ y = c * ((Real.sin τ : ℂ) * I) := by
  by_cases hx : x = 0
  · subst hx
    refine ⟨y * (-I), ?_, Real.pi / 2, ?_, ?_⟩
    · simp at hn; simp [Complex.normSq_mul, hn]
    · simp
    · simp only [Real.sin_pi_div_two, Complex.ofReal_one, one_mul]
      ring_nf; rw [Complex.I_sq]; ring
  · set r : ℝ := Real.sqrt (normSq x) with hr
    have hx2 : 0 < normSq x := Complex.normSq_pos.2 hx
    have hr0 : 0 < r := Real.sqrt_pos.2 hx2
    have hrr : r * r = normSq x := Real.mul_self_sqrt hx2.le
    set q : ℝ := (y * (starRingEnd ℂ) x).im / r with hq
    -- `y conj x` is purely imaginary
    have hpure : (y * (starRingEnd ℂ) x).re = 0 := by
      have : (y * (starRingEnd ℂ) x).re = (x * (starRingEnd ℂ) y).re := by
        simp [Complex.mul_re]; ring
      rw [this, ho]
    have hyx : normSq (y * (starRingEnd ℂ) x) = normSq y * normSq x := by
      simp [Complex.normSq_mul]
    have hq2 : q ^ 2 + r ^ 2 = 1 := by
      have him : (y * (starRingEnd ℂ) x).im ^ 2 = normSq y * normSq x := by
        rw [← hyx, Complex.normSq_apply, hpure]; ring
      rw [hq, div_pow, him, sq r, hrr]
      field_simp
      linarith
    have hq1 : -1 ≤ q ∧ q ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg r]
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    refine ⟨x / r, ?_, Real.arcsin q, ?_, ?_⟩
    · rw [Complex.normSq_div, Complex.normSq_ofReal, hrr, div_self hx2.ne']
    · rw [Real.cos_arcsin]
      have : Real.sqrt (1 - q ^ 2) = r := by
        rw [show 1 - q ^ 2 = r ^ 2 by linarith]
        exact Real.sqrt_sq hr0.le
      rw [this, div_mul_cancel₀ x hrC]
    · rw [Real.sin_arcsin hq1.1 hq1.2]
      have hxx : x * (starRingEnd ℂ) x = ((r * r : ℝ) : ℂ) := by
        rw [hrr, Complex.mul_conj]
      have hyc : y * (starRingEnd ℂ) x = ((y * (starRingEnd ℂ) x).im : ℂ) * I := by
        apply Complex.ext <;> simp [hpure]
      have : y * ((r * r : ℝ) : ℂ) = ((y * (starRingEnd ℂ) x).im : ℂ) * I * x := by
        rw [← hxx, ← hyc]; ring
      rw [hq]
      push_cast
      field_simp
      push_cast at this
      linear_combination this

/-! ## Grid coordinates -/

/-- The grid cell in row `i` and column `j` (`i, j : Fin 3`), the coordinate
    `1 + 3 i + j` of `Fin 10`; coordinate `0` is the apex. -/
def gridCell (i j : Fin 3) : Fin 10 := ⟨1 + 3 * i.val + j.val, by omega⟩

/-- The label in `Fin 6` of the row eigenvector for row `p`: `s_p` is `-1` on row
    `p` and `+1` elsewhere, including the apex. -/
def rowLabel (p : Fin 3) : Fin 6 := ⟨p.val, by omega⟩

/-- The label in `Fin 6` of the column eigenvector for column `q`: `s_{3+q}` is
    `+1` on column `q` and `-1` elsewhere, including the apex. -/
def columnLabel (q : Fin 3) : Fin 6 := ⟨3 + q.val, by omega⟩

/-- Every coordinate is the apex or a grid cell. -/
theorem gridCell_cover : ∀ k : Fin 10, k = 0 ∨ ∃ i j : Fin 3, k = gridCell i j := by
  decide

/-- Sign pattern of the row and column eigenvectors on the apex and the cells. -/
theorem binaryEigenstate_grid :
    (∀ p : Fin 3, binaryEigenstate (rowLabel p) 0 = 1) ∧
    (∀ p i j : Fin 3, binaryEigenstate (rowLabel p) (gridCell i j) = if i = p then -1 else 1) ∧
    (∀ q : Fin 3, binaryEigenstate (columnLabel q) 0 = -1) ∧
    (∀ q i j : Fin 3, binaryEigenstate (columnLabel q) (gridCell i j) = if j = q then 1 else -1) := by
  decide

/- The apex row of the conference matrix. -/
private theorem apexRow : ∀ k : Fin 10, orderTenConference 0 k = if k = 0 then 0 else 1 := by
  decide

/-- Apex equation of a `+3` eigenvector: if `C z = 3 z`, then three times the
    apex coordinate is the sum of the nine cell coordinates. -/
theorem apex_eq_cellSum (z : Fin 10 → ℂ)
    (heig : orderTenConferenceMatrix ℂ *ᵥ z = (3 : ℂ) • z) :
    3 * z 0 = ∑ i : Fin 3, ∑ j : Fin 3, z (gridCell i j) := by
  have h := congrFun heig 0
  simp only [Matrix.mulVec, dotProduct, orderTenConferenceMatrix, Matrix.of_apply,
    Pi.smul_apply, smul_eq_mul, apexRow] at h
  rw [← h]
  simp [Fin.sum_univ_succ, Fin.sum_univ_three, gridCell]
  ring

/-! ## Ground states depending on one grid direction -/

/- Every index of `Fin 3` is one of three distinct indices. -/
private theorem fin3_cases : ∀ i p q t : Fin 3, p ≠ q → p ≠ t → q ≠ t →
    i = p ∨ i = q ∨ i = t := by
  decide

/- Parallelogram data for two unit complex numbers `a, b`:
   `|(a - b)/2|^2 + |(a + b)/2|^2 = 1` and `Re(((a - b)/2) conj((a + b)/2)) = 0`,
   and the same with `a` replaced by `-a`. -/
private theorem halfSumDiff {a b : ℂ} (ha : normSq a = 1) (hb : normSq b = 1) :
    normSq ((a - b) / 2) + normSq ((a + b) / 2) = 1 ∧
      ((a - b) / 2 * (starRingEnd ℂ) ((a + b) / 2)).re = 0 := by
  rw [Complex.normSq_apply] at ha hb
  constructor
  · simp only [Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
    nlinarith [ha, hb]
  · simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.conj_re,
      Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, map_div₀,
      map_add, map_ofNat]
    nlinarith [ha, hb]

/-- Row pairs. Let `z : Fin 10 → ℂ` take the value `r_i` on every cell of row
    `i`, with `|z_0| = 1`, and let `p, q, t` be the three rows. If `|r_p| = 1`,
    `r_p + r_q = 0` and `r_t = z_0`, then `z = c (s_p cos τ + i s_q sin τ)` for a
    unit complex `c` and a real `τ`, where `s_p, s_q` are the row eigenvectors. -/
theorem rowPair_onCircle (z : Fin 10 → ℂ) (r : Fin 3 → ℂ) {p q t : Fin 3}
    (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t)
    (hcell : ∀ i j, z (gridCell i j) = r i) (h0 : normSq (z 0) = 1)
    (hr : normSq (r p) = 1) (hopp : r p + r q = 0) (hthird : r t = z 0) :
    ∃ c : ℂ, normSq c = 1 ∧ ∃ τ : ℝ,
      z = c • quadratureCircle (rowLabel p) (rowLabel q) τ := by
  obtain ⟨hn, ho⟩ := halfSumDiff h0 hr
  obtain ⟨c, hc, τ, hx, hy⟩ := quadrature_normalForm hn ho
  refine ⟨c, hc, τ, ?_⟩
  obtain ⟨hR0, hRc, -, -⟩ := binaryEigenstate_grid
  funext k
  rcases gridCell_cover k with rfl | ⟨i, j, rfl⟩
  · simp only [Pi.smul_apply, smul_eq_mul, quadratureCircle, hR0]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, Int.cast_neg,
      Int.cast_one, mul_one, mul_neg]
    linear_combination hx + hy
  · simp only [Pi.smul_apply, smul_eq_mul, quadratureCircle, hRc, hcell]
    rcases fin3_cases i p q t hpq hpt hqt with rfl | rfl | rfl
    · rw [if_pos rfl, if_neg hpq]
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, Int.cast_neg,
      Int.cast_one, mul_one, mul_neg]
      linear_combination (-1 : ℂ) * hx + hy
    · rw [if_neg (Ne.symm hpq), if_pos rfl]
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, Int.cast_neg,
      Int.cast_one, mul_one, mul_neg]
      linear_combination hx - hy + hopp
    · rw [if_neg (Ne.symm hpt), if_neg (Ne.symm hqt)]
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, Int.cast_neg,
      Int.cast_one, mul_one, mul_neg]
      linear_combination hx + hy + hthird

/-- Column pairs. Let `z : Fin 10 → ℂ` take the value `r_j` on every cell of
    column `j`, with `|z_0| = 1`, and let `p, q, t` be the three columns. If
    `|r_p| = 1`, `r_p + r_q = 0` and `r_t = z_0`, then
    `z = c (s_{3+p} cos τ + i s_{3+q} sin τ)` for a unit complex `c` and a real
    `τ`, where `s_{3+p}, s_{3+q}` are the column eigenvectors. -/
theorem columnPair_onCircle (z : Fin 10 → ℂ) (r : Fin 3 → ℂ) {p q t : Fin 3}
    (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t)
    (hcell : ∀ i j, z (gridCell i j) = r j) (h0 : normSq (z 0) = 1)
    (hr : normSq (r p) = 1) (hopp : r p + r q = 0) (hthird : r t = z 0) :
    ∃ c : ℂ, normSq c = 1 ∧ ∃ τ : ℝ,
      z = c • quadratureCircle (columnLabel p) (columnLabel q) τ := by
  obtain ⟨hn, ho⟩ := halfSumDiff hr h0
  have hn' : normSq ((r p - z 0) / 2) + normSq (-((r p + z 0) / 2)) = 1 := by
    rw [Complex.normSq_neg]; exact hn
  have ho' : ((r p - z 0) / 2 * (starRingEnd ℂ) (-((r p + z 0) / 2))).re = 0 := by
    rw [map_neg, mul_neg, Complex.neg_re, ho, neg_zero]
  obtain ⟨c, hc, τ, hx, hy⟩ := quadrature_normalForm hn' ho'
  refine ⟨c, hc, τ, ?_⟩
  obtain ⟨-, -, hC0, hCc⟩ := binaryEigenstate_grid
  funext k
  rcases gridCell_cover k with rfl | ⟨i, j, rfl⟩
  · simp only [Pi.smul_apply, smul_eq_mul, quadratureCircle, hC0]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, Int.cast_neg,
      Int.cast_one, mul_one, mul_neg]
    linear_combination (-1 : ℂ) * hx - hy
  · simp only [Pi.smul_apply, smul_eq_mul, quadratureCircle, hCc, hcell]
    rcases fin3_cases j p q t hpq hpt hqt with rfl | rfl | rfl
    · rw [if_pos rfl, if_neg hpq]
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, Int.cast_neg,
      Int.cast_one, mul_one, mul_neg]
      linear_combination hx - hy
    · rw [if_neg (Ne.symm hpq), if_pos rfl]
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, Int.cast_neg,
      Int.cast_one, mul_one, mul_neg]
      linear_combination (-1 : ℂ) * hx + hy + hopp
    · rw [if_neg (Ne.symm hpt), if_neg (Ne.symm hqt)]
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, Int.cast_neg,
      Int.cast_one, mul_one, mul_neg]
      linear_combination (-1 : ℂ) * hx - hy + hthird

/-- Ground states that are constant along rows. Let `z : Fin 10 → ℂ` have
    unit-modulus coordinates and energy `E(z) = -15`, and suppose that on every
    row of the grid all three cells carry the same value. Then
    `z = c (s_p cos τ + i s_q sin τ)` for two distinct rows `p ≠ q`, a unit
    complex `c` and a real `τ`: `z` is a common phase times a point of the
    quadrature circle through two row eigenvectors. -/
theorem rowGroundState_onCircle (z : Fin 10 → ℂ) (hz : ∀ k, normSq (z k) = 1)
    (hE : phaseEnergy z = -15) (hrow : ∀ i j : Fin 3, z (gridCell i j) = z (gridCell i 0)) :
    ∃ p q : Fin 3, p ≠ q ∧ ∃ c : ℂ, normSq c = 1 ∧ ∃ τ : ℝ,
      z = c • quadratureCircle (rowLabel p) (rowLabel q) τ := by
  have heig := (phaseEnergy_eq_neg_fifteen_iff z hz).1 hE
  set r : Fin 3 → ℂ := fun i => z (gridCell i 0) with hrdef
  have hcell : ∀ i j : Fin 3, z (gridCell i j) = r i := hrow
  have hap := apex_eq_cellSum z heig
  simp only [hcell, Fin.sum_univ_three] at hap
  have hz0 : z 0 = r 0 + r 1 + r 2 := by linear_combination hap / 3
  have hn0 : normSq (z 0) = 1 := hz 0
  have hne : z 0 ≠ 0 := by
    intro h; rw [h, Complex.normSq_zero] at hn0; exact zero_ne_one hn0
  have hr : ∀ i, normSq (r i) = 1 := fun i => hz _
  have hu : ∀ i, normSq (r i / z 0) = 1 := fun i => by
    rw [Complex.normSq_div, hr i, hn0, div_one]
  have hsum : r 0 / z 0 + r 1 / z 0 + r 2 / z 0 = 1 := by
    rw [← add_div, ← add_div, ← hz0, div_self hne]
  have hdiv : ∀ a b : ℂ, a / z 0 + b / z 0 = 0 → a + b = 0 := fun a b h => by
    rw [← add_div, div_eq_zero_iff] at h; exact h.resolve_right hne
  have hone : ∀ a : ℂ, a / z 0 = 1 → a = z 0 := fun a h => (div_eq_one_iff_eq hne).1 h
  rcases unitTriple_sum_one (hu 0) (hu 1) (hu 2) hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨c, hc, τ, h⟩ := rowPair_onCircle z r (p := 0) (q := 1) (t := 2) (by decide) (by decide)
      (by decide) hcell hn0 (hr 0) (hdiv _ _ h1) (hone _ h2)
    exact ⟨0, 1, by decide, c, hc, τ, h⟩
  · obtain ⟨c, hc, τ, h⟩ := rowPair_onCircle z r (p := 1) (q := 2) (t := 0) (by decide) (by decide)
      (by decide) hcell hn0 (hr 1) (hdiv _ _ h1) (hone _ h2)
    exact ⟨1, 2, by decide, c, hc, τ, h⟩
  · obtain ⟨c, hc, τ, h⟩ := rowPair_onCircle z r (p := 2) (q := 0) (t := 1) (by decide) (by decide)
      (by decide) hcell hn0 (hr 2) (hdiv _ _ h1) (hone _ h2)
    exact ⟨2, 0, by decide, c, hc, τ, h⟩

/-- Ground states that are constant along columns. Let `z : Fin 10 → ℂ`
    have unit-modulus coordinates and energy `E(z) = -15`, and suppose that on
    every column of the grid all three cells carry the same value. Then
    `z = c (s_{3+p} cos τ + i s_{3+q} sin τ)` for two distinct columns `p ≠ q`, a
    unit complex `c` and a real `τ`. -/
theorem columnGroundState_onCircle (z : Fin 10 → ℂ) (hz : ∀ k, normSq (z k) = 1)
    (hE : phaseEnergy z = -15) (hcol : ∀ i j : Fin 3, z (gridCell i j) = z (gridCell 0 j)) :
    ∃ p q : Fin 3, p ≠ q ∧ ∃ c : ℂ, normSq c = 1 ∧ ∃ τ : ℝ,
      z = c • quadratureCircle (columnLabel p) (columnLabel q) τ := by
  have heig := (phaseEnergy_eq_neg_fifteen_iff z hz).1 hE
  set r : Fin 3 → ℂ := fun j => z (gridCell 0 j) with hrdef
  have hcell : ∀ i j : Fin 3, z (gridCell i j) = r j := hcol
  have hap := apex_eq_cellSum z heig
  simp only [hcell, Fin.sum_univ_three] at hap
  have hz0 : z 0 = r 0 + r 1 + r 2 := by linear_combination hap / 3
  have hn0 : normSq (z 0) = 1 := hz 0
  have hne : z 0 ≠ 0 := by
    intro h; rw [h, Complex.normSq_zero] at hn0; exact zero_ne_one hn0
  have hr : ∀ i, normSq (r i) = 1 := fun i => hz _
  have hu : ∀ i, normSq (r i / z 0) = 1 := fun i => by
    rw [Complex.normSq_div, hr i, hn0, div_one]
  have hsum : r 0 / z 0 + r 1 / z 0 + r 2 / z 0 = 1 := by
    rw [← add_div, ← add_div, ← hz0, div_self hne]
  have hdiv : ∀ a b : ℂ, a / z 0 + b / z 0 = 0 → a + b = 0 := fun a b h => by
    rw [← add_div, div_eq_zero_iff] at h; exact h.resolve_right hne
  have hone : ∀ a : ℂ, a / z 0 = 1 → a = z 0 := fun a h => (div_eq_one_iff_eq hne).1 h
  rcases unitTriple_sum_one (hu 0) (hu 1) (hu 2) hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨c, hc, τ, h⟩ := columnPair_onCircle z r (p := 0) (q := 1) (t := 2) (by decide) (by decide)
      (by decide) hcell hn0 (hr 0) (hdiv _ _ h1) (hone _ h2)
    exact ⟨0, 1, by decide, c, hc, τ, h⟩
  · obtain ⟨c, hc, τ, h⟩ := columnPair_onCircle z r (p := 1) (q := 2) (t := 0) (by decide) (by decide)
      (by decide) hcell hn0 (hr 1) (hdiv _ _ h1) (hone _ h2)
    exact ⟨1, 2, by decide, c, hc, τ, h⟩
  · obtain ⟨c, hc, τ, h⟩ := columnPair_onCircle z r (p := 2) (q := 0) (t := 1) (by decide) (by decide)
      (by decide) hcell hn0 (hr 2) (hdiv _ _ h1) (hone _ h2)
    exact ⟨2, 0, by decide, c, hc, τ, h⟩

end TavisRudd.Papers.ConferenceNoiseMetastability
