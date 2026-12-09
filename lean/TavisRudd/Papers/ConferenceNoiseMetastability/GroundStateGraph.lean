import TavisRudd.Papers.ConferenceNoiseMetastability.GroundStateCircles

/-!
# The ground-state locus as six points and thirty arcs

Write `γ_ab(τ) = s_a cos τ + i s_b sin τ` (`quadratureCircle a b τ`). Two vectors
are identified modulo common phase when one is a unit complex multiple of the
other. This module completes the formal account of the manuscript's
ground-state graph theorem:

- `quadratureCircle_swap`, `quadratureCircle_add_int_mul_pi`: `γ_ba` is a phase
  times a reparametrized `γ_ab`, and `γ_ab(τ + n π) = (-1)^n γ_ab(τ)`, so the
  circles may be indexed by `a < b` and `τ ∈ ℝ/πℤ`;
- `quadratureCircle_modPhase`: modulo phase, `γ_ab` takes each value for only
  one `τ` in `ℝ/πℤ`;
- `quadratureCircle_eq_exp`: coordinate `k` of `γ_ab(τ)` is
  `s_a(k) exp(i s_a(k) s_b(k) τ)`, so every circle is a straight line in the
  phase torus (a closed geodesic of the flat metric);
- `quadratureCircle_binary_sin_two_mul`, `binaryEigenstate_modPhase_injective`:
  a point of `γ_ab` is a binary state modulo phase only where `sin 2τ = 0`,
  that is at `s_a` (`τ ∈ πℤ`) and `s_b` (`τ ∈ π/2 + πℤ`), and distinct binary
  states are distinct modulo phase;
- `arcPoint`, `arcPoint_continuous`, `arcPoint_endpoints`, `arcPoint_ne_binary`,
  `arcPoint_unique`, `arcIndex_card`: the thirty open arcs `(a, b, ε)`, `a < b`,
  `ε ∈ {0, 1}`, parametrized by `t ∈ (0, π/2)`, are continuous, contain no
  binary state, are pairwise disjoint and injectively parametrized modulo
  phase, and each joins `s_a` and `s_b`;
- `groundStateLocus_decomposition`: a unit-modulus `z` has `E(z) = -15` exactly
  when it is a phase times a binary state or a phase times an arc point;
- `phaseEnergy_smul`: `E(c z) = |c|^2 E(z)`.

Not formalized: the quotient by common phase as a topological space, the
homeomorphism of the locus with the geometric realization of the doubled
complete graph `K_6`, and its first Betti number; the manuscript derives these
after the theorem. "Geodesic" is formalized as the affine dependence of every
phase on `τ`; the identification of such straight lines with geodesics of the
flat quotient metric is not formalized.

Scope and trust boundary: the sign values `s_a(k) = ±1` and the finite
counts are checked by kernel reduction (`decide`); everything else is Mathlib
algebra and real analysis. No native evaluation, external certificate, or
project axiom.
-/

namespace TavisRudd.Papers.ConferenceNoiseMetastability

open Complex

/-! ## Elementary properties of the circles -/

/-- Exchanging the two labels: `s_b cos τ + i s_a sin τ = -i (s_a cos(π/2 + τ) + i s_b sin(π/2 + τ))`. -/
theorem quadratureCircle_swap (a b : Fin 6) (τ : ℝ) :
    quadratureCircle b a τ = (-I) • quadratureCircle a b (Real.pi / 2 + τ) := by
  funext k
  simp only [quadratureCircle, Pi.smul_apply, smul_eq_mul, Real.cos_add, Real.sin_add,
    Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub, zero_add,
    Complex.ofReal_mul, Complex.ofReal_neg]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Shifting the parameter by `π`: `γ(τ + n π) = (-1)^n γ(τ)` for every integer `n`,
    where `γ(τ) = s_a cos τ + i s_b sin τ`. -/
theorem quadratureCircle_add_int_mul_pi (a b : Fin 6) (τ : ℝ) (n : ℤ) :
    quadratureCircle a b (τ + n * Real.pi) = ((-1 : ℂ) ^ n) • quadratureCircle a b τ := by
  funext k
  simp only [quadratureCircle, Pi.smul_apply, smul_eq_mul, Real.cos_add_int_mul_pi,
    Real.sin_add_int_mul_pi, Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_neg,
    Complex.ofReal_one]
  ring

/-- Straight arcs. Coordinate `k` of `s_a cos τ + i s_b sin τ` equals
    `s_a(k) exp(i s_a(k) s_b(k) τ)`: every coordinate has modulus one and phase
    affine in `τ` with slope `±1`, so each circle is a straight line (a closed
    geodesic of the flat metric) in the phase torus. -/
theorem quadratureCircle_eq_exp (a b : Fin 6) (τ : ℝ) (k : Fin 10) :
    quadratureCircle a b τ k =
      (binaryEigenstate a k : ℂ) *
        Complex.exp (((binaryEigenstate a k * binaryEigenstate b k : ℤ) * τ : ℝ) * I) := by
  have hs : ∀ (a : Fin 6) (k : Fin 10), binaryEigenstate a k = 1 ∨ binaryEigenstate a k = -1 := by
    decide
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rcases hs a k with ha | ha <;> rcases hs b k with hb | hb <;>
    simp [quadratureCircle, ha, hb, Real.cos_neg, Real.sin_neg] <;> ring

/- A relation among at most five binary eigenvectors has zero coefficients. -/
private theorem relation_zero (lam : Fin 6 → ℂ)
    (h : ∀ k : Fin 10, ∑ y, lam y * (binaryEigenstate y k : ℂ) = 0) {y : Fin 6} (hy : lam y = 0) :
    ∀ x, lam x = 0 :=
  fun x => (binaryEigenstate_relation_const lam h x y).trans hy

/-- Binary points of a circle. If `c (s_a cos τ + i s_b sin τ) = d s_x` with
    `a ≠ b`, `c ≠ 0` and `d ≠ 0`, then `sin 2τ = 0`. -/
theorem quadratureCircle_binary_sin_two_mul {a b x : Fin 6} (hab : a ≠ b) {c d : ℂ}
    (hc : c ≠ 0) (hd : d ≠ 0) {τ : ℝ}
    (heq : c • quadratureCircle a b τ = fun k => d * (binaryEigenstate x k : ℂ)) :
    Real.sin (2 * τ) = 0 := by
  set lam : Fin 6 → ℂ := fun y => (if y = a then c * Real.cos τ else 0) +
    (if y = b then c * (Real.sin τ * I) else 0) - (if y = x then d else 0) with hlam
  have hrel : ∀ k : Fin 10, ∑ y, lam y * (binaryEigenstate y k : ℂ) = 0 := by
    intro k
    have hk := congrFun heq k
    simp only [Pi.smul_apply, smul_eq_mul, quadratureCircle, Complex.ofReal_mul,
      Complex.ofReal_intCast] at hk
    simp only [hlam, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    linear_combination hk
  have hthree : ∀ a b x : Fin 6, ∃ y : Fin 6, y ≠ a ∧ y ≠ b ∧ y ≠ x := by decide
  obtain ⟨y, hya, hyb, hyx⟩ := hthree a b x
  have hzero := relation_zero lam hrel (y := y) (by simp [hlam, hya, hyb, hyx])
  rw [Real.sin_two_mul]
  by_cases hxa : x = a
  · have hlb := hzero b
    simp [hlam, Ne.symm hab, hxa, hc] at hlb
    rw [← Complex.ofReal_sin] at hlb
    have hs : Real.sin τ = 0 := by exact_mod_cast hlb
    rw [hs]; ring
  · by_cases hxb : x = b
    · have hla := hzero a
      simp [hlam, hab, hxb, hc] at hla
      rw [← Complex.ofReal_cos] at hla
      have hs : Real.cos τ = 0 := by exact_mod_cast hla
      rw [hs]; ring
    · exfalso
      have hlx := hzero x
      simp [hlam, hxa, hxb] at hlx
      exact hd hlx

/-- Each circle is traversed once modulo phase. If
    `c (s_a cos τ + i s_b sin τ) = c' (s_a cos τ' + i s_b sin τ')` with `a ≠ b`
    and `c ≠ 0`, then `τ' - τ ∈ π ℤ`. -/
theorem quadratureCircle_modPhase {a b : Fin 6} (hab : a ≠ b) {c c' : ℂ} (hc : c ≠ 0)
    {τ τ' : ℝ} (heq : c • quadratureCircle a b τ = c' • quadratureCircle a b τ') :
    ∃ n : ℤ, τ' = τ + n * Real.pi := by
  set lam : Fin 6 → ℂ := fun y => (if y = a then c * Real.cos τ - c' * Real.cos τ' else 0) +
    (if y = b then (c * Real.sin τ - c' * Real.sin τ') * I else 0) with hlam
  have hrel : ∀ k : Fin 10, ∑ y, lam y * (binaryEigenstate y k : ℂ) = 0 := by
    intro k
    have hk := congrFun heq k
    simp only [Pi.smul_apply, smul_eq_mul, quadratureCircle, Complex.ofReal_mul,
      Complex.ofReal_intCast] at hk
    simp only [hlam, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    linear_combination hk
  have hthree : ∀ a b : Fin 6, ∃ y : Fin 6, y ≠ a ∧ y ≠ b := by decide
  obtain ⟨y, hya, hyb⟩ := hthree a b
  have hzero := relation_zero lam hrel (y := y) (by simp [hlam, hya, hyb])
  have h1 := hzero a
  have h2 := hzero b
  simp only [hlam, if_neg hab, add_zero, ↓reduceIte] at h1
  simp only [hlam, if_neg (Ne.symm hab), zero_add, ↓reduceIte] at h2
  have h2' : c * Real.sin τ - c' * Real.sin τ' = 0 :=
    (mul_eq_zero.1 h2).resolve_right Complex.I_ne_zero
  have hs : c * (Real.sin (τ' - τ) : ℂ) = 0 := by
    rw [Real.sin_sub, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
    linear_combination (Real.sin τ' : ℂ) * h1 - (Real.cos τ' : ℂ) * h2'
  have hs' : Real.sin (τ' - τ) = 0 := by
    have := (mul_eq_zero.1 hs).resolve_left hc
    exact_mod_cast this
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs'
  exact ⟨n, by linarith⟩

/-- Distinct binary states are distinct modulo phase: if `d s_x = d' s_y` with
    `d ≠ 0`, then `x = y`. -/
theorem binaryEigenstate_modPhase_injective {x y : Fin 6} {d d' : ℂ} (hd : d ≠ 0)
    (heq : (fun k => d * (binaryEigenstate x k : ℂ)) = fun k => d' * (binaryEigenstate y k : ℂ)) :
    x = y := by
  by_contra hxy
  set lam : Fin 6 → ℂ := fun w => (if w = x then d else 0) - (if w = y then d' else 0) with hlam
  have hrel : ∀ k : Fin 10, ∑ w, lam w * (binaryEigenstate w k : ℂ) = 0 := by
    intro k
    have hk := congrFun heq k
    simp only [hlam, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    linear_combination hk
  have htwo : ∀ x y : Fin 6, ∃ w : Fin 6, w ≠ x ∧ w ≠ y := by decide
  obtain ⟨w, hwx, hwy⟩ := htwo x y
  have hzero := relation_zero lam hrel (y := w) (by simp [hlam, hwx, hwy])
  have hx := hzero x
  simp only [hlam, if_pos rfl, if_neg hxy, sub_zero] at hx
  exact hd hx

/-! ## Arcs -/

/-- The energy is invariant under a common phase: `E(c z) = |c|^2 E(z)`. -/
theorem phaseEnergy_smul (c : ℂ) (z : Fin 10 → ℂ) :
    phaseEnergy (c • z) = normSq c * phaseEnergy z := by
  simp only [phaseEnergy, Matrix.mulVec_smul, star_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  rw [← mul_assoc, mul_comm c (star c),
    show star c * c = (normSq c : ℂ) from Complex.normSq_eq_conj_mul_self.symm,
    Complex.re_ofReal_mul]
  ring

/-- Open arc `(a, b, ε)` of the circle through `s_a` and `s_b`: for `ε ∈ {0, 1}`
    and `t ∈ (0, π/2)`, the point `s_a cos τ + i s_b sin τ` with
    `τ = t + ε π/2`. Modulo phase, arc `0` runs from `s_a` to `s_b` and arc `1`
    from `s_b` back to `s_a` (`arcPoint_endpoints`). -/
noncomputable def arcPoint (a b : Fin 6) (ε : Fin 2) (t : ℝ) : Fin 10 → ℂ :=
  quadratureCircle a b (t + ε.val * (Real.pi / 2))

/-- Each arc is a continuous path in `ℂ^10`. -/
theorem arcPoint_continuous (a b : Fin 6) (ε : Fin 2) : Continuous (arcPoint a b ε) := by
  apply continuous_pi
  intro k
  unfold arcPoint quadratureCircle
  fun_prop

/-- Endpoints of the arcs: at `t = 0` and `t = π/2`, arc `0` is at `s_a` and `i s_b`,
    and arc `1` is at `i s_b` and `-s_a`; so modulo phase every arc of the circle
    for `a, b` joins `s_a` and `s_b`. -/
theorem arcPoint_endpoints (a b : Fin 6) :
    arcPoint a b 0 0 = (fun k => (binaryEigenstate a k : ℂ)) ∧
    arcPoint a b 0 (Real.pi / 2) = (fun k => I * (binaryEigenstate b k : ℂ)) ∧
    arcPoint a b 1 0 = (fun k => I * (binaryEigenstate b k : ℂ)) ∧
    arcPoint a b 1 (Real.pi / 2) = (fun k => -(binaryEigenstate a k : ℂ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext k <;>
    simp [arcPoint, quadratureCircle, Real.cos_pi_div_two, Real.sin_pi_div_two,
      show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] <;> ring

/- On an open arc, `sin 2τ ≠ 0`. -/
private theorem sin_two_mul_arc (ε : Fin 2) {t : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.sin (2 * (t + ε.val * (Real.pi / 2))) ≠ 0 := by
  obtain ⟨h0, h1⟩ := ht
  have hpos : 0 < Real.sin (2 * t) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rcases (by decide : ∀ e : Fin 2, e = 0 ∨ e = 1) ε with rfl | rfl
  · simpa using hpos.ne'
  · have : 2 * (t + ((1 : Fin 2).val : ℝ) * (Real.pi / 2)) = 2 * t + Real.pi := by
      simp; ring
    rw [this, Real.sin_add_pi]
    exact neg_ne_zero.2 hpos.ne'

/-- Arc points are not binary states: `c · arcPoint a b ε t ≠ d s_x` for `a ≠ b`,
    nonzero `c, d`, and `t ∈ (0, π/2)`. -/
theorem arcPoint_ne_binary {a b x : Fin 6} (hab : a ≠ b) (ε : Fin 2) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (Real.pi / 2)) {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) :
    c • arcPoint a b ε t ≠ fun k => d * (binaryEigenstate x k : ℂ) :=
  fun h => sin_two_mul_arc ε ht (quadratureCircle_binary_sin_two_mul hab hc hd h)

/-- Arcs are disjoint and injectively parametrized modulo phase. If
    `c · arcPoint a b ε t = c' · arcPoint a' b' ε' t'` with `a < b`, `a' < b'`,
    `|c| = 1`, and `t, t' ∈ (0, π/2)`, then `(a, b, ε, t) = (a', b', ε', t')`. -/
theorem arcPoint_unique {a b a' b' : Fin 6} (hab : a < b) (hab' : a' < b') {ε ε' : Fin 2}
    {t t' : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / 2)) (ht' : t' ∈ Set.Ioo 0 (Real.pi / 2))
    {c c' : ℂ} (hc : normSq c = 1)
    (heq : c • arcPoint a b ε t = c' • arcPoint a' b' ε' t') :
    a = a' ∧ b = b' ∧ ε = ε' ∧ t = t' := by
  have hc0 : c ≠ 0 := by intro h; rw [h, Complex.normSq_zero] at hc; exact zero_ne_one hc
  by_cases hp : a = a' ∧ b = b'
  · obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨n, hn⟩ := quadratureCircle_modPhase hab.ne hc0 heq
    obtain ⟨h0, h1⟩ := ht
    obtain ⟨h0', h1'⟩ := ht'
    have he : ∀ e : Fin 2, (0 : ℝ) ≤ (e.val : ℝ) ∧ (e.val : ℝ) ≤ 1 := by
      intro e; have := e.isLt; constructor <;> norm_cast <;> omega
    obtain ⟨e0, e1⟩ := he ε
    obtain ⟨e0', e1'⟩ := he ε'
    have hpi := Real.pi_pos
    have hn0 : n = 0 := by
      have hlt : (n : ℝ) * Real.pi < Real.pi := by nlinarith
      have hgt : -Real.pi < (n : ℝ) * Real.pi := by nlinarith
      have hlt' : (n : ℝ) < 1 := by nlinarith
      have hgt' : (-1 : ℝ) < n := by nlinarith
      have : n < 1 := by exact_mod_cast hlt'
      have : -1 < n := by exact_mod_cast hgt'
      omega
    subst hn0
    simp only [Int.cast_zero, zero_mul, add_zero] at hn
    rcases (by decide : ∀ e : Fin 2, e = 0 ∨ e = 1) ε with rfl | rfl <;>
      rcases (by decide : ∀ e : Fin 2, e = 0 ∨ e = 1) ε' with rfl | rfl <;>
      simp at hn
    · exact ⟨rfl, rfl, rfl, hn.symm⟩
    · exfalso; linarith
    · exfalso; linarith
    · exact ⟨rfl, rfl, rfl, by linarith⟩
  · exfalso
    have hpairs : ¬ ((a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) := by
      rintro (h | ⟨h1, h2⟩)
      · exact hp h
      · rw [h1, h2] at hab; exact absurd (lt_trans hab hab') (lt_irrefl _)
    obtain ⟨x, -, -, d, hd, hx⟩ := quadratureCircles_meet hab.ne hab'.ne hpairs hc heq
    have hd0 : d ≠ 0 := by intro h; rw [h, Complex.normSq_zero] at hd; exact zero_ne_one hd
    exact arcPoint_ne_binary hab.ne ε ht hc0 hd0 hx

/-- The arc index set: the triples `(a, b, ε)` with `a < b` in `Fin 6` and
    `ε ∈ Fin 2` number thirty, two for each of the fifteen pairs: the edges of
    the doubled complete graph `K_6`. -/
theorem arcIndex_card :
    ((Finset.univ : Finset (Fin 6 × Fin 6 × Fin 2)).filter (fun p => p.1 < p.2.1)).card = 30 := by
  decide

/-- Decomposition of the ground-state locus. A vector `z : Fin 10 → ℂ` with
    unit-modulus coordinates has energy `E(z) = -15` if and only if it is a
    common phase times a binary state `s_x` or a common phase times a point of an
    open arc `arcPoint a b ε t` with `a < b`, `ε ∈ {0, 1}` and `t ∈ (0, π/2)`.
    With `binaryEigenstate_modPhase_injective`, `arcPoint_ne_binary` and
    `arcPoint_unique`, modulo common phase the locus is the disjoint union of six
    binary points and thirty open arcs, each arc joining `s_a` and `s_b`
    (`arcPoint_endpoints`). -/
theorem groundStateLocus_decomposition (z : Fin 10 → ℂ) (hz : ∀ k, normSq (z k) = 1) :
    phaseEnergy z = -15 ↔
      (∃ x : Fin 6, ∃ d : ℂ, normSq d = 1 ∧ z = fun k => d * (binaryEigenstate x k : ℂ)) ∨
      (∃ a b : Fin 6, a < b ∧ ∃ ε : Fin 2, ∃ t ∈ Set.Ioo 0 (Real.pi / 2), ∃ c : ℂ,
        normSq c = 1 ∧ z = c • arcPoint a b ε t) := by
  constructor
  · intro hE
    obtain ⟨a, b, hab, c, hc, τ, hzc⟩ := groundState_onCircle z hz hE
    -- order the labels
    obtain ⟨a, b, hlt, c, hc, τ, hzc⟩ : ∃ a b : Fin 6, a < b ∧ ∃ c : ℂ, normSq c = 1 ∧
        ∃ τ : ℝ, z = c • quadratureCircle a b τ := by
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨a, b, h, c, hc, τ, hzc⟩
      · refine ⟨b, a, h, c * (-I), ?_, Real.pi / 2 + τ, ?_⟩
        · rw [Complex.normSq_mul, hc, Complex.normSq_neg, Complex.normSq_I, one_mul]
        · rw [hzc, quadratureCircle_swap, smul_smul]
    -- reduce the parameter to `[0, π)`
    set n : ℤ := ⌊τ / Real.pi⌋ with hn
    set τ0 : ℝ := τ - n * Real.pi with hτ0
    have hpi := Real.pi_pos
    have hlo : 0 ≤ τ0 := by
      have := Int.floor_le (τ / Real.pi)
      have : (n : ℝ) * Real.pi ≤ τ / Real.pi * Real.pi := mul_le_mul_of_nonneg_right this hpi.le
      rw [div_mul_cancel₀ _ hpi.ne'] at this; linarith
    have hhi : τ0 < Real.pi := by
      have := Int.lt_floor_add_one (τ / Real.pi)
      have : τ / Real.pi * Real.pi < ((n : ℝ) + 1) * Real.pi := mul_lt_mul_of_pos_right this hpi
      rw [div_mul_cancel₀ _ hpi.ne'] at this; linarith
    have hshift : quadratureCircle a b τ = ((-1 : ℂ) ^ n) • quadratureCircle a b τ0 := by
      rw [← quadratureCircle_add_int_mul_pi]; congr 1; rw [hτ0]; ring
    have hsign : normSq ((-1 : ℂ) ^ n) = 1 := by
      rw [map_zpow₀, Complex.normSq_neg, Complex.normSq_one, one_zpow]
    set c0 := c * (-1 : ℂ) ^ n with hc0
    have hc0n : normSq c0 = 1 := by rw [hc0, Complex.normSq_mul, hc, hsign, one_mul]
    have hz0 : z = c0 • quadratureCircle a b τ0 := by rw [hzc, hshift, smul_smul]
    rcases lt_trichotomy τ0 (Real.pi / 2) with hlt2 | heq2 | hgt2
    · rcases eq_or_lt_of_le hlo with h0 | h0
      · left
        refine ⟨a, c0, hc0n, ?_⟩
        rw [hz0, ← h0]; funext k; simp [quadratureCircle]
      · right
        refine ⟨a, b, hlt, 0, τ0, ⟨h0, hlt2⟩, c0, hc0n, ?_⟩
        rw [hz0]; simp [arcPoint]
    · left
      refine ⟨b, c0 * I, ?_, ?_⟩
      · rw [Complex.normSq_mul, hc0n, Complex.normSq_I, one_mul]
      · rw [hz0, heq2]; funext k
        simp [quadratureCircle, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    · right
      refine ⟨a, b, hlt, 1, τ0 - Real.pi / 2, ⟨by linarith, by linarith⟩, c0, hc0n, ?_⟩
      rw [hz0]; simp [arcPoint]
  · rintro (⟨x, d, hd, rfl⟩ | ⟨a, b, -, ε, t, -, c, hc, rfl⟩)
    · have hx : (fun k => d * (binaryEigenstate x k : ℂ)) = d • quadratureCircle x x 0 := by
        funext k; simp [quadratureCircle]
      rw [hx, phaseEnergy_smul, hd, one_mul, phaseEnergy_quadratureCircle]
    · rw [phaseEnergy_smul, hc, one_mul, arcPoint, phaseEnergy_quadratureCircle]

end TavisRudd.Papers.ConferenceNoiseMetastability
