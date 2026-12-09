import TavisRudd.Papers.ConferenceNoiseMetastability.GroundStateRectangle

/-!
# Intersections of the fifteen ground-state circles

For distinct labels `a ≠ b` in `Fin 6`, the circle through the binary
eigenvectors `s_a, s_b`, taken modulo common phase, is the set of vectors
`c (s_a cos τ + i s_b sin τ)` with `|c| = 1` and `τ` real (`quadratureCircle`).

- `binaryEigenstate_relation_const`: the only linear relations among
  `s_0, ..., s_5` over `ℂ` have all coefficients equal (the relation
  `∑_a s_a = 0`); this follows from the Gram identity `V^T V = 12 I - 2 J`, and
  any five of the six vectors are linearly independent;
- `quadratureCircles_meet`: if circles for two different unordered pairs
  `{a, b} ≠ {a', b'}` share a point, then the pairs share a label `x` and the
  point is a common phase times the binary state `s_x`. In particular circles
  for disjoint pairs do not meet, and the circles meet only at the six binary
  states.

Scope and trust boundary: the Gram identity is checked by kernel reduction in
`OrderTenMatrix`; everything else is Mathlib algebra over `ℂ` and `ℝ`. No
native evaluation, external certificate, or project axiom.
-/

namespace TavisRudd.Papers.ConferenceNoiseMetastability

open Complex

/-- Linear relations among the binary eigenvectors. If
    `∑_a λ_a s_a = 0` for `λ : Fin 6 → ℂ`, then all `λ_a` are equal. Pairing
    with `s_b` and using `s_a · s_b = 10` for `a = b` and `-2` otherwise gives
    `12 λ_b = 2 ∑_a λ_a` for every `b`. -/
theorem binaryEigenstate_relation_const (lam : Fin 6 → ℂ)
    (h : ∀ k : Fin 10, ∑ a, lam a * (binaryEigenstate a k : ℂ) = 0) :
    ∀ a b, lam a = lam b := by
  have hg : ∀ a b : Fin 6, ∑ k : Fin 10, (binaryEigenstate a k : ℂ) * (binaryEigenstate b k : ℂ) =
      if a = b then 10 else -2 := by
    intro a b
    have h1 := binaryEigenstate_gram a b
    rw [sumFin10_eq_sum] at h1
    have hc := congrArg (Int.cast : ℤ → ℂ) h1
    push_cast at hc
    rw [hc]
  have hb : ∀ b, 12 * lam b = 2 * ∑ a, lam a := by
    intro b
    have h0 : ∑ k : Fin 10, (binaryEigenstate b k : ℂ) *
        ∑ a, lam a * (binaryEigenstate a k : ℂ) = 0 := by
      simp [h]
    rw [show ∑ k : Fin 10, (binaryEigenstate b k : ℂ) * ∑ a, lam a * (binaryEigenstate a k : ℂ) =
        ∑ a, lam a * ∑ k : Fin 10, (binaryEigenstate a k : ℂ) * (binaryEigenstate b k : ℂ) by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring] at h0
    simp only [hg, mul_ite] at h0
    have hterm : ∀ a, (if a = b then lam a * 10 else lam a * -2) =
        lam a * -2 + (if a = b then lam a * 12 else 0) := fun a => by split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_add_distrib] at h0
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul] at h0
    linear_combination h0
  intro a b
  have ha := hb a
  have hb' := hb b
  linear_combination (ha - hb') / 12

/-- Circles meet only at binary states. Let `a ≠ b` and `a' ≠ b'` be labels in
    `Fin 6` with `{a, b} ≠ {a', b'}`, let `c` be a unit complex number and `c'`
    any complex number. If
    `c (s_a cos τ + i s_b sin τ) = c' (s_{a'} cos τ' + i s_{b'} sin τ')`, then
    some label `x` lies in both pairs and this common point equals `d s_x` for a
    unit complex `d`. -/
theorem quadratureCircles_meet {a b a' b' : Fin 6} (hab : a ≠ b) (hab' : a' ≠ b')
    (hpairs : ¬ ((a = a' ∧ b = b') ∨ (a = b' ∧ b = a'))) {c c' : ℂ} {τ τ' : ℝ}
    (hc : normSq c = 1)
    (heq : c • quadratureCircle a b τ = c' • quadratureCircle a' b' τ') :
    ∃ x : Fin 6, (x = a ∨ x = b) ∧ (x = a' ∨ x = b') ∧ ∃ d : ℂ, normSq d = 1 ∧
      c • quadratureCircle a b τ = fun k => d * (binaryEigenstate x k : ℂ) := by
  set lam : Fin 6 → ℂ := fun x =>
    (if x = a then c * Real.cos τ else 0) + (if x = b then c * (Real.sin τ * I) else 0) -
      (if x = a' then c' * Real.cos τ' else 0) - (if x = b' then c' * (Real.sin τ' * I) else 0)
    with hlam
  have hrel : ∀ k : Fin 10, ∑ x, lam x * (binaryEigenstate x k : ℂ) = 0 := by
    intro k
    have hk := congrFun heq k
    simp only [Pi.smul_apply, smul_eq_mul, quadratureCircle, Complex.ofReal_mul,
      Complex.ofReal_intCast] at hk
    simp only [hlam, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    linear_combination hk
  have hconst := binaryEigenstate_relation_const lam hrel
  -- some label lies outside both pairs, so every coefficient vanishes
  have hfour : ∀ a b a' b' : Fin 6, ∃ y : Fin 6, y ≠ a ∧ y ≠ b ∧ y ≠ a' ∧ y ≠ b' := by
    decide
  obtain ⟨y, hya, hyb, hya', hyb'⟩ := hfour a b a' b'
  have hy : lam y = 0 := by simp [hlam, hya, hyb, hya', hyb']
  have hzero : ∀ x, lam x = 0 := fun x => (hconst x y).trans hy
  have hcs := Real.cos_sq_add_sin_sq τ
  have hc0 : c ≠ 0 := by intro h; rw [h, Complex.normSq_zero] at hc; exact zero_ne_one hc
  by_cases ha : a = a' ∨ a = b'
  · by_cases hb : b = a' ∨ b = b'
    · exfalso; apply hpairs
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact absurd (ha.trans hb.symm) hab
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hb⟩
      · exact absurd (ha.trans hb.symm) hab
    · -- the coefficient at `b` vanishes, so `sin τ = 0`
      push_neg at hb
      have hlb := hzero b
      simp only [hlam, if_neg (Ne.symm hab), if_pos rfl, if_neg hb.1, if_neg hb.2, zero_add,
        sub_zero] at hlb
      have hsin : Real.sin τ = 0 := by
        have : (Real.sin τ : ℂ) = 0 := by
          have := mul_eq_zero.1 hlb
          rcases this with h | h
          · exact absurd h hc0
          · exact (mul_eq_zero.1 h).resolve_right Complex.I_ne_zero
        exact_mod_cast this
      refine ⟨a, Or.inl rfl, ha, c * Real.cos τ, ?_, ?_⟩
      · rw [Complex.normSq_mul, hc, Complex.normSq_ofReal, one_mul]
        nlinarith [hcs, hsin]
      · funext k
        simp [quadratureCircle, hsin]
        ring
  · by_cases hb : b = a' ∨ b = b'
    · push_neg at ha
      have hla := hzero a
      simp only [hlam, if_pos rfl, if_neg hab, if_neg ha.1, if_neg ha.2, add_zero,
        sub_zero] at hla
      have hcos : Real.cos τ = 0 := by
        have : (Real.cos τ : ℂ) = 0 := (mul_eq_zero.1 hla).resolve_left hc0
        exact_mod_cast this
      refine ⟨b, Or.inr rfl, hb, c * (Real.sin τ * I), ?_, ?_⟩
      · rw [Complex.normSq_mul, hc, Complex.normSq_mul, Complex.normSq_ofReal,
          Complex.normSq_I]
        nlinarith [hcs, hcos]
      · funext k
        simp [quadratureCircle, hcos]
        ring
    · -- disjoint pairs: both coefficients of the first circle vanish
      exfalso
      push_neg at ha hb
      have hla := hzero a
      have hlb := hzero b
      simp only [hlam, if_pos rfl, if_neg hab, if_neg ha.1, if_neg ha.2, add_zero,
        sub_zero] at hla
      simp only [hlam, if_neg (Ne.symm hab), if_pos rfl, if_neg hb.1, if_neg hb.2, zero_add,
        sub_zero] at hlb
      have hcos : Real.cos τ = 0 := by
        have : (Real.cos τ : ℂ) = 0 := (mul_eq_zero.1 hla).resolve_left hc0
        exact_mod_cast this
      have hsin : Real.sin τ = 0 := by
        have : (Real.sin τ : ℂ) = 0 := by
          rcases mul_eq_zero.1 hlb with h | h
          · exact absurd h hc0
          · exact (mul_eq_zero.1 h).resolve_right Complex.I_ne_zero
        exact_mod_cast this
      rw [hcos, hsin] at hcs
      norm_num at hcs

end TavisRudd.Papers.ConferenceNoiseMetastability
