import TavisRudd.Papers.ConferenceNoiseMetastability.GroundStateEnergy

/-!
# The `K_5` junction quartic

Let `C` be the order-ten conference matrix and `s_0, ..., s_5` its binary `+3`
eigenvectors. Fix a vertex `s_i` and switch by it. The integer part of this
module identifies the resulting coordinates with the edges of `K_5`
on the five labels other than `i`, all checked by kernel reduction (`decide`)
for every `i : Fin 6`:

- `switched_binaryEigenstate_eq`: `s_i(k) s_j(k) = 2 M_{k j} - 1`, where
  `M_{k j}` is `junctionIncidence i j k`; so after switching, the other five
  binary vectors are `2 M_{·, j} - 1`;
- `junctionIncidence_row`, `junctionIncidence_rows_distinct`: every coordinate
  is incident to `i` and to exactly two other labels, and distinct coordinates
  have distinct label pairs, so the ten coordinates are the ten edges of `K_5`
  and `M` restricted to the labels `j ≠ i` is its unsigned incidence matrix;
- `junctionIncidence_gram`: `M^T M = 3 I_5 + J_5`.

The real part concerns the junction quartic
`Q(u) = (13 p_2(u)^2 - 20 p_4(u)) / 8` on `u : Fin 5 → ℝ`, with power sums
`p_m(u) = ∑_a u_a^m` and the coordinates indexed by the five labels other than
`i`. For `u` with `∑_a u_a = 0` it proves:

- `junctionQuartic_eq_sum_sq`: `Q(u)` is `3/2` times the sum over ordered
  pairs `a ≠ b` of `(u_a u_b + (u_a^2 + u_b^2)/3 - p_2(u)/12)^2`; these ten
  values are the coordinates of the manuscript's `P_- b` with `b_{ab} = u_a u_b`,
  an identification that is not formalized, so this is the manuscript's
  identity `Q(u) = 3 ‖P_- b‖^2` written as an explicit sum of squares;
- `junctionQuartic_nonneg`: `Q(u) ≥ 0`;
- `junctionQuartic_eq_zero_iff`: `Q(u) = 0` exactly on the five lines spanned
  by the permutations of `(4, -1, -1, -1, -1)` (`zeroRay`);
- `junctionQuartic_zeroRay_add`: for `v` with `v_a = 0` and `∑_k v_k = 0`,
  `Q(zeroRay a + s v) = 50 s^2 p_2(v) + 10 s^3 p_3(v) + s^4 Q(v)`, so the
  Hessian of `Q` at a zero ray, restricted to its normal space, is `100 I`.

Scope and trust boundary: these are the algebraic properties of `Q` used in
the manuscript's uniform quartic comparison lemma: nonnegativity, the exact
zero set, and the nondegenerate normal Hessian. Not formalized: the
identification of `Q` with the degree-four part of the locally minimized
energy (`U_eff(Mu) = Q(u) + O(‖u‖^6)`), which is analytic; the two-sided bound
`c ‖x‖^2 dist(x, L)^2 ≤ q(x) ≤ C ‖x‖^2 dist(x, L)^2`, which the manuscript
derives from these properties by homogeneity, symmetry and compactness; and
the comparison inequalities for `U_eff` and `U`. The incidence identities are
kernel reductions over `Fin 6 × Fin 10`; the quartic identities are Mathlib
polynomial algebra over `ℝ` after eliminating one coordinate with the linear
constraint. No native evaluation, external certificate, or project axiom is
used.
-/

namespace TavisRudd.Papers.ConferenceNoiseMetastability

/-- Junction incidence at the binary vertex `s_i`: for labels `i, j : Fin 6` and
    a coordinate `k : Fin 10`, the value is `1` when `s_i(k) s_j(k) = 1` and `0`
    otherwise. After switching by `s_i`, coordinate `k` corresponds to the
    three-element label set `{j : junctionIncidence i j k = 1}`, which contains
    `i`; for `j ≠ i` the column `j` is the incidence vector of the pairs
    containing `j`. -/
def junctionIncidence (i j : Fin 6) (k : Fin 10) : Int :=
  if binaryEigenstate i k * binaryEigenstate j k = 1 then 1 else 0

/-- After switching by `s_i`, every binary eigenvector `s_j` becomes
    `2 M_{·, j} - 1`: `s_i(k) s_j(k) = 2 junctionIncidence i j k - 1` for all
    `i, j : Fin 6` and `k : Fin 10`. -/
theorem switched_binaryEigenstate_eq :
    ∀ (i j : Fin 6) (k : Fin 10),
      binaryEigenstate i k * binaryEigenstate j k = 2 * junctionIncidence i j k - 1 := by
  decide

/-- Every coordinate is incident to the distinguished label `i` and to exactly
    two other labels: `∑_j junctionIncidence i j k = 3` and
    `junctionIncidence i i k = 1` for all `i : Fin 6` and `k : Fin 10`. -/
theorem junctionIncidence_row :
    ∀ (i : Fin 6) (k : Fin 10),
      junctionIncidence i i k = 1 ∧ sumFin6 (fun j => junctionIncidence i j k) = 3 := by
  decide

/-- Distinct coordinates carry distinct label sets: for every `i : Fin 6` and
    all `k ≠ k'` in `Fin 10` some label `j` has
    `junctionIncidence i j k ≠ junctionIncidence i j k'`. With
    `junctionIncidence_row`, the ten coordinates correspond bijectively to the
    ten two-element subsets of the five labels other than `i`. -/
theorem junctionIncidence_rows_distinct :
    ∀ (i : Fin 6) (k k' : Fin 10), k ≠ k' →
      ∃ j : Fin 6, junctionIncidence i j k ≠ junctionIncidence i j k' := by
  decide

/-- Gram identity of the `K_5` incidence matrix `M` at the vertex `s_i`: for
    all labels `j, j'` different from `i`,
    `∑_k M_{k j} M_{k j'} = 4` if `j = j'` and `1` otherwise, that is,
    `M^T M = 3 I_5 + J_5`. -/
theorem junctionIncidence_gram :
    ∀ i j j' : Fin 6, j ≠ i → j' ≠ i →
      sumFin10 (fun k => junctionIncidence i j k * junctionIncidence i j' k) =
        if j = j' then 4 else 1 := by
  decide

/-- Power sum `p_m(u) = ∑_a u_a^m` of `u : Fin 5 → ℝ`, the five coordinates
    being indexed by the labels other than the distinguished one. -/
noncomputable def powerSum (m : ℕ) (u : Fin 5 → ℝ) : ℝ :=
  ∑ a, u a ^ m

/-- The junction quartic `Q(u) = (13 p_2(u)^2 - 20 p_4(u)) / 8` on
    `u : Fin 5 → ℝ`. -/
noncomputable def junctionQuartic (u : Fin 5 → ℝ) : ℝ :=
  (13 * powerSum 2 u ^ 2 - 20 * powerSum 4 u) / 8

/-- The value `u_a u_b + (u_a^2 + u_b^2)/3 - p_2(u)/12` attached to a pair of
    labels `a ≠ b`. For `∑_a u_a = 0` these ten values are the coordinates of
    `P_- b` in the manuscript's notation, where `b_{ab} = u_a u_b`; Lean uses
    only the formula. -/
noncomputable def pairDefect (u : Fin 5 → ℝ) (a b : Fin 5) : ℝ :=
  u a * u b + (u a ^ 2 + u b ^ 2) / 3 - powerSum 2 u / 12

/-- The zero ray through label `a`: the vector equal to `4` at `a` and `-1`
    elsewhere, a permutation of `(4, -1, -1, -1, -1)`. -/
def zeroRay (a : Fin 5) (k : Fin 5) : ℝ :=
  if k = a then 4 else -1

/-- Sum-of-squares identity for the junction quartic. For every `u : Fin 5 → ℝ`
    with `∑_a u_a = 0`,
    `Q(u) = (3/2) ∑_{a ≠ b} (u_a u_b + (u_a^2 + u_b^2)/3 - p_2(u)/12)^2`, the
    sum running over ordered pairs; equivalently `Q(u) = 3 ‖P_- b‖^2`. -/
theorem junctionQuartic_eq_sum_sq (u : Fin 5 → ℝ) (hu : ∑ a, u a = 0) :
    junctionQuartic u =
      3 / 2 * ∑ a, ∑ b, if a = b then 0 else pairDefect u a b ^ 2 := by
  have h4 : u 4 = -(u 0 + u 1 + u 2 + u 3) := by
    rw [Fin.sum_univ_five] at hu; linarith
  simp only [junctionQuartic, pairDefect, powerSum, Fin.sum_univ_five, Fin.isValue]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
  rw [h4]
  ring

/-- The junction quartic is nonnegative on the hyperplane `∑_a u_a = 0`. -/
theorem junctionQuartic_nonneg (u : Fin 5 → ℝ) (hu : ∑ a, u a = 0) :
    0 ≤ junctionQuartic u := by
  rw [junctionQuartic_eq_sum_sq u hu]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_)
  split_ifs
  · exact le_refl 0
  · exact sq_nonneg _

/- If four coordinates equal `m`, the sum is the fifth plus `4 m`. -/
private theorem sum_eq_of_eq_off (u : Fin 5 → ℝ) (b : Fin 5) (m : ℝ)
    (h : ∀ k, k ≠ b → u k = m) : ∑ k, u k = u b + 4 * m := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
  rw [Finset.sum_congr rfl (fun k hk => h k (Finset.ne_of_mem_erase hk))]
  simp [Finset.card_erase_of_mem]

/-- Zero set of the junction quartic. For `u : Fin 5 → ℝ` with
    `∑_a u_a = 0`, `Q(u) = 0` if and only if `u` lies on one of the five lines
    spanned by the permutations of `(4, -1, -1, -1, -1)`: `u = t · zeroRay a`
    for some label `a` and real `t`. -/
theorem junctionQuartic_eq_zero_iff (u : Fin 5 → ℝ) (hu : ∑ a, u a = 0) :
    junctionQuartic u = 0 ↔ ∃ (a : Fin 5) (t : ℝ), u = fun k => t * zeroRay a k := by
  constructor
  · intro hQ
    -- every pair defect vanishes
    have hpair : ∀ a b, a ≠ b → pairDefect u a b = 0 := by
      intro a b hab
      rw [junctionQuartic_eq_sum_sq u hu] at hQ
      have hsum : ∑ a, ∑ b, (if a = b then 0 else pairDefect u a b ^ 2) = 0 := by linarith
      have hnn : ∀ a ∈ Finset.univ, 0 ≤ ∑ b, (if a = b then 0 else pairDefect u a b ^ 2) :=
        fun a _ => Finset.sum_nonneg fun b _ => by split_ifs <;> positivity
      have ha := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum a (Finset.mem_univ a)
      have hnn' : ∀ b ∈ Finset.univ, 0 ≤ (if a = b then 0 else pairDefect u a b ^ 2) :=
        fun b _ => by split_ifs <;> positivity
      have hb := (Finset.sum_eq_zero_iff_of_nonneg hnn').1 ha b (Finset.mem_univ b)
      simp only [hab, ↓reduceIte] at hb
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hb
    -- for distinct a, b, c: u_b = u_c or 3 u_a + u_b + u_c = 0
    have hrel : ∀ a b c, a ≠ b → a ≠ c → u b = u c ∨ 3 * u a + u b + u c = 0 := by
      intro a b c hab hac
      have h1 := hpair a b hab
      have h2 := hpair a c hac
      simp only [pairDefect] at h1 h2
      have : (u b - u c) * (3 * u a + u b + u c) = 0 := by linear_combination 3 * h1 - 3 * h2
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr h
    have hthird : ∀ b c : Fin 5, ∃ a, a ≠ b ∧ a ≠ c := by decide
    by_cases hall : ∀ b c, u b = u c
    · refine ⟨0, 0, ?_⟩
      have h0 : u 0 = 0 := by
        have := sum_eq_of_eq_off u 0 (u 0) (fun k _ => hall k 0)
        linarith
      funext k
      simp [hall k 0, h0]
    · simp only [not_forall] at hall
      obtain ⟨b, c, hbc⟩ := hall
      have hbc' : b ≠ c := fun h => hbc (h ▸ rfl)
      -- every third label carries -(u_b + u_c)/3
      have hmid : ∀ a, a ≠ b → a ≠ c → 3 * u a + u b + u c = 0 := fun a hab hac =>
        (hrel a b c hab hac).resolve_left hbc
      obtain ⟨d, hdb, hdc⟩ := hthird b c
      rcases hrel b d c (Ne.symm hdb) hbc' with hdc' | hb3
      · -- `b` is the odd label; all others equal `u c`
        have hoff : ∀ k, k ≠ b → u k = u c := by
          intro k hkb
          by_cases hkc : k = c
          · rw [hkc]
          · have := hmid k hkb hkc
            have := hmid d hdb hdc
            linarith
        have hs := sum_eq_of_eq_off u b (u c) hoff
        refine ⟨b, -u c, ?_⟩
        funext k
        by_cases hk : k = b
        · subst hk; simp [zeroRay]; linarith
        · simp [zeroRay, hk, hoff k hk]
      · rcases hrel c d b (Ne.symm hdc) (Ne.symm hbc') with hdb' | hc3
        · -- `c` is the odd label; all others equal `u b`
          have hoff : ∀ k, k ≠ c → u k = u b := by
            intro k hkc
            by_cases hkb : k = b
            · rw [hkb]
            · have := hmid k hkb hkc
              have := hmid d hdb hdc
              linarith
          have hs := sum_eq_of_eq_off u c (u b) hoff
          refine ⟨c, -u b, ?_⟩
          funext k
          by_cases hk : k = c
          · subst hk; simp [zeroRay]; linarith
          · simp [zeroRay, hk, hoff k hk]
        · exact absurd (by linarith : u b = u c) hbc
  · rintro ⟨a, t, rfl⟩
    fin_cases a <;>
      simp [junctionQuartic, powerSum, zeroRay, Fin.sum_univ_five] <;> ring

/-- Expansion of the junction quartic along a zero ray. For every label `a`,
    every `v : Fin 5 → ℝ` with `v_a = 0` and `∑_k v_k = 0`, and every real `s`,
    `Q(zeroRay a + s v) = 50 s^2 ∑_k v_k^2 + 10 s^3 ∑_k v_k^3 + s^4 Q(v)`.
    Since `Q` vanishes to first order at `zeroRay a`, its Hessian there,
    restricted to the three-dimensional normal space
    `{v : v_a = 0, ∑_k v_k = 0}`, is `100 I`. -/
theorem junctionQuartic_zeroRay_add (a : Fin 5) (v : Fin 5 → ℝ) (hva : v a = 0)
    (hv : ∑ k, v k = 0) (s : ℝ) :
    junctionQuartic (fun k => zeroRay a k + s * v k) =
      50 * s ^ 2 * powerSum 2 v + 10 * s ^ 3 * powerSum 3 v + s ^ 4 * junctionQuartic v := by
  rw [Fin.sum_univ_five] at hv
  fin_cases a <;>
    simp only [junctionQuartic, powerSum, zeroRay, Fin.sum_univ_five, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hva ⊢
  · have h4 : v 4 = -(v 1 + v 2 + v 3) := by linarith
    rw [hva, h4]; ring
  · have h4 : v 4 = -(v 0 + v 2 + v 3) := by linarith
    rw [hva, h4]; ring
  · have h4 : v 4 = -(v 0 + v 1 + v 3) := by linarith
    rw [hva, h4]; ring
  · have h4 : v 4 = -(v 0 + v 1 + v 2) := by linarith
    rw [hva, h4]; ring
  · have h3 : v 3 = -(v 0 + v 1 + v 2) := by linarith
    rw [hva, h3]; ring

end TavisRudd.Papers.ConferenceNoiseMetastability
