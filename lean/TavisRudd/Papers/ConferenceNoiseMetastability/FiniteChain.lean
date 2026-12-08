import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The six-state limit chain and the first-passage deduction

This module formalizes the finite-dimensional and limit-arithmetic parts of the
manuscript's first-passage law and Markov-chain limit. No diffusion, measure,
capacity, or hitting time is defined here; where those objects enter, they are
arbitrary real functions of the noise strength `ε`, constrained only by the
premises stated in each theorem.

- `firstPassage_limit`: if `T(ε) Cap(ε) = N(ε)`, `massA ≤ N ≤ massA + rest`,
  `massA / ε^{7/2} → K w`, `rest / ε^{7/2} → 0` and `Cap / ε^5 → G > 0` as
  `ε ↓ 0`, then `ε^{3/2} T(ε) → K w / G`. This is the arithmetic of the proof of
  the first-passage law: the premises are the capacitary (Green) identity, the
  bounds `0 ≤ h ≤ 1` on the equilibrium potential, the vertex-mass asymptotic,
  and the capacity asymptotic. `firstPassage_limit_symmetric` gives `K/(10 g)`
  when ten arcs of conductance `g` meet at the vertex.
- `chainGenerator`: the reversible generator
  `(Q a)_i = (1/m_i) ∑_j c_{ij} (a_j - a_i)` on `ℝ^6`; `chainGenerator_dirichlet`,
  `chainGenerator_selfAdjoint` and `chainGenerator_stationary` give its Dirichlet
  form, its self-adjointness in `L^2(m)`, and the invariance of `π ∝ m`;
  `chainResolvent_bijective` shows that `λ - Q` is invertible on `ℝ^6` for
  `λ > 0`, positive weights and nonnegative symmetric conductances.
- At `V = 0` (weights `K`, two arcs of conductance `g` between each pair):
  `symmetricSemigroup_kolmogorov` shows that
  `(P_t a)_i = mean(a) + e^{-12 g t / K}(a_i - mean(a))` solves the Kolmogorov
  equation `P_0 = I`, `d/dt P_t = Q P_t`, and
  `symmetricSemigroup_autocorrelation` gives the stationary autocorrelation
  `1/6 + (5/6) e^{-12 g t / K}`.

Not formalized: the diffusion and every analytic premise (the capacitary
identity, the mass and capacity asymptotics, the identification of the abstract
functions with the manuscript's objects), the resolvent convergence in
`L^2(μ_{ε,V})`, the passage from resolvents to semigroups, and the
finite-dimensional distribution limit. Uniqueness of solutions of the linear
Kolmogorov equation, which identifies `P_t` with `e^{t Q}`, is standard and not
formalized.

Scope and trust boundary: Mathlib real analysis and linear algebra; no native
evaluation, external certificate, or project axiom.
-/

namespace TavisRudd.Papers.ConferenceNoiseMetastability

open Filter Topology

/-! ## The first-passage limit as a deduction -/

/-- Limit arithmetic of the barrierless first-passage law. Let `T`, `N`, `Cap`,
    `massA`, `rest` be real functions of the noise strength `ε`. Assume, for
    every `ε > 0`, the capacitary identity `T(ε) Cap(ε) = N(ε)` and the sandwich
    `massA(ε) ≤ N(ε) ≤ massA(ε) + rest(ε)`; and, as `ε ↓ 0`,
    `massA(ε) / ε^{7/2} → K w`, `rest(ε) / ε^{7/2} → 0`, and
    `Cap(ε) / ε^5 → G` with `G > 0`. Then `ε^{3/2} T(ε) → K w / G`.

    In the manuscript `T` is the mean hitting time `E_ν τ_B` from the
    capacitary starting law, `Cap` the capacity, `N = ∫ h e^{-U/ε - V}` with the
    equilibrium potential `h`, `massA` the mass of the ball `A` around `s_i`,
    `rest` the mass outside the six balls, `w = e^{-V(s_i)}`, and `G` the sum of
    the truncated conductances at `s_i`; these identifications and the premises
    are not formalized. -/
theorem firstPassage_limit {T N Cap massA rest : ℝ → ℝ} {K w G : ℝ} (hG : 0 < G)
    (hgreen : ∀ ε > 0, T ε * Cap ε = N ε)
    (hlower : ∀ ε > 0, massA ε ≤ N ε)
    (hupper : ∀ ε > 0, N ε ≤ massA ε + rest ε)
    (hmass : Tendsto (fun ε => massA ε / ε ^ (7 / 2 : ℝ)) (𝓝[>] 0) (𝓝 (K * w)))
    (hrest : Tendsto (fun ε => rest ε / ε ^ (7 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0))
    (hcap : Tendsto (fun ε => Cap ε / ε ^ (5 : ℝ)) (𝓝[>] 0) (𝓝 G)) :
    Tendsto (fun ε => ε ^ (3 / 2 : ℝ) * T ε) (𝓝[>] 0) (𝓝 (K * w / G)) := by
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
  have hN : Tendsto (fun ε => N ε / ε ^ (7 / 2 : ℝ)) (𝓝[>] 0) (𝓝 (K * w)) := by
    have hsum := hmass.add hrest
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmass hsum ?_ ?_
    · filter_upwards [hpos] with ε hε
      exact div_le_div_of_nonneg_right (hlower ε hε) (Real.rpow_nonneg hε.le _)
    · filter_upwards [hpos] with ε hε
      rw [← add_div]
      exact div_le_div_of_nonneg_right (hupper ε hε) (Real.rpow_nonneg hε.le _)
  have hquot := hN.div hcap hG.ne'
  have hcap_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Cap ε / ε ^ (5 : ℝ) :=
    hcap.eventually (lt_mem_nhds hG)
  refine hquot.congr' ?_
  filter_upwards [hpos, hcap_pos] with ε hε hc
  have h5 : 0 < ε ^ (5 : ℝ) := Real.rpow_pos_of_pos hε _
  have hCap : Cap ε ≠ 0 := by
    intro h; rw [h, zero_div] at hc; exact lt_irrefl 0 hc
  have hpow : ε ^ (7 / 2 : ℝ) * ε ^ (3 / 2 : ℝ) = ε ^ (5 : ℝ) := by
    rw [← Real.rpow_add hε]; norm_num
  have h72 : ε ^ (7 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have hT : T ε = N ε / Cap ε := by
    rw [← hgreen ε hε]; field_simp
  simp only [Pi.div_apply]
  rw [hT, ← hpow]
  field_simp

/-- At `V = 0` every vertex of the doubled complete graph `K_6` carries ten
    arcs of the same conductance `g > 0`, so the first-passage limit of
    `firstPassage_limit` with `w = 1` and `G = 10 g` is `K / (10 g)`. -/
theorem firstPassage_limit_symmetric {T N Cap massA rest : ℝ → ℝ} {K g : ℝ} (hg : 0 < g)
    (hgreen : ∀ ε > 0, T ε * Cap ε = N ε)
    (hlower : ∀ ε > 0, massA ε ≤ N ε)
    (hupper : ∀ ε > 0, N ε ≤ massA ε + rest ε)
    (hmass : Tendsto (fun ε => massA ε / ε ^ (7 / 2 : ℝ)) (𝓝[>] 0) (𝓝 K))
    (hrest : Tendsto (fun ε => rest ε / ε ^ (7 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0))
    (hcap : Tendsto (fun ε => Cap ε / ε ^ (5 : ℝ)) (𝓝[>] 0)
      (𝓝 (∑ _e : Fin 10, g))) :
    Tendsto (fun ε => ε ^ (3 / 2 : ℝ) * T ε) (𝓝[>] 0) (𝓝 (K / (10 * g))) := by
  have hG : (∑ _e : Fin 10, g) = 10 * g := by simp
  rw [hG] at hcap
  have := firstPassage_limit (K := K) (w := 1) (by positivity) hgreen hlower hupper
    (by simpa using hmass) hrest hcap
  simpa using this

/-! ## The six-state chain -/

/-- The reversible six-state generator
    `(Q a)_i = (1/m_i) ∑_j c_{ij} (a_j - a_i)` with vertex weights `m_i` and
    conductances `c_{ij}`; in the manuscript `m_i = K e^{-V(s_i)}` and `c_{ij}`
    is the total conductance of the arcs joining `s_i` and `s_j`. -/
noncomputable def chainGenerator (m : Fin 6 → ℝ) (c : Fin 6 → Fin 6 → ℝ) (a : Fin 6 → ℝ) :
    Fin 6 → ℝ :=
  fun i => (1 / m i) * ∑ j, c i j * (a j - a i)

/-- Dirichlet-form identity. For nonzero weights and symmetric conductances,
    `∑_i m_i b_i (Q a)_i = -(1/2) ∑_{i,j} c_{ij} (a_j - a_i)(b_j - b_i)`. Hence `Q`
    is self-adjoint in `L^2(m)`, and nonpositive when `c ≥ 0`. -/
theorem chainGenerator_dirichlet (m : Fin 6 → ℝ) (c : Fin 6 → Fin 6 → ℝ)
    (hm : ∀ i, m i ≠ 0) (hc : ∀ i j, c i j = c j i) (a b : Fin 6 → ℝ) :
    ∑ i, m i * b i * chainGenerator m c a i =
      -(1 / 2) * ∑ i, ∑ j, c i j * (a j - a i) * (b j - b i) := by
  have hleft : ∑ i, m i * b i * chainGenerator m c a i =
      ∑ i, ∑ j, c i j * (a j - a i) * b i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [chainGenerator, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hm i]
  have hswap : ∑ i, ∑ j, c i j * (a j - a i) * b j =
      -∑ i, ∑ j, c i j * (a j - a i) * b i := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc j i]; ring
  rw [hleft]
  have hexp : ∑ i, ∑ j, c i j * (a j - a i) * (b j - b i) =
      ∑ i, ∑ j, c i j * (a j - a i) * b j - ∑ i, ∑ j, c i j * (a j - a i) * b i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hexp, hswap]
  ring

/-- Reversibility in `L^2(m)`: `∑_i m_i b_i (Q a)_i = ∑_i m_i a_i (Q b)_i`. -/
theorem chainGenerator_selfAdjoint (m : Fin 6 → ℝ) (c : Fin 6 → Fin 6 → ℝ)
    (hm : ∀ i, m i ≠ 0) (hc : ∀ i j, c i j = c j i) (a b : Fin 6 → ℝ) :
    ∑ i, m i * b i * chainGenerator m c a i = ∑ i, m i * a i * chainGenerator m c b i := by
  rw [chainGenerator_dirichlet m c hm hc a b, chainGenerator_dirichlet m c hm hc b a]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Stationarity of the weights: `∑_i m_i (Q a)_i = 0` for every `a`, so the
    normalized weights `π_i = m_i / ∑_j m_j` form an invariant distribution of `Q`. -/
theorem chainGenerator_stationary (m : Fin 6 → ℝ) (c : Fin 6 → Fin 6 → ℝ)
    (hm : ∀ i, m i ≠ 0) (hc : ∀ i j, c i j = c j i) (a : Fin 6 → ℝ) :
    ∑ i, m i * chainGenerator m c a i = 0 := by
  have h := chainGenerator_dirichlet m c hm hc a (fun _ => 1)
  simp only [mul_one, sub_self, mul_zero, Finset.sum_const_zero] at h
  linarith [h]

/-- The resolvent operator `a ↦ λ a - Q a` as a linear map on `ℝ^6`. -/
noncomputable def chainResolventMap (m : Fin 6 → ℝ) (c : Fin 6 → Fin 6 → ℝ) (lam : ℝ) :
    (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun a := fun i => lam * a i - chainGenerator m c a i
  map_add' a b := by
    funext i
    simp only [chainGenerator, Pi.add_apply]
    rw [show ∑ j, c i j * (a j + b j - (a i + b i)) =
        ∑ j, c i j * (a j - a i) + ∑ j, c i j * (b j - b i) by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring]
    ring
  map_smul' r a := by
    funext i
    simp only [chainGenerator, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [show ∑ j, c i j * (r * a j - r * a i) = r * ∑ j, c i j * (a j - a i) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
    ring

/-- For positive weights, symmetric nonnegative conductances and `λ > 0`, the
    resolvent equation `λ a - Q a = g` has exactly one solution `a ∈ ℝ^6` for
    every `g ∈ ℝ^6`; this is the vector `a = (λ - Q)^{-1} g`. -/
theorem chainResolvent_bijective (m : Fin 6 → ℝ) (c : Fin 6 → Fin 6 → ℝ)
    (hm : ∀ i, 0 < m i) (hc : ∀ i j, c i j = c j i) (hc0 : ∀ i j, 0 ≤ c i j)
    {lam : ℝ} (hlam : 0 < lam) :
    Function.Bijective (chainResolventMap m c lam) := by
  have hinj : Function.Injective (chainResolventMap m c lam) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have hzero : ∀ i, lam * a i - chainGenerator m c a i = 0 := fun i => congrFun ha i
    have hm' : ∀ i, m i ≠ 0 := fun i => (hm i).ne'
    have hform := chainGenerator_dirichlet m c hm' hc a a
    have hQ : ∀ i, chainGenerator m c a i = lam * a i := fun i => by linarith [hzero i]
    simp only [hQ] at hform
    have hdir : 0 ≤ ∑ i, ∑ j, c i j * (a j - a i) * (a j - a i) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
        rw [mul_assoc]; exact mul_nonneg (hc0 i j) (mul_self_nonneg _)
    have hsq : 0 ≤ ∑ i, m i * a i * a i :=
      Finset.sum_nonneg fun i _ => by
        rw [mul_assoc]; exact mul_nonneg (hm i).le (mul_self_nonneg _)
    have hlhs : ∑ i, m i * a i * (lam * a i) = lam * ∑ i, m i * a i * a i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hlhs] at hform
    have hzsum : ∑ i, m i * a i * a i = 0 := by
      have : lam * ∑ i, m i * a i * a i ≤ 0 := by linarith
      have := (mul_nonpos_iff.mp this)
      rcases this with ⟨_, h⟩ | ⟨h, _⟩
      · exact le_antisymm h hsq
      · exact absurd h (not_le.mpr hlam)
    funext i
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
      rw [mul_assoc]; exact mul_nonneg (hm i).le (mul_self_nonneg (a i))).1 hzsum i
      (Finset.mem_univ i)
    have : a i * a i = 0 := by
      rw [mul_assoc] at hterm
      exact (mul_eq_zero.mp hterm).resolve_left (hm i).ne'
    simpa using mul_self_eq_zero.mp this
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-! ## The symmetric chain at `V = 0` -/

/-- Mean `(1/6) ∑_j a_j` of `a ∈ ℝ^6`. -/
noncomputable def chainMean (a : Fin 6 → ℝ) : ℝ := (1 / 6) * ∑ j, a j

/-- The candidate transition semigroup of the symmetric chain:
    `(P_t a)_i = mean(a) + e^{-12 g t / K} (a_i - mean(a))`. -/
noncomputable def symmetricSemigroup (K g t : ℝ) (a : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun i => chainMean a + Real.exp (-(12 * g / K) * t) * (a i - chainMean a)

/-- Weights and conductances of the chain at `V = 0`: every vertex weight is
    `K`, and two arcs of conductance `g` join every pair of distinct vertices. -/
noncomputable def symmetricConductance (g : ℝ) (i j : Fin 6) : ℝ :=
  if i = j then 0 else 2 * g

/- At `V = 0`, `(Q a)_i = (12 g / K)(mean(a) - a_i)`. -/
private theorem symmetricGenerator_apply (K g : ℝ) (a : Fin 6 → ℝ) (i : Fin 6) :
    chainGenerator (fun _ => K) (symmetricConductance g) a i =
      (12 * g / K) * (chainMean a - a i) := by
  simp only [chainGenerator, symmetricConductance, chainMean]
  fin_cases i <;> simp [Fin.sum_univ_six] <;> ring

/-- The semigroup `P_t` of `symmetricSemigroup` solves the Kolmogorov equation
    of the symmetric chain: `P_0 a = a` and `d/dt (P_t a)_i = (Q P_t a)_i` for
    every `t`, where `Q` has weights `K` and conductance `2 g` between distinct
    vertices. -/
theorem symmetricSemigroup_kolmogorov (K g : ℝ) (a : Fin 6 → ℝ) :
    symmetricSemigroup K g 0 a = a ∧
    ∀ t i, HasDerivAt (fun s => symmetricSemigroup K g s a i)
      (chainGenerator (fun _ => K) (symmetricConductance g) (symmetricSemigroup K g t a) i) t := by
  constructor
  · funext i; simp [symmetricSemigroup]
  · intro t i
    rw [symmetricGenerator_apply]
    have hmean : chainMean (symmetricSemigroup K g t a) = chainMean a := by
      simp only [chainMean, symmetricSemigroup, Fin.sum_univ_six]; ring
    rw [hmean]
    have hd := ((hasDerivAt_id t).const_mul (-(12 * g / K))).exp
    have := (hd.mul_const (a i - chainMean a)).const_add (chainMean a)
    convert this using 1
    · funext s; simp only [symmetricSemigroup, id]
    · simp only [symmetricSemigroup, id]; ring

/-- Stationary valley autocorrelation of the symmetric chain: for the uniform
    stationary law `π_i = 1/6`,
    `∑_i π_i (P_t e_i)_i = 1/6 + (5/6) e^{-12 g t / K}`, the probability that the
    chain occupies the same state at times `0` and `t`. -/
theorem symmetricSemigroup_autocorrelation (K g t : ℝ) :
    ∑ i : Fin 6, (1 / 6) * symmetricSemigroup K g t (fun j => if j = i then 1 else 0) i =
      1 / 6 + 5 / 6 * Real.exp (-(12 * g / K) * t) := by
  simp only [symmetricSemigroup, chainMean, Fin.sum_univ_six]
  simp
  ring

end TavisRudd.Papers.ConferenceNoiseMetastability
