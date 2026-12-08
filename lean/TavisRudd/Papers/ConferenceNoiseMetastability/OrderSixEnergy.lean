import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TavisRudd.Papers.ConferenceNoiseMetastability.GroundStateEnergy
import TavisRudd.Papers.ConferenceNoiseMetastability.DodecahedralGraph

/-!
# The order-six Kuramoto energy

The Kuramoto energy of a phase vector `θ : Fin 6 → ℝ` for the order-six
conference matrix `C_6` is `E(θ) = -(1/2) ∑_{j,k} C_{jk} cos(θ_k - θ_j)`
(`sixPhaseEnergy`). This module connects the integer computations of
`OrderSixConference` and `DodecahedralGraph` to this real energy:

- `sixPhaseEnergy_thirds`: for phases that are multiples of `π/3`, the energy is
  `-(1/4)` times an integer sum built from `2 cos(π t / 3) ∈ {±1, ±2}`;
- `binaryConfiguration_sixPhaseEnergy`: a binary configuration `z ∈ {±1}^6`,
  realized by phases in `{0, π}`, has energy `-(1/2) z^T C_6 z`, so the census
  `binaryEnergy_census` gives energies `-5, -3, +3, +5` with multiplicities
  `6, 10, 10, 6`;
- `minimumPhase_sixPhaseEnergy`: each of the twenty listed three-phase vectors
  has energy `-6`;
- `sixPhaseEnergy_torusSlice`: on the two-torus
  `θ(ψ, φ) = (ψ, π/2, π - ψ, -π/2, φ, -φ)`,
  `E + 6 = 2 (cos ψ - cos φ)^2 + (2 sin φ + 1)^2`.

Not formalized: that these configurations are critical points, their Morse
indices, the global minimality of `-6`, the invariance of the two-torus under
the gradient flow, and the trapping argument for the saddle connections.

Scope and trust boundary: the integer identities are kernel reductions
(`decide`); the passage to `Real.cos` uses Mathlib's values of `cos` at
multiples of `π/3` and its periodicity. No native evaluation, external
certificate, or project axiom.
-/

namespace TavisRudd.Papers.ConferenceNoiseMetastability

open Real

/-- Kuramoto energy of a phase vector `θ : Fin 6 → ℝ` for the order-six
    conference matrix: `E(θ) = -(1/2) ∑_{j,k} C_{jk} cos(θ_k - θ_j)`. -/
noncomputable def sixPhaseEnergy (θ : Fin 6 → ℝ) : ℝ :=
  -(1 / 2) * ∑ j, ∑ k, (orderSixConference j k : ℝ) * Real.cos (θ k - θ j)

/- `cos(π t / 3) = doubledCosThird t / 2` for every natural `t`. -/
private theorem cos_pi_div_three_mul (t : ℕ) :
    Real.cos (π / 3 * t) = (doubledCosThird t : ℝ) / 2 := by
  have ht : (t : ℝ) = ((t % 6 : ℕ) : ℝ) + 6 * ((t / 6 : ℕ) : ℝ) := by
    have := Nat.mod_add_div t 6
    exact_mod_cast this.symm
  have hper : Real.cos (π / 3 * t) = Real.cos (π / 3 * ((t % 6 : ℕ) : ℝ)) := by
    rw [ht, mul_add, show π / 3 * (6 * ((t / 6 : ℕ) : ℝ)) = ((t / 6 : ℕ) : ℝ) * (2 * π) by ring]
    exact Real.cos_add_nat_mul_two_pi _ _
  rw [hper]
  have hdc : doubledCosThird t = doubledCosThird (t % 6) := by
    simp [doubledCosThird]
  rw [hdc]
  have hcases : t % 6 = 0 ∨ t % 6 = 1 ∨ t % 6 = 2 ∨ t % 6 = 3 ∨ t % 6 = 4 ∨ t % 6 = 5 := by
    omega
  rcases hcases with h | h | h | h | h | h <;> rw [h]
  · simp [doubledCosThird]
  · simp [doubledCosThird, Real.cos_pi_div_three]
  · have : π / 3 * ((2 : ℕ) : ℝ) = π - π / 3 := by push_cast; ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; simp [doubledCosThird]; norm_num
  · have : π / 3 * ((3 : ℕ) : ℝ) = π := by push_cast; ring
    rw [this, Real.cos_pi]; simp [doubledCosThird]
  · have : π / 3 * ((4 : ℕ) : ℝ) = π / 3 + π := by push_cast; ring
    rw [this, Real.cos_add_pi, Real.cos_pi_div_three]; simp [doubledCosThird]; norm_num
  · have : π / 3 * ((5 : ℕ) : ℝ) = -(π / 3) + 2 * π := by push_cast; ring
    rw [this, Real.cos_add_two_pi, Real.cos_neg, Real.cos_pi_div_three]
    simp [doubledCosThird]

/-- Energy of a phase vector in units of `π/3`. For `n : Fin 6 → ℕ` with every
    `n_k < 6`, `E((π/3) n)` equals `-(1/4) ∑_{j,k} C_{jk} doubledCosThird(n_k + 6 - n_j)`,
    where `doubledCosThird t = 2 cos(π t / 3)` is an integer. -/
theorem sixPhaseEnergy_thirds (n : Fin 6 → ℕ) (hn : ∀ k, n k < 6) :
    sixPhaseEnergy (fun k => π / 3 * n k) =
      -(1 / 4) * ((sumFin6 fun j => sumFin6 fun k =>
        orderSixConference j k * doubledCosThird (n k + 6 - n j) : ℤ) : ℝ) := by
  have hterm : ∀ j k, Real.cos (π / 3 * n k - π / 3 * n j) =
      (doubledCosThird (n k + 6 - n j) : ℝ) / 2 := by
    intro j k
    have hle : n j ≤ n k + 6 := by have := hn j; omega
    have : π / 3 * (n k : ℝ) - π / 3 * n j = π / 3 * ((n k + 6 - n j : ℕ) : ℝ) - 2 * π := by
      rw [Nat.cast_sub hle]; push_cast; ring
    rw [this, Real.cos_sub_two_pi, cos_pi_div_three_mul]
  simp only [sixPhaseEnergy, hterm, sumFin6_eq_sum]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Each of the twenty listed three-phase minima has Kuramoto energy `-6`:
    `E((π/3) n) = -6` for the phase vector `n` of minimum `i`. -/
theorem minimumPhase_sixPhaseEnergy (i : Fin 20) :
    sixPhaseEnergy (fun k => π / 3 * minimumPhase i k) = -6 := by
  have hn : ∀ k, minimumPhase i k < 6 := by revert i; decide
  rw [sixPhaseEnergy_thirds _ hn]
  have h := minimumPhase_energy i
  simp only [minimumEnergyTimesFour] at h
  have h' : (sumFin6 fun j => sumFin6 fun k =>
      orderSixConference j k * doubledCosThird (minimumPhase i k + 6 - minimumPhase i j)) = 24 := by
    linarith
  rw [h']
  norm_num

/-- Phase of oscillator `k` in the binary configuration with code `c`, in units
    of `π/3`: `0` where `z_k = 1` and `3` (phase `π`) where `z_k = -1`. -/
def binaryPhase (c : Fin 32) (k : Fin 6) : ℕ :=
  if binaryConfiguration c k = -1 then 3 else 0

/- For binary phases the thirds form of the energy is twice the quadratic form. -/
private theorem binaryPhase_thirds :
    ∀ c : Fin 32,
      (sumFin6 fun j => sumFin6 fun k =>
        orderSixConference j k * doubledCosThird (binaryPhase c k + 6 - binaryPhase c j)) =
        2 * binaryQuadraticForm c := by
  decide

/-- Every binary configuration `z ∈ {±1}^6`, `z_0 = 1`, realized by the phases
    `θ_k ∈ {0, π}`, has Kuramoto energy `E = -(1/2) z^T C_6 z`. With
    `binaryEnergy_census`, the thirty-two binary configurations have energies
    `-5, -3, +3, +5` with multiplicities `6, 10, 10, 6`. -/
theorem binaryConfiguration_sixPhaseEnergy (c : Fin 32) :
    sixPhaseEnergy (fun k => π / 3 * binaryPhase c k) = -(binaryQuadraticForm c : ℝ) / 2 := by
  have hn : ∀ k, binaryPhase c k < 6 := by intro k; unfold binaryPhase; split_ifs <;> norm_num
  rw [sixPhaseEnergy_thirds _ hn, binaryPhase_thirds c]
  push_cast
  ring

/-- The two-parameter phase family
    `θ(ψ, φ) = (ψ, π/2, π - ψ, -π/2, φ, -φ)`. -/
noncomputable def torusSlice (ψ φ : ℝ) : Fin 6 → ℝ :=
  ![ψ, π / 2, π - ψ, -(π / 2), φ, -φ]

/-- Sum-of-squares form of the energy on the two-torus `θ(ψ, φ)`:
    `E(θ(ψ, φ)) + 6 = 2 (cos ψ - cos φ)^2 + (2 sin φ + 1)^2` for all real
    `ψ, φ`; in particular `E ≥ -6` on this torus. -/
theorem sixPhaseEnergy_torusSlice (ψ φ : ℝ) :
    sixPhaseEnergy (torusSlice ψ φ) + 6 =
      2 * (Real.cos ψ - Real.cos φ) ^ 2 + (2 * Real.sin φ + 1) ^ 2 := by
  have e0 : torusSlice ψ φ 0 = ψ := rfl
  have e1 : torusSlice ψ φ 1 = π / 2 := rfl
  have e2 : torusSlice ψ φ 2 = π - ψ := rfl
  have e3 : torusSlice ψ φ 3 = -(π / 2) := rfl
  have e4 : torusSlice ψ φ 4 = φ := rfl
  have e5 : torusSlice ψ φ 5 = -φ := rfl
  have c : ∀ i j : Fin 6, (orderSixConference i j : ℝ) =
      ((if i = j then 0 else if i.val = 0 ∨ j.val = 0 then 1
        else if (j.val + 5 - i.val) % 5 = 1 ∨ (j.val + 5 - i.val) % 5 = 4 then 1 else -1 : ℤ) : ℝ) :=
    fun _ _ => rfl
  simp only [sixPhaseEnergy, Fin.sum_univ_six, e0, e1, e2, e3, e4, e5, c]
  norm_num
  simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.cos_neg, Real.sin_neg,
    Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
  linear_combination (-3) * Real.sin_sq_add_cos_sq φ - Real.sin_sq_add_cos_sq ψ

end TavisRudd.Papers.ConferenceNoiseMetastability
