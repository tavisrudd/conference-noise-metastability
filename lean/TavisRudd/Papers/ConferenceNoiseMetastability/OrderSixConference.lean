import TavisRudd.Papers.ConferenceNoiseMetastability.OrderTenMatrix

/-!
# The order-six conference matrix: binary census and boundary supports

Defines the order-six signed symmetric conference matrix `orderSixConference`
on `Fin 6`: oscillator `0` is coupled by `+1` to the others, and oscillators
`1, ..., 5` carry `+1` couplings along the pentagon `1-2-3-4-5-1` and `-1`
couplings along its diagonals.

Kernel-checked (`decide`) finite statements:

- `orderSixConference_diag`, `orderSixConference_symm`, `orderSixConference_sq`:
  zero diagonal, symmetry, and `C_6^2 = 5 I_6`;
- `binaryEnergy_census`: among the thirty-two sign vectors `z` with `z_0 = 1`,
  the quantity `z^T C_6 z = -2 E(z)` takes the value `10` six times, `6` ten
  times, `-6` ten times, and `-10` six times; so the binary configurations have
  energies `-5, -3, +3, +5` with multiplicities `6, 10, 10, 6`;
- `twoByTwo_singular_count`: among ordered pairs of disjoint two-element sets
  `S, T ⊂ Fin 6`, exactly thirty have `det C_6[T, S] = 0`, and every `S` has
  exactly two such `T` (`twoByTwo_singular_per_pair`);
- `twoByThree_injective`: for disjoint `S` with two elements and `T` with
  three, some `2 × 2` minor of `C_6[T, S]` is nonzero, so `C_6[T, S]` has
  trivial kernel;
- `threeByThree_nonsingular`: for disjoint three-element `S, T`,
  `det C_6[T, S] ≠ 0`.

These are the finite inputs of the manuscript's boundary-support argument:
a boundary point with supports `S = supp z`, `T = supp w` needs nonzero kernel
vectors of `C_6[T, S]` and of `C_6[S, T] = C_6[T, S]^T`; singletons are
excluded because the off-diagonal entries are nonzero, the `(2, 3)`, `(2, 4)`
and `(3, 3)` splits by the last two statements (a `(2, 4)` block contains a
`(2, 3)` block), and the `(2, 2)` splits leave exactly thirty pairs. That
deduction, the projective scheme, its degree, and the Morse and energy
statements of the census are not formalized here.

Scope and trust boundary: kernel reduction over `Fin 6` and over the
thirty-two binary configurations; no Mathlib, native evaluation, external
certificate, or project axiom.
-/

namespace TavisRudd.Papers.ConferenceNoiseMetastability

/-- Entry `(i, j)` of the order-six conference matrix `C_6`: `0` on the
    diagonal, `+1` between oscillator `0` and any other, `+1` between pentagon
    neighbours `i, j ∈ {1, ..., 5}` (`j - i ≡ ±1 mod 5`), and `-1` between
    pentagon diagonals (`j - i ≡ ±2 mod 5`). -/
def orderSixConference (i j : Fin 6) : Int :=
  if i = j then 0
  else if i.val = 0 ∨ j.val = 0 then 1
  else
    let d := (j.val + 5 - i.val) % 5
    if d = 1 ∨ d = 4 then 1 else -1

/-- Every diagonal entry of `C_6` vanishes. -/
theorem orderSixConference_diag : ∀ i : Fin 6, orderSixConference i i = 0 := by
  decide

/-- `C_6` is symmetric. -/
theorem orderSixConference_symm :
    ∀ i j : Fin 6, orderSixConference i j = orderSixConference j i := by
  decide

/-- Conference identity at order six: `C_6^2 = 5 I_6`, with the matrix product
    summed by `sumFin6`. -/
theorem orderSixConference_sq :
    ∀ i j : Fin 6,
      sumFin6 (fun k => orderSixConference i k * orderSixConference k j) =
        if i = j then 5 else 0 := by
  decide

/-- The binary configuration with code `c : Fin 32`: `z_0 = 1` and, for
    `k ∈ {1, ..., 5}`, `z_k = -1` when bit `k - 1` of `c` is set and `+1`
    otherwise. -/
def binaryConfiguration (c : Fin 32) (k : Fin 6) : Int :=
  if k.val = 0 then 1 else if (c.val >>> (k.val - 1)) % 2 = 1 then -1 else 1

/-- `z^T C_6 z` for the binary configuration with code `c`; it equals
    `-2 E(z)` for the Kuramoto energy `E(z) = -(1/2) z^T C_6 z`. -/
def binaryQuadraticForm (c : Fin 32) : Int :=
  sumFin6 fun j => sumFin6 fun k =>
    binaryConfiguration c j * orderSixConference j k * binaryConfiguration c k

/-- Exact finite count of the codes `c : Fin 32` satisfying a predicate. -/
def countFin32 (p : Fin 32 → Bool) : Nat :=
  (List.finRange 32).countP p

/-- Binary census at order six: among the thirty-two binary configurations
    with `z_0 = 1`, `z^T C_6 z` equals `10` for six, `6` for ten, `-6` for ten,
    and `-10` for six, and takes no other value. Equivalently the energies
    `E = -(1/2) z^T C_6 z` are `-5, -3, +3, +5` with multiplicities
    `6, 10, 10, 6`. -/
theorem binaryEnergy_census :
    countFin32 (fun c => binaryQuadraticForm c = 10) = 6 ∧
    countFin32 (fun c => binaryQuadraticForm c = 6) = 10 ∧
    countFin32 (fun c => binaryQuadraticForm c = -6) = 10 ∧
    countFin32 (fun c => binaryQuadraticForm c = -10) = 6 := by
  decide

/-- Determinant of the `2 × 2` block `C_6[{c, d}, {a, b}]` (rows `c, d`,
    columns `a, b`). -/
def blockDet2 (c d a b : Fin 6) : Int :=
  orderSixConference c a * orderSixConference d b -
    orderSixConference c b * orderSixConference d a

/-- Whether `S = {a, b}` (`a < b`) and `T = {c, d}` (`c < d`) are disjoint
    two-element sets with `det C_6[T, S] = 0`. -/
def singularTwoByTwo (a b c d : Fin 6) : Bool :=
  decide (a < b ∧ c < d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ blockDet2 c d a b = 0)

/-- Exactly thirty ordered pairs `(S, T)` of disjoint two-element subsets of
    `Fin 6` have `det C_6[T, S] = 0`. -/
theorem twoByTwo_singular_count :
    ((List.finRange 6).flatMap fun a => (List.finRange 6).flatMap fun b =>
      (List.finRange 6).flatMap fun c => (List.finRange 6).filter fun d =>
        singularTwoByTwo a b c d).length = 30 := by
  decide

/-- Every two-element `S = {a, b}` admits exactly two disjoint two-element `T`
    with `det C_6[T, S] = 0`. -/
theorem twoByTwo_singular_per_pair :
    ∀ a b : Fin 6, a < b →
      ((List.finRange 6).flatMap fun c => (List.finRange 6).filter fun d =>
        singularTwoByTwo a b c d).length = 2 := by
  decide

/-- For disjoint `S = {a, b}` and `T = {c, d, e}`, some `2 × 2` minor of the
    `3 × 2` block `C_6[T, S]` is nonzero. -/
theorem twoByThree_injective :
    ∀ a b c d e : Fin 6, a < b → c < d → d < e →
      a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e →
      blockDet2 c d a b ≠ 0 ∨ blockDet2 c e a b ≠ 0 ∨ blockDet2 d e a b ≠ 0 := by
  decide

/-- Determinant of the `3 × 3` block `C_6[{d, e, f}, {a, b, c}]`. -/
def blockDet3 (d e f a b c : Fin 6) : Int :=
  orderSixConference d a * blockDet2 e f b c -
    orderSixConference d b * blockDet2 e f a c +
    orderSixConference d c * blockDet2 e f a b

/-- For disjoint three-element `S = {a, b, c}` and `T = {d, e, f}`,
    `det C_6[T, S] ≠ 0`. -/
theorem threeByThree_nonsingular :
    ∀ a b c d e f : Fin 6, a < b → b < c → d < e → e < f →
      a ≠ d → a ≠ e → a ≠ f → b ≠ d → b ≠ e → b ≠ f → c ≠ d → c ≠ e → c ≠ f →
      blockDet3 d e f a b c ≠ 0 := by
  decide

end TavisRudd.Papers.ConferenceNoiseMetastability
