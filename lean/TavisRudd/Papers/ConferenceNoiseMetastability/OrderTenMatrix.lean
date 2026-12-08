/-!
# Order-ten signed symmetric conference matrix

Defines the order-ten signed symmetric conference matrix `orderTenConference`
on `Fin 10` (an apex vertex `0` joined positively to all nine cells of a
`3 × 3` grid, with distinct grid cells coupled by `+1` when they share a row or
column and `-1` otherwise), together with its six binary `+3` eigenstates
`binaryEigenstate` indexed by `Fin 6`.

Proves six finite integer matrix identities by Lean kernel reduction (`decide`)
over `Fin 10` and `Fin 6`:
- `orderTenConference_diag`: every diagonal entry vanishes;
- `orderTenConference_symm`: the matrix is symmetric;
- `orderTenConference_sq`: the matrix square equals `9` times the identity;
- `orderTenConference_mul_binaryEigenstate`: each of the six binary vectors is
  a `+3` eigenvector;
- `binaryEigenstate_gram`: the `6 × 6` Gram matrix has `10` on the diagonal and
  `-2` off the diagonal (`12 I - 2 J`);
- `binaryEigenstate_outer`: the `10 × 10` outer-product sum equals `6 I + 2 C`.

Scope and trust boundary: every theorem in this module is discharged by Lean
kernel reduction over `Fin 10` and `Fin 6`, with no external certificates,
custom axioms, or unverified compiler evaluation. Analytic Laplace asymptotics,
Dirichlet-form capacity limits, local Poincaré inequalities, and Markov-chain
convergence are outside this module and live in the accompanying manuscript.
-/

namespace TavisRudd.Papers.ConferenceNoiseMetastability

/-- Maps `Fin 10` to `none` at the apex index `0` and to row-major `3 × 3` grid
    coordinates `some ((k - 1) / 3, (k - 1) % 3)` for `k ∈ {1, ..., 9}`. -/
def gridCoord (k : Fin 10) : Option (Fin 3 × Fin 3) :=
  if h : k.val = 0 then
    none
  else
    let m := k.val - 1
    some (⟨m / 3, by omega⟩, ⟨m % 3, by omega⟩)

/-- Entry `(i, j)` of the `10 × 10` integer conference matrix on `Fin 10`:
    `0` on the diagonal (`i = j`); `+1` between the apex (`0`) and any grid
    cell or between distinct grid cells sharing a row or column; and `-1`
    between distinct grid cells in different rows and columns. -/
def orderTenConference (i j : Fin 10) : Int :=
  if i = j then
    0
  else
    match gridCoord i, gridCoord j with
    | none, _ => 1
    | _, none => 1
    | some (a, b), some (c, d) =>
        if a = c || b = d then 1 else -1

/-- Entry `k : Fin 10` of the `idx : Fin 6` binary `±1` eigenvector of
    `orderTenConference`. For `idx ∈ {0, 1, 2}`, the vector equals `-1` on
    grid row `idx` and `+1` on the remaining six cells and the apex; for
    `idx ∈ {3, 4, 5}`, it equals `+1` on grid column `idx - 3` and `-1` on the
    remaining six cells and the apex. -/
def binaryEigenstate (idx : Fin 6) (k : Fin 10) : Int :=
  if h : idx.val < 3 then
    match gridCoord k with
    | none => 1
    | some (a, _) => if a.val = idx.val then -1 else 1
  else
    let j := idx.val - 3
    match gridCoord k with
    | none => -1
    | some (_, b) => if b.val = j then 1 else -1

/-- Exact finite sum of `f : Fin 10 → Int` over all ten indices `0, ..., 9`. -/
def sumFin10 (f : Fin 10 → Int) : Int :=
  (List.finRange 10).foldl (fun acc k => acc + f k) 0

/-- Exact finite sum of `f : Fin 6 → Int` over all six indices `0, ..., 5`. -/
def sumFin6 (f : Fin 6 → Int) : Int :=
  (List.finRange 6).foldl (fun acc k => acc + f k) 0

/-- Every diagonal entry `orderTenConference i i` (`i : Fin 10`) is `0`. -/
theorem orderTenConference_diag :
    ∀ i : Fin 10, orderTenConference i i = 0 := by
  decide

/-- For all `i, j : Fin 10`, `orderTenConference i j = orderTenConference j i`. -/
theorem orderTenConference_symm :
    ∀ i j : Fin 10, orderTenConference i j = orderTenConference j i := by
  decide

/-- Conference identity on `Fin 10`: the matrix product of `orderTenConference`
    with itself (summed via `sumFin10`) equals `9` on the diagonal (`i = j`)
    and `0` off the diagonal (`i ≠ j`). -/
theorem orderTenConference_sq :
    ∀ i j : Fin 10,
      sumFin10 (fun k => orderTenConference i k * orderTenConference k j) =
        if i = j then 9 else 0 := by
  decide

/-- Eigenvector identity on `Fin 6 × Fin 10`: multiplying `orderTenConference`
    by each column `binaryEigenstate idx` (summed via `sumFin10`) yields
    `3 * binaryEigenstate idx i` for every `idx : Fin 6` and `i : Fin 10`. -/
theorem orderTenConference_mul_binaryEigenstate :
    ∀ (idx : Fin 6) (i : Fin 10),
      sumFin10 (fun k => orderTenConference i k * binaryEigenstate idx k) =
        3 * binaryEigenstate idx i := by
  decide

/-- Centered-simplex Gram identity on `Fin 6`: the inner product of
    `binaryEigenstate a` and `binaryEigenstate b` (summed via `sumFin10`)
    equals `10` when `a = b` and `-2` when `a ≠ b`. -/
theorem binaryEigenstate_gram :
    ∀ a b : Fin 6,
      sumFin10 (fun k => binaryEigenstate a k * binaryEigenstate b k) =
        if a = b then 10 else -2 := by
  decide

/-- Outer-product identity on `Fin 10`: summing
    `binaryEigenstate a i * binaryEigenstate a j` over `a : Fin 6` (via
    `sumFin6`) equals `(if i = j then 6 else 0) + 2 * orderTenConference i j`. -/
theorem binaryEigenstate_outer :
    ∀ i j : Fin 10,
      sumFin6 (fun a => binaryEigenstate a i * binaryEigenstate a j) =
        (if i = j then 6 else 0) + 2 * orderTenConference i j := by
  decide

end TavisRudd.Papers.ConferenceNoiseMetastability
