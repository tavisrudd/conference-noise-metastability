/-!
# Order-ten signed symmetric conference matrix

Defines the order-ten signed symmetric conference matrix `C : Fin 10 → Fin 10 → ℤ`
associated with the `3 × 3` grid plus apex, together with its six binary `+3`
eigenstates `binaryEigenstates : Fin 6 → Fin 10 → ℤ`.

Scope and trust boundary: this module provides the base definitions for the
order-ten finite algebraic identities (`C^2 = 9 I`, `C V = 3 V`, cut spectra,
and the `K_5` incidence quartic). Analytic Laplace, capacity, and hitting-time
results reside in the accompanying manuscript.
-/

namespace ConferenceNoiseMetastability

/-- The `3 × 3` grid coordinates of indices `1, ..., 9` in `Fin 10`. -/
def gridCoord (k : Fin 10) : Option (Fin 3 × Fin 3) :=
  if h : k.val = 0 then
    none
  else
    let m := k.val - 1
    some (⟨m / 3, by omega⟩, ⟨m % 3, by omega⟩)

/-- Entry `(i, j)` of the order-ten signed symmetric conference matrix `C`. -/
def orderTenConference (i j : Fin 10) : Int :=
  if i = j then
    0
  else
    match gridCoord i, gridCoord j with
    | none, _ => 1
    | _, none => 1
    | some (a, b), some (c, d) =>
        if a = c || b = d then 1 else -1

/-- The six binary `+3` eigenstates of `orderTenConference`: three row vectors
    followed by three negated column vectors. -/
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

end ConferenceNoiseMetastability
