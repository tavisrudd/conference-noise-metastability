#!/usr/bin/env python3
"""Generate the witness tables of the order-six dodecahedral-graph modules.

Writes `TavisRudd/Papers/ConferenceNoiseMetastability/DodecahedronData.lean`, a
definitions-only Lean module holding:

- the twenty three-phase minima of the order-six Kuramoto energy, as phase
  vectors in units of pi/3 with the phase of oscillator 0 normalized to 0,
  obtained as the orbit of the manuscript's representative minimum
  (0, 2, 4, -4, -2, 0) pi/6 under the signed automorphism group of C_6;
- a bijection from these minima to the vertices of the generalized Petersen
  graph G(10, 2);
- integer eigenvector bases of the Laplacian of G(10, 2) for the eigenvalues
  0, 2, 3, 5, and integer pairs (a, b) with L(a + b sqrt 5) = (3 + sqrt 5)(a + b sqrt 5);
- for each basis, a choice of rows whose square minor is nonzero.

The data are witnesses only: every property used is checked by the Lean
kernel in `DodecahedralGraph.lean` and `DodecahedralSpectrum.lean`. Standard
library only; deterministic output.

Usage (from any directory):
    python3 verification/generate_dodecahedron_data.py          # write
    python3 verification/generate_dodecahedron_data.py --check  # compare
"""

from __future__ import annotations

import argparse
import itertools
import sys
from fractions import Fraction
from pathlib import Path

OUT = (
    Path(__file__).resolve().parents[1]
    / "TavisRudd" / "Papers" / "ConferenceNoiseMetastability" / "DodecahedronData.lean"
)

C6 = [
    [0, 1, 1, 1, 1, 1],
    [1, 0, 1, -1, -1, 1],
    [1, 1, 0, 1, -1, -1],
    [1, -1, 1, 0, 1, -1],
    [1, -1, -1, 1, 0, 1],
    [1, 1, -1, -1, 1, 0],
]


def signed_automorphisms() -> list[tuple[tuple[int, ...], tuple[int, ...]]]:
    """Signed permutations (p, d), d_0 = 1, with d_i d_j C[p i][p j] = C[i][j]."""
    result = []
    for p in itertools.permutations(range(6)):
        for d in itertools.product((1, -1), repeat=6):
            if d[0] == 1 and all(
                d[i] * d[j] * C6[p[i]][p[j]] == C6[i][j] for i in range(6) for j in range(6)
            ):
                result.append((p, d))
    return result


def normalize(m: list[int]) -> tuple[int, ...]:
    return tuple((x - m[0]) % 12 for x in m)


def act(g, m: tuple[int, ...]) -> tuple[int, ...]:
    p, d = g
    return normalize([(m[p[i]] + (0 if d[i] == 1 else 6)) % 12 for i in range(6)])


def petersen_adjacency() -> list[list[int]]:
    adj = [[0] * 20 for _ in range(20)]
    for i in range(10):
        for a, b in ((i, (i + 1) % 10), (i, 10 + i), (10 + i, 10 + (i + 2) % 10)):
            adj[a][b] = adj[b][a] = 1
    return adj


def shift_distance(a: tuple[int, ...], b: tuple[int, ...]) -> int:
    best = None
    for s in range(12):
        total = 0
        for k in range(6):
            r = (b[k] - a[k] - s) % 12
            total += min(r, 12 - r)
        best = total if best is None else min(best, total)
    return best


def isomorphism(adj_a, adj_b) -> list[int]:
    def extend(phi, used):
        k = len(phi)
        if k == 20:
            return phi
        for t in range(20):
            if t not in used and all(adj_a[k][j] == adj_b[t][phi[j]] for j in range(k)):
                found = extend(phi + [t], used | {t})
                if found:
                    return found
        return None

    found = extend([], set())
    if found is None:
        raise SystemExit("no isomorphism found")
    return found


class Q5:
    """Element p + q sqrt 5 of Q(sqrt 5)."""

    def __init__(self, p, q=0):
        self.p, self.q = Fraction(p), Fraction(q)

    def __add__(self, o): return Q5(self.p + o.p, self.q + o.q)
    def __sub__(self, o): return Q5(self.p - o.p, self.q - o.q)
    def __mul__(self, o): return Q5(self.p * o.p + 5 * self.q * o.q, self.p * o.q + self.q * o.p)

    def inv(self):
        n = self.p * self.p - 5 * self.q * self.q
        return Q5(self.p / n, -self.q / n)

    def zero(self): return self.p == 0 and self.q == 0


def nullspace(rows: list[list[Q5]]) -> list[list[Q5]]:
    """Reduced row echelon nullspace basis over Q(sqrt 5)."""
    m = [r[:] for r in rows]
    n = len(m[0])
    pivots = []
    r = 0
    for c in range(n):
        pivot = next((i for i in range(r, len(m)) if not m[i][c].zero()), None)
        if pivot is None:
            continue
        m[r], m[pivot] = m[pivot], m[r]
        inv = m[r][c].inv()
        m[r] = [x * inv for x in m[r]]
        for i in range(len(m)):
            if i != r and not m[i][c].zero():
                f = m[i][c]
                m[i] = [x - f * y for x, y in zip(m[i], m[r])]
        pivots.append(c)
        r += 1
    free = [c for c in range(n) if c not in pivots]
    basis = []
    for f in free:
        v = [Q5(0) for _ in range(n)]
        v[f] = Q5(1)
        for i, c in enumerate(pivots):
            v[c] = Q5(0) - m[i][f]
        basis.append(v)
    return basis


def lcm_denominator(values) -> int:
    out = 1
    for x in values:
        d = Fraction(x).denominator
        out = out * d // __import__("math").gcd(out, d)
    return out


def det(matrix):
    if len(matrix) == 1:
        return matrix[0][0]
    total = None
    for j in range(len(matrix)):
        minor = [row[:j] + row[j + 1:] for row in matrix[1:]]
        term = matrix[0][j] * det(minor)
        if j % 2:
            term = Q5(0) - term if isinstance(term, Q5) else -term
        total = term if total is None else total + term
    return total


def nonzero(x) -> bool:
    return not x.zero() if isinstance(x, Q5) else x != 0


def minor_rows(vectors) -> list[int]:
    k = len(vectors)
    for rows in itertools.combinations(range(20), k):
        if nonzero(det([[v[r] for v in vectors] for r in rows])):
            return list(rows)
    raise SystemExit("no nonzero minor")


def lean_list(values) -> str:
    return "[" + ", ".join(str(v) for v in values) + "]"


def render() -> str:
    group = signed_automorphisms()
    seed = normalize([0, 2, 4, -4, -2, 0])
    minima = sorted({act(g, seed) for g in group})
    if len(minima) != 20 or any(x % 2 for m in minima for x in m):
        raise SystemExit("unexpected orbit size")
    adj_minima = [
        [1 if i != j and shift_distance(minima[i], minima[j]) == 4 else 0 for j in range(20)]
        for i in range(20)
    ]
    petersen = petersen_adjacency()
    phi = isomorphism(adj_minima, petersen)

    laplacian = [[(3 if i == j else 0) - petersen[i][j] for j in range(20)] for i in range(20)]
    integer_bases = {}
    for lam in (0, 2, 3, 5):
        rows = [[Q5(laplacian[i][j] - (lam if i == j else 0)) for j in range(20)] for i in range(20)]
        basis = []
        for v in nullspace(rows):
            scale = lcm_denominator([x.p for x in v])
            basis.append([int(x.p * scale) for x in v])
        integer_bases[lam] = basis
    rows = [
        [Q5(laplacian[i][j]) - (Q5(3, 1) if i == j else Q5(0)) for j in range(20)]
        for i in range(20)
    ]
    irrational = []
    for v in nullspace(rows):
        scale = lcm_denominator([x.p for x in v] + [x.q for x in v])
        irrational.append(([int(x.p * scale) for x in v], [int(x.q * scale) for x in v]))

    lines = [
        "/-!",
        "# Witness tables for the order-six dodecahedral graph",
        "",
        "Generated by `verification/generate_dodecahedron_data.py`; do not edit by hand.",
        "Definitions only. The tables are witnesses: every property used is checked",
        "by kernel reduction in `DodecahedralGraph` and `DodecahedralSpectrum`, so no",
        "property of the generator is trusted.",
        "",
        "- `minimumPhaseTable`: twenty phase vectors in units of `π/3`, oscillator `0`",
        "  normalized to phase `0`; generated as the orbit of `(0, 2, 4, -4, -2, 0) π/6`",
        "  under the signed automorphisms of the order-six conference matrix.",
        "- `petersenLabelTable`: a bijection from these twenty vectors to the vertices",
        "  `0, ..., 19` of the generalized Petersen graph `G(10, 2)` (outer vertices",
        "  `0, ..., 9`, inner vertices `10, ..., 19`).",
        "- `laplacianEigenbasisTable λ`: integer eigenvectors of the Laplacian of",
        "  `G(10, 2)` for `λ ∈ {0, 2, 3, 5}`; `goldenEigenTable`: integer pairs",
        "  `(a, b)` for eigenvectors `a + b √5` with eigenvalue `3 + √5`.",
        "- `*MinorRows`: for each basis, rows whose square minor is nonzero.",
        "-/",
        "",
        "namespace TavisRudd.Papers.ConferenceNoiseMetastability",
        "",
        "/-- Twenty phase vectors in units of `π/3` (entries in `0, ..., 5`), with",
        "    oscillator `0` at phase `0`. -/",
        "def minimumPhaseTable : List (List Nat) :=",
        "  " + lean_list(lean_list(x // 2 for x in m) for m in minima),
        "",
        "/-- Image in `G(10, 2)` of each entry of `minimumPhaseTable`. -/",
        "def petersenLabelTable : List Nat :=",
        "  " + lean_list(phi),
        "",
        "/-- Integer eigenvector bases of the Laplacian of `G(10, 2)`, listed for the",
        "    eigenvalues `0, 2, 3, 5` in that order. -/",
        "def laplacianEigenbasisTable : List (Int × List (List Int)) :=",
        "  " + lean_list(
            f"({lam}, {lean_list(lean_list(v) for v in integer_bases[lam])})"
            for lam in (0, 2, 3, 5)
        ),
        "",
        "/-- Integer pairs `(a, b)` such that `a + b √5` is an eigenvector of the",
        "    Laplacian of `G(10, 2)` with eigenvalue `3 + √5`. -/",
        "def goldenEigenTable : List (List Int × List Int) :=",
        "  " + lean_list(f"({lean_list(a)}, {lean_list(b)})" for a, b in irrational),
        "",
        "/-- For each eigenvalue `0, 2, 3, 5`, rows of `Fin 20` whose square minor of",
        "    the corresponding integer basis is nonzero. -/",
        "def laplacianMinorRows : List (List Nat) :=",
        "  " + lean_list(lean_list(minor_rows(integer_bases[lam])) for lam in (0, 2, 3, 5)),
        "",
        "/-- Rows of `Fin 20` whose `3 × 3` minor of the `3 + √5` eigenvectors is a",
        "    nonzero element of `ℤ[√5]`. -/",
        "def goldenMinorRows : List Nat :=",
        "  " + lean_list(minor_rows([[Q5(a[i], b[i]) for i in range(20)] for a, b in irrational])),
        "",
        "end TavisRudd.Papers.ConferenceNoiseMetastability",
        "",
    ]
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    text = render()
    if args.check:
        if OUT.read_text(encoding="utf-8") != text:
            print(f"FAIL: {OUT.name} differs from the generator output", file=sys.stderr)
            return 1
        print(f"PASS: {OUT.name} matches the generator output")
        return 0
    OUT.write_text(text, encoding="utf-8")
    print(f"wrote {OUT.name}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
