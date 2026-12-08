#!/usr/bin/env python3
"""Independent stdlib-only rational replay for six_mode_dodecahedron.json.

Uses only Python's standard library (`fractions.Fraction`, `itertools`, `math`,
`json`) — no SymPy — to independently verify:
  - C_6^2 = 5 I_6 and |G| = |H| = 60.
  - All 32 binary states and energy counts {-5: 6, -3: 10, 3: 10, 5: 6}.
  - Exact G(10, 2) dodecahedral descending saddle graph (20 vertices, 30 edges,
    3-regularity, exact adjacency isomorphism).
  - Exact dodecahedral Laplacian characteristic polynomial via Faddeev-LeVerrier
    over Q compared against the expanded factored polynomial.
  - Degree-252 breakdown and high-precision numeric check of barrier Delta,
    saddle determinant magnitude D, and Eyring-Kramers edge prefactor kappa.
"""

from __future__ import annotations

import itertools as it
import json
import math
from fractions import Fraction
from pathlib import Path

CERT_PATH = Path(__file__).resolve().parent / "six_mode_dodecahedron.json"


def matmul_int(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def charpoly_faddeev(M: list[list[Fraction]]) -> list[Fraction]:
    """Return coefficients [c_n, c_{n-1}, ..., c_0] of det(lam I - M)."""
    n = len(M)
    B = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    coeffs = [Fraction(1)]
    for k in range(1, n + 1):
        # B_k = M B_{k-1} + c_{k-1} I  (with B_0 = 0, so B_1 = I)
        if k == 1:
            B = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
        else:
            MB = [[sum(M[i][t] * B[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
            ck_prev = coeffs[-1]
            B = [[MB[i][j] + (ck_prev if i == j else Fraction(0)) for j in range(n)] for i in range(n)]
        MB_cur = [[sum(M[i][t] * B[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
        tr = sum(MB_cur[i][i] for i in range(n))
        coeffs.append(-tr / k)
    return coeffs


def poly_mul(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def replay() -> None:
    cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    C = cert["conference_matrix"]["entries"]
    assert len(C) == 6 and all(len(r) == 6 for r in C)
    C2 = matmul_int(C, C)
    for i in range(6):
        for j in range(6):
            assert C2[i][j] == (5 if i == j else 0)

    G = []
    H = []
    for p in it.permutations(range(6)):
        for sign, grp in ((1, G), (-1, H)):
            d = (1,) + tuple(sign * C[p[0]][p[j]] for j in range(1, 6))
            if all(d[i] * d[j] * C[p[i]][p[j]] == sign * C[i][j] for i in range(6) for j in range(i + 1, 6)):
                grp.append((p, d))
    assert len(G) == 60 and len(H) == 60

    # Binary energies
    counts: dict[int, int] = {}
    for bits in it.product((1, -1), repeat=5):
        z = (1,) + bits
        E = -sum(z[i] * C[i][j] * z[j] for i in range(6) for j in range(6)) // 2
        counts[E] = counts.get(E, 0) + 1
    assert counts == {-5: 6, -3: 10, 3: 10, 5: 6}

    # G(10, 2) dodecahedral graph isomorphism
    def canon12(a: tuple[int, ...]) -> tuple[int, ...]:
        return tuple((x - a[0]) % 12 for x in a)

    def act12(g: tuple[tuple[int, ...], tuple[int, ...]], a: tuple[int, ...]) -> tuple[int, ...]:
        p, d = g
        return canon12(tuple(a[p[i]] + (6 if d[i] == -1 else 0) for i in range(6)))

    mset = {act12(g, canon12((0, -2, -2, 0, 2, 2))) for g in G}
    u = canon12((1, 3, 5, -3, -1, 1))
    v = canon12((-1, 3, 7, -3, -1, 1))
    assert u in mset and v in mset
    edges = {tuple(sorted((act12(g, u), act12(g, v)))) for g in G}
    labels = [tuple(x) for x in cert["dodecahedral_graph"]["vertex_labels_mod12"]]
    assert len(labels) == 20 and set(labels) == mset
    g10_2 = [(i, (i + 1) % 10) for i in range(10)] + [(i, i + 10) for i in range(10)] + [(i + 10, (i + 2) % 10 + 10) for i in range(10)]
    assert len(edges) == 30 and edges == {tuple(sorted((labels[i], labels[j]))) for i, j in g10_2}

    # Dodecahedral Laplacian charpoly over Q via Faddeev-LeVerrier
    L = [[Fraction(3 if i == j else 0) for j in range(20)] for i in range(20)]
    for i, j in g10_2:
        L[i][j] = L[j][i] = Fraction(-1)
    cp = charpoly_faddeev(L)

    expected = [Fraction(1), Fraction(0)]  # lambda
    for _ in range(4):
        expected = poly_mul(expected, [Fraction(1), Fraction(-5)])
    for _ in range(4):
        expected = poly_mul(expected, [Fraction(1), Fraction(-3)])
    for _ in range(5):
        expected = poly_mul(expected, [Fraction(1), Fraction(-2)])
    for _ in range(3):
        expected = poly_mul(expected, [Fraction(1), Fraction(-6), Fraction(4)])
    assert cp == expected

    # Degree breakdown & Eyring-Kramers numeric check
    bd = cert["boundary_exhaustion"]["degree_breakdown"]
    assert sum(bd.values()) == cert["boundary_exhaustion"]["total_degree"] == 252

    r2 = math.sqrt(2.0)
    a = (math.sqrt(2.0 * r2 - 1.0) + r2 - 1.0) / 2.0
    b = (math.sqrt(2.0 * r2 - 1.0) - r2 + 1.0) / 2.0
    D = (2.0 - 2.0 * a) * (2.0 + 2.0 * b) * 12.0 * a * b * (2.0 * a * a - 2.0 * b * b + 2.0 * a + 2.0 * b)
    kappa = (2.0 - 2.0 * a) / (2.0 * math.pi) * math.sqrt(9.0 / D)
    barrier = 6.0 - math.sqrt(13.0 + 16.0 * r2)
    ek = cert["eyring_kramers"]
    assert abs(D - float(ek["saddle_det_magnitude_decimal_12"])) < 1e-9
    assert abs(kappa - float(ek["edge_prefactor_decimal_12"])) < 1e-11
    assert abs(barrier - float(ek["barrier_decimal_12"])) < 1e-11

    print("REPLAY PASS: six_mode_dodecahedron.json independently verified (stdlib rational arithmetic).")


if __name__ == "__main__":
    replay()
