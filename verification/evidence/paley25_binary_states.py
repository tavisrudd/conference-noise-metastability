#!/usr/bin/env python3
"""Exact certificate for the order-26 remark: binary ground states of the Paley(25) conference matrix.

Model.  F_25 = F_5[t]/(t^2 - 2) (2 is a non-square mod 5), with elements a + b t in lexicographic
order.  The Paley conference matrix C of order 26 has an apex row and column of +1, zero diagonal,
and C[x, y] = chi(x - y) on F_25, where chi is the quadratic character.  C is symmetric, C^2 = 25 I,
and l = sqrt(25) = 5.

Claims certified (standard library only, exact integer arithmetic):
  1. There are exactly 130 vectors s in {+-1}^26 with s_apex = +1 and C s = 5 s.  The search domain
     is all 2^25 sign choices on the field points; the search is an exact meet-in-the-middle join on
     the integer vector (5 I - C) s, so it is complete.  Each solution has 10 entries equal to -1,
     and by the spectral-defect identity each is a ground state of E = -(1/2) z* C z with E = -65.
  2. Higher-dimensional ground strata exist: there are binary +5 eigenvectors a, b, c whose
     entrywise product a*b*c is again a +5 eigenvector, with the four sign classes of (a*b, a*c)
     all nonempty.  Then the four vectors a * 1_B (B a sign class) lie in the +5 eigenspace, so
     z = sum_B e^{i theta_B} a * 1_B has unit-modulus entries and E(z) = -65 for every
     (theta_B); modulo common rotation this is a 3-dimensional flat torus of ground states.  The
     certificate records one such witness (a, b, c), its block sizes, and the eigenvector checks.

Usage:
  python3 verification/evidence/paley25_binary_states.py            # write the JSON certificate
  python3 verification/evidence/paley25_binary_states.py --check    # recompute and compare
"""

from __future__ import annotations

import argparse
import json
import sys
from itertools import product
from pathlib import Path

P = 5
NONRESIDUE = 2
L = 5
OUT = Path(__file__).with_suffix(".json")


def paley_matrix():
    els = [(a, b) for a in range(P) for b in range(P)]

    def mul(x, y):
        return ((x[0] * y[0] + NONRESIDUE * x[1] * y[1]) % P, (x[0] * y[1] + x[1] * y[0]) % P)

    squares = {mul(x, x) for x in els if x != (0, 0)}
    n = len(els) + 1
    C = [[0] * n for _ in range(n)]
    for i in range(1, n):
        C[0][i] = C[i][0] = 1
    for i, x in enumerate(els):
        for j, y in enumerate(els):
            if i != j:
                d = ((x[0] - y[0]) % P, (x[1] - y[1]) % P)
                C[i + 1][j + 1] = 1 if d in squares else -1
    return C


def matvec(C, v):
    return [sum(c * x for c, x in zip(row, v)) for row in C]


def is_eigen(C, v):
    return matvec(C, v) == [L * x for x in v]


def binary_states(C):
    """All s in {+-1}^n with s_0 = +1 and C s = 5 s, by exact meet-in-the-middle."""
    n = len(C)
    M = [[(L if i == j else 0) - C[i][j] for j in range(n)] for i in range(n)]  # 5 I - C
    cols = [[M[i][j] for i in range(n)] for j in range(n)]
    pts = list(range(1, n))
    half_a, half_b = pts[: len(pts) // 2], pts[len(pts) // 2 :]

    def partials(idx):
        out = {}
        for signs in product((1, -1), repeat=len(idx)):
            vec = [0] * n
            for j, s in zip(idx, signs):
                cj = cols[j]
                for i in range(n):
                    vec[i] += s * cj[i]
            out.setdefault(tuple(vec), []).append(signs)
        return out

    table_a = partials(half_a)
    apex = cols[0]
    sols = []
    for signs_b in product((1, -1), repeat=len(half_b)):
        vec = list(apex)
        for j, s in zip(half_b, signs_b):
            cj = cols[j]
            for i in range(n):
                vec[i] += s * cj[i]
        key = tuple(-x for x in vec)
        for signs_a in table_a.get(key, ()):
            s = [1] * n
            for j, x in zip(half_a, signs_a):
                s[j] = x
            for j, x in zip(half_b, signs_b):
                s[j] = x
            assert is_eigen(C, s)
            sols.append(s)
    return sorted(sols)


def energy_twice(C, s):
    return -sum(s[i] * C[i][j] * s[j] for i in range(len(s)) for j in range(len(s)))


def torus_witness(C, sols):
    as_set = {tuple(s) for s in sols}
    a = sols[0]
    for i, b in enumerate(sols):
        if b == a:
            continue
        for c in sols[i + 1 :]:
            if c == a:
                continue
            abc = [x * y * z for x, y, z in zip(a, b, c)]
            if abc[0] != 1:
                abc = [-x for x in abc]
            if tuple(abc) not in as_set:
                continue
            x = [p * q for p, q in zip(a, b)]
            y = [p * q for p, q in zip(a, c)]
            blocks = {}
            for k, key in enumerate(zip(x, y)):
                blocks.setdefault(key, []).append(k)
            if len(blocks) == 4:
                vecs = []
                for key in sorted(blocks):
                    v = [a[k] if k in blocks[key] else 0 for k in range(len(a))]
                    assert is_eigen(C, v)
                    vecs.append(v)
                return {"a": a, "b": b, "c": c,
                        "block_sizes": sorted(len(v) for v in blocks.values()),
                        "block_vectors_are_plus5_eigenvectors": True}
    raise AssertionError("no flat-torus witness found")


def build():
    C = paley_matrix()
    n = len(C)
    sq = [[sum(C[i][k] * C[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    assert all(C[i][j] == C[j][i] for i in range(n) for j in range(n))
    assert all(C[i][i] == 0 for i in range(n))
    assert sq == [[(n - 1) if i == j else 0 for j in range(n)] for i in range(n)]
    sols = binary_states(C)
    neg = sorted({s.count(-1) for s in sols})
    energies = sorted({energy_twice(C, s) // 2 for s in sols})
    return {
        "schema_version": 1,
        "model": "Paley conference matrix of order 26 over F_5[t]/(t^2-2), apex index 0",
        "order": n,
        "l": L,
        "C_symmetric_zero_diagonal_C2_equals_25I": True,
        "search_domain": "all s in {+-1}^26 with s_apex = +1 (2^25 sign vectors), exact meet-in-the-middle",
        "binary_plus5_eigenvector_count": len(sols),
        "negative_entry_counts": neg,
        "ground_energy_of_binary_states": energies,
        "binary_states": sols,
        "flat_three_torus_witness": torus_witness(C, sols),
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    data = build()
    text = json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n"
    if args.check:
        if OUT.read_text() != text:
            print("FAIL: paley25_binary_states.json differs from recomputation", file=sys.stderr)
            return 1
        print(f"PASS: {data['binary_plus5_eigenvector_count']} binary +5 states and flat 3-torus witness recomputed")
        return 0
    OUT.write_text(text)
    print(f"wrote {OUT.name}: {data['binary_plus5_eigenvector_count']} states")
    return 0


if __name__ == "__main__":
    sys.exit(main())
