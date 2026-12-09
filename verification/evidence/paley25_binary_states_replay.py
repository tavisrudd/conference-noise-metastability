#!/usr/bin/env python3
"""Independent stdlib-only replay for paley25_binary_states.json.

Method independent of the generator's meet-in-the-middle join.  A vector s = (1; 1 - 2*1_N) with
N a set of field points satisfies C s = 5 s exactly when |N| = (q - l)/2 = 10 and every point of N
has 6 Paley neighbours in N while every point outside N has 4 (an equitable 2-partition of the
Paley graph on F_25; this is the eigenvector equation rewritten with A = (S + J - I)/2).  The replay
enumerates all such N by backtracking with exact neighbour-count pruning, and checks that:
  - the resulting set of vectors equals the certificate's list (so the count 130 is reproduced);
  - every listed vector satisfies C s = 5 s with C rebuilt here and has energy -65;
  - the flat-torus witness has a*b*c equal (up to sign) to a listed state, four nonempty sign
    blocks, and each block vector a * 1_B satisfies C v = 5 v.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

CERT = Path(__file__).with_name("paley25_binary_states.json")
P, NR, L = 5, 2, 5


def build():
    els = [(a, b) for a in range(P) for b in range(P)]
    sq = set()
    for a, b in els:
        if (a, b) != (0, 0):
            sq.add(((a * a + NR * b * b) % P, (2 * a * b) % P))
    q = len(els)
    adj = [[False] * q for _ in range(q)]
    for i, x in enumerate(els):
        for j, y in enumerate(els):
            if i != j and ((x[0] - y[0]) % P, (x[1] - y[1]) % P) in sq:
                adj[i][j] = True
    C = [[0] * (q + 1) for _ in range(q + 1)]
    for i in range(1, q + 1):
        C[0][i] = C[i][0] = 1
    for i in range(q):
        for j in range(q):
            if i != j:
                C[i + 1][j + 1] = 1 if adj[i][j] else -1
    return q, adj, C


def equitable_sets(q, adj):
    size, k = (q - L) // 2, (q - 1) // 2
    inside, outside = k // 2, (k - L + 1) // 2  # 6 and 4 for q = 25
    nbrs = [[j for j in range(q) if adj[i][j]] for i in range(q)]
    state = [None] * q  # True in N, False out
    out = []

    def feasible(i):
        cnt_in = sum(1 for j in nbrs[i] if state[j] is True)
        undecided = sum(1 for j in nbrs[i] if state[j] is None)
        target = inside if state[i] else outside
        return cnt_in <= target <= cnt_in + undecided

    def rec(pos, chosen):
        if chosen > size or chosen + (q - pos) < size:
            return
        if pos == q:
            if chosen == size:
                out.append(frozenset(i for i in range(q) if state[i]))
            return
        for val in (True, False):
            state[pos] = val
            ok = all(feasible(i) for i in [pos] + nbrs[pos] if state[i] is not None)
            if ok:
                rec(pos + 1, chosen + (1 if val else 0))
        state[pos] = None

    rec(0, 0)
    return out


def main():
    cert = json.loads(CERT.read_text())
    q, adj, C = build()
    n = q + 1
    sets = equitable_sets(q, adj)
    vecs = sorted([1] + [(-1 if i in N else 1) for i in range(q)] for N in sets)
    assert cert["binary_plus5_eigenvector_count"] == len(vecs) == 130, len(vecs)
    assert vecs == cert["binary_states"], "state list differs from the certificate"

    def mv(v):
        return [sum(C[i][j] * v[j] for j in range(n)) for i in range(n)]

    for s in vecs:
        assert mv(s) == [L * x for x in s]
        e2 = -sum(s[i] * C[i][j] * s[j] for i in range(n) for j in range(n))
        assert e2 == -130  # 2E = -130, E = -65
    w = cert["flat_three_torus_witness"]
    a, b, c = w["a"], w["b"], w["c"]
    abc = [x * y * z for x, y, z in zip(a, b, c)]
    assert abc in vecs or [-x for x in abc] in vecs
    blocks = {}
    for k in range(n):
        blocks.setdefault((a[k] * b[k], a[k] * c[k]), []).append(k)
    assert len(blocks) == 4 and sorted(len(v) for v in blocks.values()) == w["block_sizes"]
    for idx in blocks.values():
        v = [a[k] if k in idx else 0 for k in range(n)]
        assert mv(v) == [L * x for x in v]
    print("REPLAY PASS: paley25_binary_states.json independently verified (equitable-partition backtracking).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
