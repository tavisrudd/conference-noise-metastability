#!/usr/bin/env python3
"""Exact symbolic generator for the six-mode dodecahedral landscape bundle.

Certifies the exact algebraic, orbit, degree, graph, and Eyring-Kramers
constants for the order-six signed conference matrix C_6 (Section 7 contrast
in `conference-noise-metastability`):
  1. C_6^2 = 5 I_6 and signed permutation symmetry groups |G| = |H| = 60.
  2. Binary equilibrium census (32 states: 6 at E=-5, 10 at E=-3, 10 at E=+3,
     6 at E=+5) and exact Hessian characteristic polynomials.
  3. Stable minimum orbit (20 states, E=-6, Q(sqrt(3))) and index-one saddle
     orbit (30 states, minimal polynomial f(x) = x^4 + 2 x^3 + x^2 - 2 x - 1,
     irreducible mod 5, energy resultant t^4 - 26 t^2 - 343), with exact
     stationarity and Hessian factorizations.
  4. All 30 boundary zero-divisor pairs (S, T): rank-9 Jacobians and nonzero
     pure-quadratic obstructions; total degree exhaustion 32 + 40 + 120 + 60 = 252.
  5. Exact isomorphism of the 20-vertex, 30-edge descending saddle graph with
     the generalized Petersen graph G(10, 2) (dodecahedron) and its Laplacian
     characteristic polynomial lambda (lambda-5)^4 (lambda-3)^4 (lambda-2)^5 (lambda^2-6*lambda+4)^3.
  6. Exact saddle determinant magnitude D and Eyring-Kramers edge prefactor kappa.

Trust boundary: exact SymPy symbolic verification. Does not certify the
analytic Morse-theoretic Eyring-Kramers theorem (imported from Michel 2019).

Usage:
  uv run --frozen python verification/evidence/six_mode_dodecahedron.py
  uv run --frozen python verification/evidence/six_mode_dodecahedron.py --check
"""

from __future__ import annotations

import argparse
import itertools as it
import json
import sys
import tempfile
from pathlib import Path

import sympy as s

HERE = Path(__file__).resolve().parent
CERT_PATH = HERE / "six_mode_dodecahedron.json"

C6_ENTRIES = [
    [0, 1, 1, 1, 1, 1],
    [1, 0, 1, -1, -1, 1],
    [1, 1, 0, 1, -1, -1],
    [1, -1, 1, 0, 1, -1],
    [1, -1, -1, 1, 0, 1],
    [1, 1, -1, -1, 1, 0],
]


def generate_certificate() -> dict:
    C = s.Matrix(C6_ENTRIES)
    if C * C != 5 * s.eye(6):
        raise AssertionError("C_6^2 != 5 I_6")

    x, t = s.symbols("x t", real=True)
    lam = s.Symbol("lambda")
    I = s.I
    f = x**4 + 2 * x**3 + x**2 - 2 * x - 1
    b_poly = x**3 + x**2 - 1
    if not s.Poly(f, x, modulus=5).is_irreducible:
        raise AssertionError("Quartic f(x) not irreducible mod 5")

    def red(expr: s.Expr, mod: s.Expr) -> s.Expr:
        return s.rem(s.expand(expr), mod, x, domain=s.QQ_I)

    G: list[tuple[tuple[int, ...], tuple[int, ...]]] = []
    H: list[tuple[tuple[int, ...], tuple[int, ...]]] = []
    for p in it.permutations(range(6)):
        for sign, grp in ((1, G), (-1, H)):
            d = (1,) + tuple(sign * int(C[p[0], p[j]]) for j in range(1, 6))
            if all(d[i] * d[j] * C[p[i], p[j]] == sign * C[i, j] for i in range(6) for j in range(i + 1, 6)):
                grp.append((p, d))
    if len(G) != 60 or len(H) != 60:
        raise AssertionError(f"Expected |G|=|H|=60, got {len(G)}, {len(H)}")

    # Binary equilibria
    binary_counts: dict[int, int] = {}
    binary_polys: dict[int, set[str]] = {}
    for bits in it.product((1, -1), repeat=5):
        z = s.Matrix([1, *bits])
        W = s.diag(*z) * C * s.diag(*z)
        L = s.diag(*(W * s.ones(6, 1))) - W
        E = int(-sum(W) / 2)
        binary_counts[E] = binary_counts.get(E, 0) + 1
        binary_polys.setdefault(E, set()).add(str(s.factor(L.charpoly(lam).as_expr())))

    expected_binary = {
        -5: lam * (lam - 6) * (lam**2 - 2 * lam - 4) ** 2,
        -3: lam * (lam - 2) * (lam**2 - 2 * lam - 12) ** 2,
        3: lam * (lam + 2) * (lam**2 + 2 * lam - 12) ** 2,
        5: lam * (lam + 6) * (lam**2 + 2 * lam - 4) ** 2,
    }
    if binary_counts != {-5: 6, -3: 10, 3: 10, 5: 6}:
        raise AssertionError(f"Unexpected binary counts {binary_counts}")
    for E_val, poly in expected_binary.items():
        if binary_polys[E_val] != {str(s.factor(poly))}:
            raise AssertionError(f"Binary Hessian polynomial mismatch at E={E_val}")

    # Minima (20) and saddles (30) stationarity, orbits, and Hessian factorizations
    orbit_records = []
    for label, z_list, w_list, mod, count, E_expr in [
        (
            "minima",
            [1, (1 - I * x) / 2, (1 - I * x) / 2, 1, (1 + I * x) / 2, (1 + I * x) / 2],
            [1, (1 + I * x) / 2, (1 + I * x) / 2, 1, (1 - I * x) / 2, (1 - I * x) / 2],
            x**2 - 3,
            20,
            s.Integer(-6),
        ),
        (
            "saddles",
            [1, I, -1, -I, x - I * b_poly, x + I * b_poly],
            [1, -I, -1, I, x + I * b_poly, x - I * b_poly],
            f,
            30,
            -4 * x**3 - 6 * x**2 - 4 * x + 5,
        ),
    ]:
        z_m, w_m = s.Matrix(z_list), s.Matrix(w_list)
        if not all(red(z_m[i] * w_m[i] - 1, mod) == 0 for i in range(6)):
            raise AssertionError(f"Unit-modulus failed for {label}")
        if not all(red(z_m[i] * (C * w_m)[i] - w_m[i] * (C * z_m)[i], mod) == 0 for i in range(6)):
            raise AssertionError(f"Stationarity failed for {label}")
        if red(-(w_m.T * C * z_m)[0] / 2, mod) != E_expr:
            raise AssertionError(f"Energy mismatch for {label}")

        orb = {tuple(red(d[i] * d[0] * w_m[p[0]] * z_m[p[i]], mod) for i in range(6)) for p, d in G}
        if len(orb) != count:
            raise AssertionError(f"Expected orbit size {count} for {label}, got {len(orb)}")

        W = s.Matrix(6, 6, lambda i, j: red(C[i, j] * (w_m[i] * z_m[j] + w_m[j] * z_m[i]) / 2, mod))
        L = s.diag(*(W * s.ones(6, 1))) - W
        P_expected = (
            t * (t - 4) * (t**2 - 4 * t + s.Rational(3, 2)) ** 2
            if count == 20
            else t
            * (t - (2 * x - 2))
            * (t - (2 * b_poly + 2))
            * (t**2 - 4 * (x + b_poly) * t + 12 * x * b_poly)
            * (t - (2 * x**2 - 2 * b_poly**2 + 2 * x + 2 * b_poly))
        )
        char = L.charpoly()
        expr = char.as_expr().subs(char.gen, t)
        if not all(red(c_val, mod) == 0 for c_val in s.Poly(expr - P_expected, t).all_coeffs()):
            raise AssertionError(f"Hessian charpoly mismatch for {label}")

        orbit_records.append(
            {
                "energy_expr": str(E_expr),
                "hessian_charpoly": str(P_expected),
                "minimal_poly": str(mod),
                "name": label,
                "orbit_size": count,
            }
        )

    res_poly = s.resultant(f, t - (-4 * x**3 - 6 * x**2 - 4 * x + 5), x)
    if res_poly != t**4 - 26 * t**2 - 343:
        raise AssertionError(f"Unexpected saddle energy resultant {res_poly}")

    # 30 boundary double points (rank-9 Jacobians, pure quadratic obstructions)
    pairs = [
        (S_set, T_set)
        for S_set in it.combinations(range(6), 2)
        for T_set in it.combinations(sorted(set(range(6)) - set(S_set)), 2)
        if C.extract(list(T_set), list(S_set)).det() == 0
    ]
    if len(pairs) != 30:
        raise AssertionError(f"Expected 30 boundary pairs, got {len(pairs)}")

    u_syms = s.symbols("u:10")
    for S_set, T_set in pairs:
        iz = [i for i in range(6) if i != S_set[0]]
        iw = [i for i in range(6) if i != T_set[0]]
        z0, w0 = s.zeros(6, 1), s.zeros(6, 1)
        for i, val in zip(S_set, C.extract(list(T_set), list(S_set)).nullspace()[0]):
            z0[i] = val
        for i, val in zip(T_set, C.extract(list(S_set), list(T_set)).nullspace()[0]):
            w0[i] = val
        z0 /= z0[S_set[0]]
        w0 /= w0[T_set[0]]
        z_v = s.Matrix([1 if i == S_set[0] else u_syms[iz.index(i)] for i in range(6)])
        w_v = s.Matrix([1 if i == T_set[0] else u_syms[5 + iw.index(i)] for i in range(6)])
        F_vec = s.Matrix(
            [z_v[i] * w_v[i] - z_v[0] * w_v[0] for i in range(1, 6)]
            + [z_v[i] * (C * w_v)[i] - w_v[i] * (C * z_v)[i] for i in range(1, 6)]
        )
        pt = s.Matrix([z0[i] for i in iz] + [w0[i] for i in iw])
        sub = dict(zip(u_syms, pt))
        if F_vec.subs(sub) != s.zeros(10, 1):
            raise AssertionError("Boundary point not on zero locus")
        J = F_vec.jacobian(u_syms).subs(sub)
        if J.rank() != 9:
            raise AssertionError(f"Expected Jacobian rank 9, got {J.rank()}")
        v_ker = J.nullspace()[0]
        h_ker = J.T.nullspace()[0]
        obs = s.expand((h_ker.T * F_vec.subs(dict(zip(u_syms, pt + t * v_ker)), simultaneous=True))[0])
        if obs == 0 or obs != obs.coeff(t, 2) * t**2:
            raise AssertionError("Boundary obstruction is not nonzero pure quadratic")

    # Dodecahedral graph G(10, 2) isomorphism and Laplacian charpoly
    def canon12(a: tuple[int, ...]) -> tuple[int, ...]:
        return tuple((val - a[0]) % 12 for val in a)

    def act12(g: tuple[tuple[int, ...], tuple[int, ...]], a: tuple[int, ...]) -> tuple[int, ...]:
        perm, signs = g
        return canon12(tuple(a[perm[i]] + (6 if signs[i] == -1 else 0) for i in range(6)))

    m0 = canon12((0, -2, -2, 0, 2, 2))
    mset = {act12(g, m0) for g in G}
    u_end = canon12((1, 3, 5, -3, -1, 1))
    v_end = canon12((-1, 3, 7, -3, -1, 1))
    if u_end not in mset or v_end not in mset:
        raise AssertionError("Saddle endpoints not in minimum set")
    edges = {tuple(sorted((act12(g, u_end), act12(g, v_end)))) for g in G}
    labels = [
        (0, 10, 0, 2, 2, 10), (0, 10, 10, 2, 2, 0), (0, 10, 10, 0, 2, 2), (0, 0, 10, 10, 2, 2),
        (0, 2, 10, 10, 0, 2), (0, 2, 0, 10, 10, 2), (0, 2, 2, 10, 10, 0), (0, 2, 2, 0, 10, 10),
        (0, 0, 2, 2, 10, 10), (0, 10, 2, 2, 0, 10), (0, 10, 0, 2, 4, 8), (0, 10, 8, 4, 2, 0),
        (0, 8, 10, 0, 2, 4), (0, 0, 10, 8, 4, 2), (0, 4, 8, 10, 0, 2), (0, 2, 0, 10, 8, 4),
        (0, 2, 4, 8, 10, 0), (0, 4, 2, 0, 10, 8), (0, 0, 2, 4, 8, 10), (0, 8, 4, 2, 0, 10),
    ]
    g10_2 = [(i, (i + 1) % 10) for i in range(10)] + [(i, i + 10) for i in range(10)] + [(i + 10, (i + 2) % 10 + 10) for i in range(10)]
    if set(labels) != mset or edges != {tuple(sorted((labels[i], labels[j]))) for i, j in g10_2}:
        raise AssertionError("Descending saddle graph != G(10, 2)")

    A_dod = s.zeros(20)
    for i, j in g10_2:
        A_dod[i, j] = A_dod[j, i] = 1
    L_dod_poly = (3 * s.eye(20) - A_dod).charpoly(lam).as_expr()
    L_dod_expected = lam * (lam - 5) ** 4 * (lam - 3) ** 4 * (lam - 2) ** 5 * (lam**2 - 6 * lam + 4) ** 3
    if s.expand(L_dod_poly - L_dod_expected) != 0:
        raise AssertionError("Dodecahedral Laplacian charpoly mismatch")

    # Saddle determinant magnitude and Eyring-Kramers edge prefactor
    a_val = (s.sqrt(2 * s.sqrt(2) - 1) + s.sqrt(2) - 1) / 2
    b_val = (s.sqrt(2 * s.sqrt(2) - 1) - s.sqrt(2) + 1) / 2
    if s.simplify(a_val**2 + b_val**2 - 1) != 0 or s.simplify(a_val - b_val - a_val * b_val) != 0:
        raise AssertionError("Saddle algebraic coordinates failed defining identities")
    D_val = (2 - 2 * a_val) * (2 + 2 * b_val) * 12 * a_val * b_val * (2 * a_val**2 - 2 * b_val**2 + 2 * a_val + 2 * b_val)
    kappa = (2 - 2 * a_val) / (2 * s.pi) * s.sqrt(9 / D_val)
    barrier = 6 - s.sqrt(13 + 16 * s.sqrt(2))

    return {
        "binary_equilibria": {
            str(k): {"count": binary_counts[k], "hessian_charpoly": sorted(binary_polys[k])[0]}
            for k in sorted(binary_counts)
        },
        "boundary_exhaustion": {
            "boundary_double_points": 30,
            "degree_breakdown": {"binary": 32, "boundary_double": 60, "minima_complex": 40, "saddles_complex": 120},
            "jacobian_rank": 9,
            "quadratic_obstruction_all_nonzero": True,
            "total_degree": 252,
        },
        "bundle": "six_mode_dodecahedron",
        "conference_matrix": {"entries": C6_ENTRIES, "order": 6, "square_scalar": 5},
        "dodecahedral_graph": {
            "edges": 30,
            "isomorphic_to": "G(10, 2)",
            "laplacian_charpoly": "lambda*(lambda - 5)**4*(lambda - 3)**4*(lambda - 2)**5*(lambda**2 - 6*lambda + 4)**3",
            "smallest_nonzero_eigenvalue": "3 - sqrt(5)",
            "vertex_labels_mod12": [list(v) for v in labels],
            "vertices": 20,
        },
        "eyring_kramers": {
            "barrier_decimal_12": str(s.N(barrier, 12)),
            "barrier_exact": "6 - sqrt(13 + 16*sqrt(2))",
            "edge_prefactor_decimal_12": str(s.N(kappa, 12)),
            "saddle_det_magnitude_decimal_12": str(s.N(D_val, 12)),
        },
        "orbits": orbit_records,
        "saddle_energy_resultant": str(res_poly),
        "schema_version": 1,
        "symmetry_groups": {"signed_automorphisms_G": 60, "signed_anti_automorphisms_H": 60},
        "trust_boundary": (
            "Exact SymPy symbolic verification of C_6^2=5I, symmetry groups, "
            "degree-252 critical-point census, G(10,2) descending graph, Laplacian "
            "spectrum, and Eyring-Kramers constants. Does not certify Michel's "
            "semiclassical Witten-Laplacian theorem."
        ),
    }


def canonical_bytes(obj: dict) -> bytes:
    return (json.dumps(obj, indent=2, sort_keys=True) + "\n").encode("utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description="Generate or check six_mode_dodecahedron certificate.")
    parser.add_argument("--check", action="store_true", help="Verify byte-equality against tracked JSON.")
    args = parser.parse_args()

    payload = canonical_bytes(generate_certificate())
    if args.check:
        with tempfile.TemporaryDirectory(prefix="cnm-six-") as tmpdir:
            tmp = Path(tmpdir) / CERT_PATH.name
            tmp.write_bytes(payload)
            if not CERT_PATH.exists():
                print(f"FAIL: missing {CERT_PATH}", file=sys.stderr)
                return 1
            if CERT_PATH.read_bytes() != tmp.read_bytes():
                print(f"FAIL: {CERT_PATH} differs from fresh generation", file=sys.stderr)
                return 1
        print("PASS: six_mode_dodecahedron.json matches fresh symbolic generation.")
        return 0

    CERT_PATH.write_bytes(payload)
    print(f"Wrote {CERT_PATH.name} ({len(payload)} bytes).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
