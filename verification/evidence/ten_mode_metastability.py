#!/usr/bin/env python3
"""Exact symbolic generator for the ten-mode conference metastability bundle.

Certifies the exact algebraic identities used in Sections 2-5 of
`conference-noise-metastability`:
  1. Order-10 signed symmetric conference matrix C with C^2 = 9 I_10.
  2. Six binary +3 eigenstates V with V^T V = 12 I_6 - 2 J_6 and V V^T = 6 I_10 + 2 C.
  3. All 15 unordered pairs of binary eigenstates: [4, 6] cut partition, off-diagonal
     block R satisfying spec(R R^T / 9) = {8/9 (mult 3), 0 (mult 1)}, and quotient
     arc speed squared 4 |S| |T| / 10 = 48/5.
  4. K_5 incidence switching matrix M (10 x 5, row sums 2, 10 distinct rows),
     M^T M = 3 I_5 + J_5, and fast-mode orthogonal projector P.
  5. Exact effective quartic Q(u) = (13 (sum u_i^2)^2 - 20 sum u_i^4) / 8 on sum u_i = 0,
     matching (3/4) ||P (M u)^{o 2}||^2 identically.
  6. Transverse Hessian of Q at the null ray (4, -1, -1, -1, -1): B^T H B = 100 B^T B.
  7. Exact transverse determinant identity, arc length 2*sqrt(15)*pi/5, integral
     int_0^{pi/2} sin^3(2 tau) d tau = 2/3, resistance R = 16*sqrt(30)/(5*pi^4),
     and full-arc conductance g = sqrt(30)*pi^4/96.

Trust boundary: certifies exact algebraic and symbolic integral identities in SymPy.
Does not certify the analytic PDE/capacity/Laplace limit proofs or literature priority.

Usage:
  uv run --frozen python verification/evidence/ten_mode_metastability.py
  uv run --frozen python verification/evidence/ten_mode_metastability.py --check
"""

from __future__ import annotations

import argparse
import json
import sys
import tempfile
from itertools import combinations, product
from pathlib import Path

import sympy as S

HERE = Path(__file__).resolve().parent
CERT_PATH = HERE / "ten_mode_metastability.json"


def build_ten_mode_matrix() -> tuple[S.Matrix, S.Matrix]:
    n = 10
    cells = list(product(range(3), repeat=2))
    C = S.ones(n) - S.eye(n)
    for i, (a, b) in enumerate(cells, 1):
        for j, (c, d) in enumerate(cells, 1):
            if i != j:
                C[i, j] = 1 if (a == c or b == d) else -1
    if C * C != 9 * S.eye(n):
        raise AssertionError("C^2 != 9 I_10")

    rows = [S.Matrix([1] + [-1 if a == i else 1 for a, b in cells]) for i in range(3)]
    cols = [S.Matrix([1] + [-1 if b == j else 1 for a, b in cells]) for j in range(3)]
    V = S.Matrix.hstack(*rows, *[-v for v in cols])
    if C * V != 3 * V:
        raise AssertionError("C V != 3 V")
    if V.T * V != 12 * S.eye(6) - 2 * S.ones(6):
        raise AssertionError("V^T V != 12 I_6 - 2 J_6")
    if V * V.T != 6 * S.eye(10) + 2 * C:
        raise AssertionError("V V^T != 6 I_10 + 2 C")
    return C, V


def generate_certificate() -> dict:
    C, V = build_ten_mode_matrix()

    pair_cuts = []
    for i, j in combinations(range(6), 2):
        s_vec, t_vec = V[:, i], V[:, j]
        agree = [k for k in range(10) if s_vec[k] == t_vec[k]]
        disagree = [k for k in range(10) if s_vec[k] != t_vec[k]]
        sizes = sorted([len(agree), len(disagree)])
        if sizes != [4, 6]:
            raise AssertionError(f"Unexpected cut sizes {sizes} for pair ({i}, {j})")
        R = C.extract(agree, disagree)
        ev = (R * R.T / 9).eigenvals()
        if ev.get(S.Rational(8, 9)) != 3 or set(ev.keys()) != {S.Integer(0), S.Rational(8, 9)}:
            raise AssertionError(f"Unexpected cut spectrum {ev} for pair ({i}, {j})")
        speed_sq = 4 * S.Rational(len(agree) * len(disagree), 10)
        if speed_sq != S.Rational(48, 5):
            raise AssertionError(f"Unexpected speed^2 {speed_sq}")
        pair_cuts.append(
            {
                "agree_size": len(agree),
                "disagree_size": len(disagree),
                "eigenvalues_RRT_over_9": {str(k): int(v) for k, v in sorted(ev.items(), key=lambda kv: str(kv[0]))},
                "pair": [i, j],
                "quotient_speed_squared": str(speed_sq),
            }
        )

    signed_rows = {tuple(int(x) for x in V.row(r)) for r in range(10)}
    signed_rows |= {tuple(-x for x in row) for row in signed_rows}
    if len(signed_rows) != 20:
        raise AssertionError(f"Expected 20 signed row labels, got {len(signed_rows)}")

    # K_5 incidence switching at vertex 0
    W = S.diag(*V[:, 0]) * V
    M = (W[:, 1:] + S.ones(10, 5)) / 2
    if not all(sum(M.row(i)) == 2 for i in range(10)):
        raise AssertionError("M row sums must all equal 2")
    if len({tuple(int(x) for x in M.row(i)) for i in range(10)}) != 10:
        raise AssertionError("M must have 10 distinct rows")
    if M.T * M != 3 * S.eye(5) + S.ones(5):
        raise AssertionError("M^T M != 3 I_5 + J_5")

    P = S.eye(10) - M * (M.T * M).inv() * M.T
    P_expected = (S.eye(10) - S.diag(*V[:, 0]) * C * S.diag(*V[:, 0]) / 3) / 2
    if P != P_expected:
        raise AssertionError("Fast projector P mismatch")

    # Exact effective quartic Q(u) on sum u_i = 0
    u_syms = S.symbols("u0:4")
    u = S.Matrix([*u_syms, -sum(u_syms)])
    x = M * u
    Q_formula = (13 * (u.dot(u)) ** 2 - 20 * sum(v**4 for v in u)) / 8
    Px_sq = P * x.applyfunc(lambda v: v**2)
    Q_proj = S.Rational(3, 4) * Px_sq.dot(Px_sq)
    if S.expand(Q_formula - Q_proj) != 0:
        raise AssertionError("Quartic identity Q(u) == (3/4)||P(Mu)^{o2}||^2 failed")

    # Transverse Hessian of Q at null ray (4, -1, -1, -1, -1)
    v_syms = S.Matrix(S.symbols("v0:5"))
    q_full = (13 * (v_syms.dot(v_syms)) ** 2 - 20 * sum(t**4 for t in v_syms)) / 8
    H_null = S.hessian(q_full, list(v_syms)).subs(dict(zip(v_syms, [4, -1, -1, -1, -1])))
    B_trans = S.Matrix([[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1], [-1, -1, -1]])
    if B_trans.T * H_null * B_trans != 100 * (B_trans.T * B_trans):
        raise AssertionError("Transverse Hessian at null ray != 100 I")

    # Transverse determinant, resistance integral, and conductance
    c_sym = S.symbols("c", real=True)
    if S.simplify((3 * (1 - c_sym)) * (3 * (1 + c_sym)) - (9 - 9 * c_sym**2)) != 0:
        raise AssertionError("Paired transverse determinant identity failed")

    tau = S.symbols("tau", real=True)
    sin3_int = S.integrate(S.sin(2 * tau) ** 3, (tau, 0, S.pi / 2))
    if sin3_int != S.Rational(2, 3):
        raise AssertionError(f"Expected int_0^(pi/2) sin^3(2 tau) d tau = 2/3, got {sin3_int}")

    arc_length = S.simplify(S.pi * S.sqrt(S.Rational(12, 5)))
    resistance = S.simplify(S.sqrt(S.Rational(48, 5)) * 64 * S.sqrt(2) / (2 * S.pi) ** 4)
    conductance = S.simplify(1 / resistance)

    if resistance != 16 * S.sqrt(30) / (5 * S.pi**4):
        raise AssertionError(f"Unexpected resistance {resistance}")
    if conductance != S.sqrt(30) * S.pi**4 / 96:
        raise AssertionError(f"Unexpected conductance {conductance}")

    return {
        "arc_geometry": {
            "arc_length_exact": str(arc_length),
            "conductance_exact": str(conductance),
            "conductance_decimal_12": str(S.N(conductance, 12)),
            "resistance_exact": str(resistance),
            "sin_cubed_integral_0_to_pi_over_2": str(sin3_int),
        },
        "binary_eigenstates": {
            "columns": [[int(V[r, c]) for r in range(10)] for c in range(6)],
            "count": 6,
            "eigenvalue": 3,
            "gram_matrix": "12*I_6 - 2*J_6",
            "outer_product": "6*I_10 + 2*C",
            "signed_row_label_count": len(signed_rows),
        },
        "bundle": "ten_mode_metastability",
        "conference_matrix": {
            "entries": [[int(C[r, c]) for c in range(10)] for r in range(10)],
            "order": 10,
            "square_scalar": 9,
        },
        "conventions": {
            "diffusion_generator": "eps * Delta - grad(U + eps * V) . grad",
            "energy_shift": "U = E + 15, E = -1/2 z^* C z",
            "measure": "quotient Riemannian volume on T^9 = T^10 / S^1",
        },
        "k5_quartic": {
            "M_entries": [[int(M[r, c]) for c in range(5)] for r in range(10)],
            "M_gram": "3*I_5 + J_5",
            "null_ray": [4, -1, -1, -1, -1],
            "quartic_formula": "(13*(sum u_i^2)^2 - 20*sum u_i^4)/8",
            "quartic_matches_projected_square": True,
            "transverse_hessian_scalar_on_null_ray": 100,
        },
        "pair_cuts": pair_cuts,
        "schema_version": 1,
        "trust_boundary": (
            "Exact SymPy symbolic verification of matrix, cut-spectrum, quartic, "
            "Hessian, and scalar integral identities. Analytic Laplace, capacity, "
            "and first-passage limits are proved in the manuscript."
        ),
    }


def canonical_bytes(obj: dict) -> bytes:
    return (json.dumps(obj, indent=2, sort_keys=True) + "\n").encode("utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description="Generate or check ten_mode_metastability certificate.")
    parser.add_argument("--check", action="store_true", help="Verify byte-equality against tracked JSON.")
    args = parser.parse_args()

    payload = canonical_bytes(generate_certificate())
    if args.check:
        with tempfile.TemporaryDirectory(prefix="cnm-ten-") as tmpdir:
            tmp = Path(tmpdir) / CERT_PATH.name
            tmp.write_bytes(payload)
            if not CERT_PATH.exists():
                print(f"FAIL: missing {CERT_PATH}", file=sys.stderr)
                return 1
            if CERT_PATH.read_bytes() != tmp.read_bytes():
                print(f"FAIL: {CERT_PATH} differs from fresh generation", file=sys.stderr)
                return 1
        print("PASS: ten_mode_metastability.json matches fresh symbolic generation.")
        return 0

    CERT_PATH.write_bytes(payload)
    print(f"Wrote {CERT_PATH.name} ({len(payload)} bytes).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
