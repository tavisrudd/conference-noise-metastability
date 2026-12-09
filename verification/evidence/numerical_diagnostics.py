#!/usr/bin/env python3
"""Numerical diagnostics, used by no proof, for conference-noise-metastability.

Runs two illustrative numerical experiments (neither is a proof or theorem
dependency):
  1. Randomized quasi-Monte Carlo (Scrambled Sobol) estimate of the singular
     quartic integral K (and derived ratios K/(10g), 12g/K) across 4 fixed seeds.
     Replicate spread is a diagnostic only, not a certified error bound.
  2. 1000-start L-BFGS-B local optimization of the order-10 energy E(theta).
     Exploratory only: cannot rule out nonground local minima.

Usage:
  uv run --frozen python verification/evidence/numerical_diagnostics.py
"""

from __future__ import annotations

import json
from collections import Counter
from itertools import product
from math import cos, pi, sqrt

import numpy as np
from scipy.linalg import null_space
from scipy.optimize import minimize
from scipy.special import ndtri
from scipy.stats import qmc


def build_C10_float() -> np.ndarray:
    n = 10
    cells = list(product(range(3), repeat=2))
    C = np.ones((n, n), dtype=float) - np.eye(n)
    for i, (a, b) in enumerate(cells, 1):
        for j, (c, d) in enumerate(cells, 1):
            if i != j:
                C[i, j] = 1.0 if (a == c or b == d) else -1.0
    return C


def run_qmc_K(seeds: tuple[int, ...] = (11, 19, 29, 37), m_pow: int = 19, cap: float = 0.4) -> dict:
    B = null_space(np.ones((1, 5)))
    A = (5.0 * np.eye(5) - np.ones((5, 5))) / sqrt(20.0)
    analytic_caps = 10.0 * 4.0 * pi * (2.0 / 5.0) * cap
    g = sqrt(30.0) * pi**4 / 96.0
    replicates = []
    for seed in seeds:
        sampler = qmc.Sobol(d=4, scramble=True, seed=seed)
        U = sampler.random_base2(m=m_pow)
        Z = ndtri(np.clip(U, 1e-12, 1.0 - 1e-12))
        X = Z / np.linalg.norm(Z, axis=1, keepdims=True)
        u = X @ B.T
        Q = (13.0 - 20.0 * np.sum(u**4, axis=1)) / 8.0
        dots = np.max(np.abs(u @ A.T), axis=1)
        singular = np.zeros(len(u))
        mask = dots > cos(cap)
        singular[mask] = (2.0 / 5.0) / (1.0 - dots[mask] ** 2)
        I_ang = float(2.0 * pi**2 * np.mean(1.0 / Q - singular) + analytic_caps)
        K = 9.0 * (pi / 3.0) ** 2.5 * I_ang / 4.0
        replicates.append(
            {
                "K": round(K, 6),
                "K_over_10g": round(K / (10.0 * g), 6),
                "angular_integral": round(I_ang, 6),
                "seed": seed,
                "twelve_g_over_K": round(12.0 * g / K, 6),
            }
        )
    return {
        "cap_radius": cap,
        "used_by_proofs": False,
        "method": f"Scrambled Sobol QMC with singularity subtraction on 10 caps, 2^{m_pow} samples/seed",
        "replicates": replicates,
        "role": "illustrative diagnostic only; no certified error bound",
    }


def run_order10_search(n_starts: int = 1000, seed: int = 0) -> dict:
    C = build_C10_float()
    rng = np.random.default_rng(seed)

    def energy_and_grad(theta: np.ndarray) -> tuple[float, np.ndarray]:
        th = np.concatenate(([0.0], theta))
        z = np.exp(1j * th)
        Cz = C @ z
        E = -0.5 * float(np.real(np.vdot(z, Cz)))
        grad = -np.imag(np.conj(z) * Cz)[1:]
        return E, grad

    energies = []
    grad_norms = []
    successes = 0
    for _ in range(n_starts):
        x0 = rng.uniform(0.0, 2.0 * pi, size=9)
        res = minimize(energy_and_grad, x0, jac=True, method="L-BFGS-B", options={"ftol": 1e-15, "gtol": 1e-12})
        energies.append(float(res.fun))
        grad_norms.append(float(np.linalg.norm(res.jac)))
        if res.success:
            successes += 1

    rounded = Counter(round(e, 6) for e in energies)
    return {
        "energy_counts_rounded_6": {str(k): int(v) for k, v in sorted(rounded.items())},
        "used_by_proofs": False,
        "max_abs_deviation_from_minus_15": max(abs(e + 15.0) for e in energies),
        "max_grad_norm": max(grad_norms),
        "n_starts": n_starts,
        "role": "exploratory local optimization only; cannot exclude nonground minima",
        "seed": seed,
        "successful_optimizations": successes,
    }


def main() -> int:
    result = {
        "bundle": "numerical_diagnostics",
        "used_by_proofs": False,
        "order10_local_search": run_order10_search(),
        "qmc_K_estimate": run_qmc_K(),
    }
    print(json.dumps(result, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
