"""Summarize the switching simulation and draw the illustrative figure.

Usage: python figure.py <data-dir> <out.pdf> <summary.json>
<data-dir> holds eps-*.json and trace/eps-0.0025-replica0.tsv.
No theorem of conference-noise-metastability uses anything here.
"""

import json
import math
import sys
from pathlib import Path

import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

# Numerical orientation constants from the paper (not certified): K/(10g) and 12g/K.
K_OVER_10G = 2.211
RATE = 0.543  # 12 g / K
CROSS_PRED = math.log(2) / RATE  # agreement 1/6 + (5/6) e^{-RATE u} = 7/12
K_QMC = 122.88  # numerical value of the vertex-mass constant K (not certified)


def outside_constant() -> float:
    """Leading-order constant c in P(outside every core) = c eps^{1/2} (1 + o(1)).

    On an arc tau -> s_a cos(tau) + i s_b sin(tau) the overlap with s_a is
    (cos^2 tau + sin^2(tau)/25)^{1/2}, so the core m > 0.95 ends at tau_0.
    Thirty arcs of transverse volume w(tau) = (2 pi)^4 / (96 sqrt2 sin^3 2tau),
    speed v = sqrt(48/5), against six vertex masses K: c = (5 v / K) int w dtau.
    """
    tau0 = math.acos(math.sqrt((0.95**2 - 1 / 25) / (1 - 1 / 25)))
    n = 200_000
    t = tau0 + (np.arange(n) + 0.5) * (math.pi / 2 - 2 * tau0) / n
    integral = float(np.sum(np.sin(2 * t) ** -3.0)) * (math.pi / 2 - 2 * tau0) / n
    v = math.sqrt(48 / 5)
    return 5 * v / K_QMC * (2 * math.pi) ** 4 / (96 * math.sqrt(2)) * integral


def crossing(curve):
    """First u where the conditioned agreement falls to 7/12 (linear interpolation)."""
    target = 7 / 12
    for (u0, _, a0, *_), (u1, _, a1, *_) in zip(curve, curve[1:]):
        if a0 >= target > a1:
            return u0 + (a0 - target) * (u1 - u0) / (a0 - a1)
    return float("nan")


def main() -> None:
    data, out_pdf, out_json = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
    runs = []
    for p in sorted(data.glob("eps-*.json"), key=lambda p: -float(p.stem[4:])):
        r = json.loads(p.read_text())
        a1 = next(a for u, _, a, *_ in r["agreement"] if abs(u - 1.0) < 1e-9)
        runs.append(
            {
                "eps": r["eps"],
                "hops": r["hops"],
                "mean_residence_u": r["mean_residence_u"],
                "mean_residence_u_se": r["mean_residence_u_se"],
                "outside_fraction": r["outside_fraction"],
                "outside_fraction_se": r["outside_fraction_se"],
                "crossing_7_12": round(crossing(r["agreement"]), 4),
                "conditioned_agreement_u1": a1,
                "agreement": r["agreement"],
            }
        )
    c_out = outside_constant()
    summary = {
        "used_by_proofs": False,
        "predicted_outside_constant_c": round(c_out, 4),
        "predicted_residence_K_over_10g": K_OVER_10G,
        "predicted_crossing_Kln2_over_12g": round(CROSS_PRED, 4),
        "predicted_agreement_u1": 1 / 6 + 5 / 6 * math.exp(-RATE),
        "runs": [{k: v for k, v in r.items() if k != "agreement"} for r in runs],
    }
    out_json.write_text(json.dumps(summary, indent=1) + "\n")

    plt.rcParams.update(
        {
            "font.size": 9,
            "font.family": "DejaVu Sans",
            "axes.spines.top": False,
            "axes.spines.right": False,
            "pdf.fonttype": 42,
        }
    )
    fig, (ax_t, ax_a, ax_r) = plt.subplots(
        1, 3, figsize=(9.2, 2.9), constrained_layout=True, gridspec_kw={"width_ratios": [1.25, 1, 1]}
    )
    ink = "#1f2a36"

    # (a) valley-index trace at eps = 0.0025: nearest valley, grey when outside the cores
    tr = np.loadtxt(data / "trace" / "eps-0.0025-replica0.tsv")
    u, idx, m = tr[:, 0], tr[:, 1], tr[:, 2]
    core = m > 0.95
    ax_t.scatter(u[core], idx[core], s=2.0, color=ink, lw=0, label="in an overlap set ($m>0.95$)")
    ax_t.scatter(u[~core], idx[~core], s=2.0, color="#b8c0c8", lw=0, label="outside")
    ax_t.set_yticks(range(1, 7))
    ax_t.set_ylim(0.5, 7.4)
    ax_t.set_xlim(0, u.max())
    ax_t.set_xlabel(r"rescaled time $u=\varepsilon^{3/2}t$")
    ax_t.set_ylabel("nearest valley")
    ax_t.set_title(r"(a) one trajectory, $\varepsilon=2.5\times10^{-3}$", fontsize=9, loc="left")
    ax_t.legend(loc="upper center", ncol=2, fontsize=7, frameon=False, markerscale=3, handletextpad=0.2)

    # (b) conditioned agreement against the chain curve; inset: agreement minus the chain limit
    shown = [r for r in runs if r["eps"] in (0.01, 0.0025, 0.000625, 0.0003125)]
    blues = ["#9ec5e8", "#5b9bd5", "#2e6aa8", "#0b3a6e"]
    styles = [":", "-.", "--", "-"]
    markers = ["^", "s", "D", "o"]
    uu = np.linspace(0, 6, 200)
    ax_a.plot(uu, 1 / 6 + 5 / 6 * np.exp(-RATE * uu), color="#c0392b", lw=1.6, label="chain limit", zorder=3)
    ax_a.axhline(1 / 6, color="#c0392b", lw=0.8, ls=(0, (2, 2)))
    ax_in = ax_a.inset_axes([0.42, 0.42, 0.55, 0.42])
    ax_in.axhline(0, color="#c0392b", lw=1.0)
    for r, c, ls, mk in zip(shown, blues, styles, markers):
        ag = np.array(r["agreement"])
        ax_a.plot(
            ag[:, 0], ag[:, 2], color=c, ls="none", marker=mk, ms=2.6, markevery=3,
            label=rf"$\varepsilon={r['eps']:g}$",
        )
        diff = ag[:, 2] - (1 / 6 + 5 / 6 * np.exp(-RATE * ag[:, 0]))
        # band: +-2 standard errors across replicas
        ax_in.fill_between(ag[:, 0], diff - 2 * ag[:, 3], diff + 2 * ag[:, 3], color=c, alpha=0.25, lw=0)
        ax_in.plot(ag[:, 0], diff, color=c, ls=ls, lw=1.0)
    ax_a.set_xlim(0, 6)
    ax_a.set_ylim(0, 1.02)
    ax_a.set_xlabel(r"lag $u$")
    ax_a.set_ylabel("conditioned agreement")
    ax_a.set_title("(b) agreement against the chain", fontsize=9, loc="left")
    ax_a.legend(fontsize=6, frameon=False, loc="lower left")
    ax_in.set_xlim(0, 6)
    ax_in.tick_params(labelsize=6)
    ax_in.set_title("minus chain limit", fontsize=6.5)

    # (c) fraction of samples outside every core versus c eps^{1/2}
    eps = np.array([r["eps"] for r in runs])
    out = np.array([r["outside_fraction"] for r in runs])
    out_se = np.array([r["outside_fraction_se"] for r in runs])
    ee = np.geomspace(eps.min() / 1.3, eps.max() * 1.3, 50)
    ax_r.plot(ee, c_out * np.sqrt(ee), color="#c0392b", lw=1.4, label=rf"$c\,\varepsilon^{{1/2}}$, $c\approx{c_out:.2f}$")
    ax_r.errorbar(eps, out, yerr=2 * out_se, fmt="o", ms=4, color=ink, capsize=2, lw=1, label=r"simulation ($\pm2$ s.e.)")
    ax_r.set_xscale("log")
    ax_r.set_yscale("log")
    ax_r.set_xlabel(r"$\varepsilon$")
    ax_r.set_ylabel("fraction outside every overlap set")
    ax_r.set_title("(c) mass outside the overlap sets", fontsize=9, loc="left")
    ax_r.legend(fontsize=7, frameon=False, loc="upper left")
    fig.savefig(out_pdf)


if __name__ == "__main__":
    main()
