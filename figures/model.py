"""Generate figures/model.pdf for conference-noise-metastability.

Panels (a)-(c): one hop along a ground-state arc, z(tau) = s_a cos(tau) + i s_b sin(tau) with
s_a = r_1 (row 1 reversed) and s_b = r_2 (row 2 reversed), drawn as phasors on the 3x3 grid
plus the apex, with the common phase removed (apex at angle 0).
Panel (d): schematic of selection by volume (not a literal phase-space section).
"""

from pathlib import Path

import numpy as np
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyArrowPatch, PathPatch
from matplotlib.path import Path as MPath

out = Path(__file__).parent
BLUE, RED, OCHRE, INK = "#254c87", "#ad3d28", "#94712b", "#282820"
GRID, PALE = "#d0cfcd", "#e9edf3"  # tints on white: 27% of 514f45, 10% of BLUE
plt.rcParams.update({"font.size": 9.5, "font.family": "DejaVu Sans", "pdf.fonttype": 42, "text.color": INK})


def row_state(i: int) -> dict:
    """Binary state r_i: -1 on row i of the grid, +1 elsewhere (apex included)."""
    s = {"apex": 1.0}
    for r in range(3):
        for c in range(3):
            s[(r, c)] = -1.0 if r == i else 1.0
    return s


def arc_point(sa: dict, sb: dict, tau: float) -> dict:
    z = {k: sa[k] * np.cos(tau) + 1j * sb[k] * np.sin(tau) for k in sa}
    ref = z["apex"] / abs(z["apex"])  # remove the common phase
    return {k: v / ref for k, v in z.items()}


def colour(k, tau_is_mid: bool) -> str:
    if k == "apex" or k[0] == 2:
        return BLUE  # the four oscillators on which s_a and s_b agree
    if k[0] == 0:
        return RED
    return OCHRE


def draw_state(ax, z: dict, title: str) -> None:
    ax.set_aspect("equal")
    ax.axis("off")
    pos = {(r, c): (c, 2 - r) for r in range(3) for c in range(3)}
    pos["apex"] = (1, 3.35)
    for r in range(3):
        ax.plot([0, 2], [2 - r, 2 - r], color=GRID, lw=1.0, zorder=0)
        ax.plot([r, r], [0, 2], color=GRID, lw=1.0, zorder=0)
    for k, (x, y) in pos.items():
        col = colour(k, True)
        ax.add_patch(Circle((x, y), 0.33, facecolor="white", edgecolor=col, lw=1.4, zorder=1))
        w = z[k] / abs(z[k])
        ax.add_patch(
            FancyArrowPatch(
                (x - 0.22 * w.real, y - 0.22 * w.imag),
                (x + 0.24 * w.real, y + 0.24 * w.imag),
                arrowstyle="-|>", mutation_scale=9, color=col, lw=1.5, zorder=2,
            )
        )
    ax.set_xlim(-0.5, 2.5)
    ax.set_ylim(-0.55, 3.8)
    ax.set_title(title, fontsize=9.5, loc="center")


def draw_volume(ax) -> None:
    ax.set_aspect("equal")
    ax.axis("off")
    R, cx, h = 0.75, 1.6, 0.14
    t = np.linspace(0, 2 * np.pi, 800)
    for sgn in (-1, 1):
        x, y = sgn * cx + R * np.cos(t), R * np.sin(t)
        ax.fill(x, y, color=PALE, zorder=0, lw=0)
        keep = ~((np.abs(y) < h) & (sgn * x < 0))  # leave the mouth of the arc open
        xs, ys = np.where(keep, x, np.nan), np.where(keep, y, np.nan)
        ax.plot(xs, ys, color=BLUE, lw=1.3, zorder=1)
    x0 = cx - np.sqrt(R**2 - h**2)
    ax.fill_between([-x0, x0], [-h, -h], [h, h], color=PALE, lw=0, zorder=0)
    ax.plot([-x0, x0], [h, h], color=BLUE, lw=1.3)
    ax.plot([-x0, x0], [-h, -h], color=BLUE, lw=1.3)
    ax.plot([-cx, cx], [0, 0], color=BLUE, lw=1.0, ls=(0, (3, 2)))
    for x in (-cx, cx):
        ax.plot(x, 0, "o", color=BLUE, ms=5)
        ax.text(x, 0.9, "binary state", ha="center", fontsize=8.5, color=INK)
        ax.text(x, -1.02, r"weight $\asymp\varepsilon^{7/2}$", ha="center", fontsize=8.5, color=INK)
    ax.text(0, 0.3, "arc", ha="center", fontsize=8.5, color=INK)
    ax.text(0, -0.42, r"conductance $\asymp\varepsilon^{5}$", ha="center", fontsize=8.5, color=INK)
    ax.text(0, -1.42, r"waiting time $\asymp\varepsilon^{7/2}/\varepsilon^{5}=\varepsilon^{-3/2}$", ha="center", fontsize=9, color=INK)
    ax.set_xlim(-2.5, 2.5)
    ax.set_ylim(-1.6, 1.25)
    ax.set_title("(d) selection by volume (schematic)", fontsize=9.5, loc="center")


def main() -> None:
    sa, sb = row_state(0), row_state(1)
    fig = plt.figure(figsize=(9.4, 3.0), constrained_layout=True)
    gs = fig.add_gridspec(1, 4, width_ratios=[1, 1, 1, 1.9])
    titles = [r"(a) $\tau=0$: row 1 reversed", r"(b) $\tau=\pi/4$: mid-arc", r"(c) $\tau=\pi/2$: row 2 reversed"]
    for k, (tau, title) in enumerate(zip([0.0, np.pi / 4, np.pi / 2], titles)):
        draw_state(fig.add_subplot(gs[0, k]), arc_point(sa, sb, tau), title)
    draw_volume(fig.add_subplot(gs[0, 3]))
    fig.savefig(out / "model.pdf")
    plt.close(fig)
    # the three phasor panels alone, for the visual companion
    fig = plt.figure(figsize=(5.6, 2.55), constrained_layout=True)
    fig.get_layout_engine().set(h_pad=0.01, w_pad=0.01)
    gs = fig.add_gridspec(1, 3)
    for k, (tau, title) in enumerate(zip([0.0, np.pi / 4, np.pi / 2], titles)):
        draw_state(fig.add_subplot(gs[0, k]), arc_point(sa, sb, tau), title)
    fig.savefig(out / "model-hop.pdf")
    plt.close(fig)


if __name__ == "__main__":
    main()
