"""Generate figures/quartic.pdf for conference-noise-metastability.

(a) Exact two-dimensional slice of the junction quartic: with x = M u, a along the null
    direction u = (4,-1,-1,-1,-1) and b along u = (0,1,-1,0,0), both of unit length in the
    x-metric |x|^2 = 3|u|^2, the quartic is q(a, b) = (5/18) a^2 b^2 + (1/24) b^4.
    The region q <= 1 is drawn from this formula.
(b) Schematic horn in the rescaled soft space: transverse width proportional to 1/r.
"""

from pathlib import Path

import numpy as np
import matplotlib.pyplot as plt

out = Path(__file__).parent
BLUE, OCHRE, INK = "#254c87", "#94712b", "#282820"
PALE, GREY = "#e9edf3", "#8e8d86"  # tints on white: 10% of BLUE, 65% of 514f45
plt.rcParams.update({"font.size": 9.5, "font.family": "DejaVu Sans", "pdf.fonttype": 42, "text.color": INK})


def slice_boundary(a: np.ndarray) -> np.ndarray:
    """Positive root b(a) of (5/18) a^2 b^2 + (1/24) b^4 = 1."""
    A = 5 / 18 * a**2
    t = (-A + np.sqrt(A**2 + 4 / 24)) / (2 / 24)  # t = b^2
    return np.sqrt(t)


def main() -> None:
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(9.2, 3.2), constrained_layout=True,
                                 gridspec_kw={"width_ratios": [1, 1]})
    # (a) exact slice
    a = np.linspace(-6, 6, 1200)
    b = slice_boundary(a)
    ax.fill_between(a, -b, b, color=PALE, lw=0)
    ax.plot(a, b, color=BLUE, lw=1.6)
    ax.plot(a, -b, color=BLUE, lw=1.6)
    ax.axhline(0, color=GREY, lw=0.8)
    ax.plot([0, 0], [-2.4, 2.6], color=GREY, lw=0.8)
    ax.text(6.15, -0.08, r"$a$", ha="left", va="top", color=INK)
    ax.text(0.12, 2.55, r"$b$", ha="left", va="top", color=INK)
    ax.annotate(r"$q\leq1$", xy=(1.3, 0.75), xytext=(2.6, 1.9), color=INK,
                arrowprops=dict(arrowstyle="-", color=GREY, lw=0.8))
    ax.text(0, -3.35, r"$q(a,b)=\frac{5}{18}a^2b^2+\frac{1}{24}b^4$", ha="center", color=INK, fontsize=10.5)
    ax.set_xlim(-6.2, 6.7)
    ax.set_ylim(-3.7, 2.7)
    ax.set_aspect("equal")
    ax.axis("off")
    ax.set_title("(a) exact slice: infinite area in two dimensions", fontsize=9.5)
    # (b) schematic horn
    r = np.linspace(1.0, 6.0, 400)
    w = 1.2 / r
    bx.fill_between(r, -w, w, color=PALE, lw=0)
    bx.plot(r, w, color=BLUE, lw=1.6)
    bx.plot(r, -w, color=BLUE, lw=1.6)
    bx.plot([1, 1], [-1.2, 1.2], color=BLUE, lw=1.6)
    bx.axhline(0, color=GREY, lw=0.8, ls=(0, (4, 3)))
    for x0, lab in ((1.8, r"$r$"), (3.6, r"$2r$")):
        h = 1.2 / x0
        bx.plot([x0, x0], [-h, h], color=OCHRE, lw=2.0)
        bx.plot([x0 - 0.09, x0 + 0.09], [h, h], color=OCHRE, lw=2.0)
        bx.plot([x0 - 0.09, x0 + 0.09], [-h, -h], color=OCHRE, lw=2.0)
        bx.text(x0, -1.05, lab, ha="center", color=INK)
    bx.text(1.95, 0.85, r"width $\asymp 1/r$", color=INK, fontsize=9)
    bx.text(3.75, 0.48, r"width $\asymp 1/(2r)$", color=INK, fontsize=9)
    bx.text(3.5, -1.65, r"three widths: cross-section $\asymp r^{-3}$,  $\int_1^\infty r^{-3}\,dr<\infty$",
            ha="center", color=INK, fontsize=9.5)
    bx.set_xlim(0.8, 6.2)
    bx.set_ylim(-1.9, 1.5)
    bx.axis("off")
    bx.set_title("(b) four dimensions: the horns have finite volume (schematic)", fontsize=9.5)
    fig.savefig(out / "quartic.pdf")
    plt.close(fig)


if __name__ == "__main__":
    main()
