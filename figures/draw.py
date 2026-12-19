"""Generate figures/landscapes.pdf and figures/tube.pdf for conference-noise-metastability."""

from pathlib import Path
import numpy as np
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch

out = Path(__file__).parent
BLUE, OCHRE, INK, MUTED = "#254c87", "#94712b", "#282820", "#514f45"
# Tints on white: 72%, 30% and 12% of MUTED, 12% of OCHRE.
EDGE, FAINT, GRID, PALE_OCHRE = "#828079", "#cbcac7", "#eaeae9", "#f2eee6"
plt.rcParams.update(
    {
        "font.size": 10.5,
        "font.family": "DejaVu Sans",
        "axes.spines.top": False,
        "axes.spines.right": False,
        "pdf.fonttype": 42,
        "axes.edgecolor": INK,
        "axes.labelcolor": INK,
        "text.color": INK,
        "xtick.color": INK,
        "ytick.color": INK,
    }
)


def draw_landscapes() -> None:
    fig, (ax6, ax10) = plt.subplots(1, 2, figsize=(9.2, 4.1), constrained_layout=True)

    # --- Left panel: Order 6 dodecahedron G(10, 2) ---
    ax6.set_aspect("equal")
    ax6.axis("off")
    r_out, r_in = 1.0, 0.56
    ang = np.linspace(0, 2 * np.pi, 10, endpoint=False) + np.pi / 2
    pts_out = np.column_stack([r_out * np.cos(ang), r_out * np.sin(ang)])
    pts_in = np.column_stack([r_in * np.cos(ang), r_in * np.sin(ang)])
    pts = np.vstack([pts_out, pts_in])

    edges = (
        [(i, (i + 1) % 10) for i in range(10)]
        + [(i, i + 10) for i in range(10)]
        + [(i + 10, 10 + (i + 2) % 10) for i in range(10)]
    )
    for u, v in edges:
        ax6.plot(
            [pts[u, 0], pts[v, 0]],
            [pts[u, 1], pts[v, 1]],
            color=EDGE,
            lw=1.35,
            zorder=1,
        )
    ax6.scatter(
        pts[:, 0],
        pts[:, 1],
        s=52,
        facecolor=BLUE,
        edgecolor="white",
        linewidth=0.9,
        zorder=3,
    )
    ax6.set_xlim(-1.28, 1.28)
    ax6.set_ylim(-1.35, 1.28)
    ax6.set_title(
        "Order 6: dodecahedral Morse wells\nEnergy barriers: escape time exponential in $1/\\varepsilon$",
        fontsize=10.2,
        color=INK,
        pad=8,
    )
    ax6.text(
        0.0,
        -1.24,
        r"20 minima ($E=-6$) $\cdot$ 30 index-1 saddles ($\Delta E \approx 0.031$)",
        ha="center",
        va="center",
        fontsize=8.8,
        color=MUTED,
    )

    # --- Right panel: Order 10 doubled K_6 ---
    ax10.set_aspect("equal")
    ax10.axis("off")
    R = 0.92
    ang6 = np.linspace(0, 2 * np.pi, 6, endpoint=False) + np.pi / 2
    verts = np.column_stack([R * np.cos(ang6), R * np.sin(ang6)])

    # Draw 14 background pairs (28 thin light arcs)
    for i in range(6):
        for j in range(i + 1, 6):
            if (i, j) == (0, 1):
                continue
            p, q = verts[i], verts[j]
            for rad in (0.14, -0.14):
                arc = FancyArrowPatch(
                    p,
                    q,
                    connectionstyle=f"arc3,rad={rad}",
                    arrowstyle="-",
                    color=FAINT,
                    lw=0.85,
                    zorder=1,
                )
                ax10.add_patch(arc)

    # Highlight one doubled circle (pair (0, 1)) = 2 flat arcs
    p0, p1 = verts[0], verts[1]
    for rad, col in ((0.22, BLUE), (-0.22, OCHRE)):
        arc = FancyArrowPatch(
            p0,
            p1,
            connectionstyle=f"arc3,rad={rad}",
            arrowstyle="-",
            color=col,
            lw=2.5,
            zorder=2,
        )
        ax10.add_patch(arc)

    # Annotate highlighted doubled pair
    ax10.annotate(
        "1 circle = 2 flat arcs\n($E=-15$ throughout)",
        xy=(-0.62, 0.86),
        xytext=(-1.23, 1.05),
        fontsize=8.4,
        color=BLUE,
        ha="left",
        va="center",
        arrowprops=dict(arrowstyle="->", color=BLUE, lw=1.0),
    )

    # Six prominent junction nodes carrying 1/6 mass each
    ax10.scatter(
        verts[:, 0],
        verts[:, 1],
        s=340,
        facecolor=BLUE,
        edgecolor=INK,
        linewidth=1.8,
        zorder=4,
    )
    for idx, (vx, vy) in enumerate(verts, 1):
        ax10.text(
            vx,
            vy,
            f"$s_{idx}$",
            ha="center",
            va="center",
            fontsize=9.5,
            color="white",
            fontweight="bold",
            zorder=5,
        )

    ax10.set_xlim(-1.28, 1.28)
    ax10.set_ylim(-1.35, 1.28)
    ax10.set_title(
        "Order 10: doubled $K_6$ minimum-energy graph\nNo barrier: escape time of order $\\varepsilon^{-3/2}$",
        fontsize=10.2,
        color=INK,
        pad=8,
    )
    ax10.text(
        0.0,
        -1.24,
        r"6 binary junctions (mass $1/6$ each) $\cdot$ 30 flat arcs ($E=-15$)",
        ha="center",
        va="center",
        fontsize=8.8,
        color=MUTED,
    )

    fig.savefig(out / "landscapes.pdf")
    plt.close(fig)


def draw_tube() -> None:
    t = np.linspace(0.035, np.pi / 2 - 0.035, 600)
    fig, ax = plt.subplots(1, 2, figsize=(8.4, 2.8), constrained_layout=True)
    ax[0].plot(t, 1 / np.sin(2 * t) ** 3, color=BLUE, lw=2.4)
    ax[0].set_yscale("log")
    ax[0].set_ylabel(r"Relative tube mass $\sin^{-3}(2\tau)$")
    ax[0].set_title("Fluctuations favor the junctions", fontsize=11)
    ax[1].plot(t, np.sin(2 * t) ** 3, color=OCHRE, lw=2.4)
    ax[1].fill_between(t, np.sin(2 * t) ** 3, color=PALE_OCHRE)
    ax[1].set_ylabel(r"Relative resistance $\sin^3(2\tau)$")
    ax[1].set_title("Resistance lies along the arc", fontsize=11)
    for a in ax:
        a.set_xlabel(r"Circle coordinate $\tau$")
        a.set_xlim(0, np.pi / 2)
        a.set_xticks([0, np.pi / 4, np.pi / 2], ["0", r"$\pi/4$", r"$\pi/2$"])
        a.grid(color=GRID)
    fig.savefig(out / "tube.pdf")
    plt.close(fig)


if __name__ == "__main__":
    draw_landscapes()
    draw_tube()
