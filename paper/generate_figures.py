#!/usr/bin/env python3
"""Generate the three publication-grade vector PDF mathematical figures for the paper."""

import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap, BoundaryNorm
import matplotlib.patches as mpatches
import numpy as np


def load_M51(path: str) -> np.ndarray:
    with open(path, "r", encoding="ascii") as f:
        rows = [line.strip() for line in f if line.strip()]
    return np.array([[1 if c == "+" else -1 for c in r] for r in rows], dtype=int)


def configure_style() -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.serif": ["Computer Modern Roman", "STIXGeneral", "DejaVu Serif"],
        "mathtext.fontset": "stix",
        "font.size": 9.5,
        "axes.titlesize": 10.2,
        "axes.labelsize": 9.5,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "legend.fontsize": 8.2,
        "axes.linewidth": 0.8,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })


def make_fig1(M: np.ndarray, out_path: str) -> None:
    """Fig 1: M_51 +/-1 sign matrix, reordered Ehlich Gram M M^T, and column Gram M^T M."""
    fig, axes = plt.subplots(1, 3, figsize=(11.4, 3.85), gridspec_kw={"wspace": 0.28})

    # Panel (a): M_51 sign matrix with Z_3 x Z_5 orbit dividers
    ax = axes[0]
    cmap_pm1 = ListedColormap(["#1f3c6d", "#f4d35e"])
    ax.imshow(M, cmap=cmap_pm1, vmin=-1, vmax=1, interpolation="nearest", aspect="equal")
    for b in [15, 30, 45, 46]:
        ax.axhline(b - 0.5, color="#c1121f", lw=0.9, ls="--", alpha=0.85)
        ax.axvline(b - 0.5, color="#c1121f", lw=0.9, ls="--", alpha=0.85)
    for b in [5, 10, 20, 25, 35, 40]:
        ax.axhline(b - 0.5, color="#ffffff", lw=0.45, ls=":", alpha=0.6)
        ax.axvline(b - 0.5, color="#ffffff", lw=0.45, ls=":", alpha=0.6)
    ax.set_title(r"(a) Witness $M_{51} \in \{-1,+1\}^{51 \times 51}$", pad=7)
    ax.set_xlabel("Column index (orbits 15, 15, 15, 1, 5)")
    ax.set_ylabel("Row index")
    ax.set_xticks([0, 15, 30, 45, 50])
    ax.set_yticks([0, 15, 30, 45, 50])

    # Panel (b): Reordered row Gram matrix P (M M^T) P^T = G_Ehlich([15,15,15,6])
    ax = axes[1]
    order = (
        list(range(0, 5)) + list(range(15, 20)) + list(range(30, 35))
        + list(range(5, 10)) + list(range(20, 25)) + list(range(35, 40))
        + list(range(10, 15)) + list(range(25, 30)) + list(range(40, 45))
        + list(range(45, 51))
    )
    G_row = M @ M.T
    G_row_blk = G_row[np.ix_(order, order)]
    # Categorical map for {-3, -1, +1, +3, 51}
    cmap_g = ListedColormap(["#1b4965", "#c9d6df", "#89c2d9", "#e07a5f", "#14213d"])
    bounds = [-4, -2, 0, 2, 10, 60]
    norm_g = BoundaryNorm(bounds, cmap_g.N)
    ax.imshow(G_row_blk, cmap=cmap_g, norm=norm_g, interpolation="nearest", aspect="equal")
    for b in [15, 30, 45]:
        ax.axhline(b - 0.5, color="#222222", lw=0.85)
        ax.axvline(b - 0.5, color="#222222", lw=0.85)
    ax.set_title(r"(b) $P M_{51} M_{51}^T P^T = G_{\mathrm{Ehlich}}([15,15,15,6])$", pad=7)
    ax.set_xlabel("Ehlich-ordered row index")
    ax.set_ylabel("Ehlich-ordered row index")
    ax.set_xticks([0, 15, 30, 45, 50])
    ax.set_yticks([0, 15, 30, 45, 50])

    # Panel (c): Column Gram matrix M^T M (non-self-dual)
    ax = axes[2]
    G_col = M.T @ M
    ax.imshow(G_col, cmap=cmap_g, norm=norm_g, interpolation="nearest", aspect="equal")
    for b in [15, 30, 45]:
        ax.axhline(b - 0.5, color="#222222", lw=0.7, ls="--", alpha=0.8)
        ax.axvline(b - 0.5, color="#222222", lw=0.7, ls="--", alpha=0.8)
    ax.set_title(r"(c) Column Gram $M_{51}^T M_{51} \neq M_{51} M_{51}^T$", pad=7)
    ax.set_xlabel("Column index (natural order)")
    ax.set_ylabel("Column index")
    ax.set_xticks([0, 15, 30, 45, 50])
    ax.set_yticks([0, 15, 30, 45, 50])

    # Shared legends across bottom: panel (a) +/-1 entries and panels (b)-(c) Gram entries
    handles_all = [
        mpatches.Patch(color="#f4d35e", label=r"$M_{51}$: $+1$"),
        mpatches.Patch(color="#1f3c6d", label=r"$M_{51}$: $-1$"),
        mpatches.Patch(color="#1b4965", label=r"Gram $-3$ (310 in $M^T M$)"),
        mpatches.Patch(color="#c9d6df", label=r"Gram $-1$"),
        mpatches.Patch(color="#89c2d9", label=r"Gram $+1$ (930 in $M^T M$)"),
        mpatches.Patch(color="#e07a5f", label=r"Gram $+3$"),
        mpatches.Patch(color="#14213d", label=r"Gram $+51$ (diag)"),
    ]
    fig.legend(
        handles=handles_all, loc="lower center", ncol=4, frameon=True,
        framealpha=0.95, bbox_to_anchor=(0.52, -0.05), fontsize=7.9, handlelength=1.05
    )
    fig.subplots_adjust(left=0.055, right=0.985, top=0.90, bottom=0.25)
    fig.savefig(out_path, format="pdf", bbox_inches="tight", pad_inches=0.08)
    plt.close(fig)


def make_fig2(out_path: str) -> None:
    """Fig 2: Order n = 51 determinant comparison vs prior witnesses and Ehlich ceilings."""
    fig, ax = plt.subplots(figsize=(8.4, 4.1))

    labels = [
        "Orrick (2019)\nType 0 bordered\n2-circulant",
        "Butbaia\u2013Gukov et al.\n(Oct 2026, RL)\nType 2 bordered",
        "This Work ($M_{51}$)\n4-block Ehlich\n$[15,15,15,6]$",
        "kgrey (Nov 22, 2026)\nEinsteinArena #3075\n$3\\times 17$ circulants",
        "4-block Ehlich\noptimal partition\n$[13,13,13,12]$",
        "Ehlich bound\n($s=6$ global max)\n$[9,9,9,8,8,8]$",
    ]
    ratios = [0.851139, 0.877569, 0.953675, 0.961673, 0.966318, 1.000000]
    d_labels = [
        r"$1.7241 \times 10^{28}$",
        r"$1.7776 \times 10^{28}$",
        r"$1.9318 \times 10^{28}$",
        r"$1.9480 \times 10^{28}$",
        r"$1.9574 \times 10^{28}$",
        r"$2.0256 \times 10^{28}$",
    ]
    colors = ["#6c757d", "#3a86ff", "#c1121f", "#2a9d8f", "#adb5bd", "#343a40"]
    hatches = ["", "", "", "", "//", ".."]

    x = np.arange(len(labels))
    bars = ax.bar(x, ratios, width=0.58, color=colors, edgecolor="#111111", linewidth=0.8)
    for bar, h in zip(bars, hatches):
        if h:
            bar.set_hatch(h)
            bar.set_alpha(0.72)

    # 95% threshold line
    ax.axhline(0.95, color="#c1121f", ls="--", lw=1.0, alpha=0.8)
    ax.text(0.02, 0.9535, r"95% Ehlich threshold ($R_E = 0.95$)", color="#c1121f",
            fontsize=8.0, style="italic", ha="left", va="bottom")

    for i, (r, dl) in enumerate(zip(ratios, d_labels)):
        weight = "bold" if i in (2, 3) else "normal"
        col = "#9b0e18" if i == 2 else ("#1d6f65" if i == 3 else "#111111")
        ax.text(x[i], r + 0.0055, f"$R_E = {r:.4f}$\n{dl}", ha="center", va="bottom",
                fontsize=7.6, fontweight=weight, color=col)

    # Callout bracket / arrow from Caltech to This Work
    ax.annotate(
        r"$+8.67\%$ vs. Caltech" + "\n" + r"($-0.83\%$ vs. kgrey)",
        xy=(1.74, 0.945), xytext=(0.86, 0.996),
        ha="center", va="center", fontsize=8.0, fontweight="bold", color="#9b0e18",
        bbox=dict(boxstyle="round,pad=0.30", fc="#fff3f3", ec="#c1121f", lw=0.85),
        arrowprops=dict(arrowstyle="->", color="#c1121f", lw=1.15, connectionstyle="arc3,rad=-0.10"),
    )

    ax.set_ylim(0.80, 1.048)
    ax.set_ylabel(r"Ehlich Ratio $R_E = D / E_{51}$")
    ax.set_title(r"Order $n = 51$ Maximal Determinant Witnesses and Theoretical Ceilings", pad=8)
    ax.set_xticks(x)
    ax.set_xticklabels(labels, fontsize=7.9)
    ax.grid(axis="y", ls=":", lw=0.6, alpha=0.65)
    ax.set_axisbelow(True)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    fig.tight_layout()
    fig.savefig(out_path, format="pdf", bbox_inches="tight", pad_inches=0.08)
    plt.close(fig)


def make_fig3(out_path: str) -> None:
    """Fig 3: Ehlich ratio landscape across n = 3 (mod 4), 47 <= n <= 119."""
    fig, ax = plt.subplots(figsize=(8.6, 4.15))

    # Bordered 2-circulant & benchmark records
    orrick_2c = [
        (51, 0.851139), (55, 0.859320), (67, 0.863532), (71, 0.880425),
        (75, 0.861319), (79, 0.859050), (83, 0.856072), (87, 0.852678),
        (91, 0.850062), (95, 0.844737), (99, 0.849602),
    ]
    caltech_2c = [
        (51, 0.877569), (103, 0.843316), (107, 0.844532),
        (111, 0.846933), (115, 0.848842), (119, 0.850263),
    ]
    high_records = [
        (47, 0.923897),   # Orrick OSDS Z_2^2 x Z_11
        (59, 0.965304),   # Tamura Frobenius [14,14,14,17]
        (63, 1.000000),   # Exact Ehlich 7-block [9^7]
    ]
    open_frob = [
        (71, 0.950211, r"$[14^3,29]$"),
        (87, 0.965582, r"$[21,22^3]$"),
        (107, 0.982661, r"$[13,16,26^3]$"),
    ]

    # Plot bordered 2-circulant band
    ax.axhspan(0.840, 0.885, color="#e9ecef", alpha=0.7, zorder=0,
               label="Bordered 2-circulant PAF-saturated regime")

    # Connect prior 2-circulant records
    ox, oy = zip(*orrick_2c)
    cx, cy = zip(*caltech_2c)
    ax.scatter(ox, oy, s=38, marker="o", color="#495057", zorder=3,
               label="Orrick (2019) 2-circulant records")
    ax.scatter(cx, cy, s=44, marker="s", color="#3a86ff", zorder=4,
               label="Butbaia\u2013Gukov et al. (Oct 2026) 2-circulant records")

    # Known non-2-circulant landmarks (including kgrey Nov 22 at n=51)
    hx, hy = zip(*high_records)
    ax.scatter(hx, hy, s=56, marker="D", color="#2a9d8f", edgecolor="#111111", lw=0.7, zorder=5,
               label="Prior Ehlich / conference landmarks ($n=47,59,63$)")
    ax.scatter([51], [0.961673], s=56, marker="P", color="#2a9d8f", edgecolor="#111111", lw=0.7, zorder=6,
               label=r"kgrey (Nov 22, 2026): $n=51$ $3\times 17$ circulants ($R_E=0.9617$)")

    # Open Frobenius targets
    fx = [t[0] for t in open_frob]
    fy = [t[1] for t in open_frob]
    ax.scatter(fx, fy, s=72, marker="^", facecolor="#ffffff", edgecolor="#e76f51", lw=1.3, zorder=5,
               label=r"Open algebraically feasible $g=3$ Frobenius targets")
    offsets = [(0, -14, "top"), (0, 9, "bottom"), (0, -14, "top")]
    for (xn, yn, lbl), (dx, dy, va) in zip(open_frob, offsets):
        ax.annotate(lbl, (xn, yn), xytext=(dx, dy), textcoords="offset points",
                    ha="center", va=va, fontsize=7.8, color="#b84327")

    # Lean-certified Ehlich witness at n = 51
    ax.scatter([51], [0.953675], s=140, marker="*", color="#c1121f",
               edgecolor="#111111", lw=0.7, zorder=7,
               label=r"This work: $n=51$ Ehlich $[15,15,15,6]$ ($R_E=0.9537$, Lean 4)")

    # Vertical jump arrow at n = 51
    ax.annotate(
        "", xy=(51, 0.9485), xytext=(51, 0.8825),
        arrowprops=dict(arrowstyle="->", color="#c1121f", lw=1.6),
        zorder=6,
    )
    ax.text(52.3, 0.916, r"$+8.67\%$", color="#9b0e18", fontsize=8.4,
            fontweight="bold", va="center", ha="left")

    # Direct labels for n=47, 59, 63
    ax.annotate("47 (Orrick)", (47, 0.923897), xytext=(3, 7), textcoords="offset points",
                fontsize=7.6, color="#1d6f65")
    ax.annotate("59 (Tamura)", (59, 0.965304), xytext=(-3, 7), textcoords="offset points",
                ha="center", fontsize=7.6, color="#1d6f65")
    ax.annotate("63 (Ehlich)", (63, 1.000000), xytext=(5, -3), textcoords="offset points",
                ha="left", va="center", fontsize=7.6, color="#1d6f65")

    ax.axhline(1.0, color="#222222", ls="-", lw=0.7, alpha=0.5)
    ax.axhline(0.95, color="#c1121f", ls="--", lw=0.8, alpha=0.55)

    ax.set_xlim(44, 122)
    ax.set_ylim(0.832, 1.022)
    ax.set_xticks(list(range(47, 120, 4)))
    ax.set_xlabel(r"Matrix order $n \equiv 3\ (\mathrm{mod}\ 4)$")
    ax.set_ylabel(r"Ehlich Ratio $R_E = D / E_n$")
    ax.set_title(r"Ehlich Ratio Landscape for $n \equiv 3\ (\mathrm{mod}\ 4)$ ($47 \leq n \leq 119$)", pad=8)
    ax.grid(True, ls=":", lw=0.55, alpha=0.65)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.16), ncol=2, frameon=True,
              framealpha=0.96, fontsize=7.9, borderpad=0.45, columnspacing=1.2)

    fig.tight_layout()
    fig.savefig(out_path, format="pdf", bbox_inches="tight", pad_inches=0.08)
    plt.close(fig)


def main() -> None:
    configure_style()
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    M = load_M51(os.path.join(root, "witnesses", "M_51.txt"))
    fdir = os.path.join(root, "paper", "figures")
    os.makedirs(fdir, exist_ok=True)
    make_fig1(M, os.path.join(fdir, "fig1_matrix_gram_structure.pdf"))
    make_fig2(os.path.join(fdir, "fig2_n51_record_progression.pdf"))
    make_fig3(os.path.join(fdir, "fig3_ehlich_landscape_3mod4.pdf"))
    print("Generated all 3 vector PDF figures in paper/figures/.")


if __name__ == "__main__":
    main()
