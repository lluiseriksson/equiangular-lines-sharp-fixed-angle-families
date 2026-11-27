"""
Generate 4 publication-grade 300-DPI figures for Paper 106 (v2.0.0):
  fig1_positive_slope_seed_classification.png
  fig2_six_families_thresholds_and_contact.png
  fig3_conference_and_block_extensions.png
  fig4_leech_d4_and_nested_chain.png
"""

from pathlib import Path
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "figure.dpi": 300,
    "savefig.dpi": 300,
})


def fig1_classification(out_dir: Path):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.2), constrained_layout=True)

    # Panel (a): a_crit(k) vs sqrt(k+4) and horizontal lines a=3, a=5
    ks = np.arange(3, 28)
    s = np.sqrt(ks + 3.0)
    a_crit = s + s * (s + 1.0) / (ks * ks - s - 1.0)
    sq4 = np.sqrt(ks + 4.0)

    ax1.plot(ks, a_crit, color="#1b4f72", lw=2.2, label=r"$a_{\mathrm{crit}}(k) = s + \frac{s(s+1)}{k^2 - s - 1}$")
    ax1.plot(ks, sq4, color="#b03a2e", lw=1.8, ls="--", label=r"Boundary $\sqrt{k+4}$ ($k = a^2 - 4$)")
    ax1.axhline(3.0, color="#196f3d", lw=1.3, ls=":", label=r"$a = 3$ ($k \in \{3,5,6,7\}$)")
    ax1.axhline(5.0, color="#7d3c98", lw=1.3, ls="-.", label=r"$a = 5$ ($k \in \{22,23\}$)")

    # Highlight realized seeds
    a3_k = [3, 5, 6, 7]
    ax1.scatter(a3_k, [3.0] * 4, color="#196f3d", s=55, zorder=5, edgecolor="white", linewidth=0.8)
    for k_val, lbl, dy in [(3, "Tet\n$k=3$", -0.52), (5, "Pet\n$k=5$", -0.52), (7, "$E_7$\n$k=7$", -0.52)]:
        ax1.annotate(lbl, (k_val, 3.0), xytext=(k_val, 3.0 + dy), ha="center", va="center",
                     fontsize=7.6, color="#145a32", fontweight="bold")
    ax1.annotate("Clebsch $k=6$", (6, 3.0), xytext=(11.2, 2.68), ha="center", va="center",
                 fontsize=7.6, color="#145a32", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color="#196f3d", lw=0.9))

    a5_k = [22, 23]
    ax1.scatter(a5_k, [5.0, 5.0], color="#7d3c98", s=60, zorder=5, edgecolor="white", linewidth=0.8)
    ax1.annotate("HS $k=22$", (22, 5.0), xytext=(19.2, 5.38), ha="center", fontsize=7.8, color="#5b2c6f", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color="#7d3c98", lw=0.9))
    ax1.annotate("Leech $k=23$", (23, 5.0), xytext=(24.3, 4.45), ha="center", fontsize=7.8, color="#5b2c6f", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color="#7d3c98", lw=0.9))

    ax1.fill_between(ks, a_crit, 2.2, alpha=0.08, color="#196f3d")
    ax1.set_xlim(2.3, 27.5)
    ax1.set_ylim(2.2, 5.85)
    ax1.set_xlabel(r"Seed dimension / excess $k$")
    ax1.set_ylabel(r"Inverse seed cosine $a$")
    ax1.set_title(r"(a) Exact Linear-in-$a$ Positive-Slope Region ($L_k > M/b \Leftrightarrow a < a_{\mathrm{crit}}(k)$)")
    ax1.legend(loc="upper left", framealpha=0.94)

    # Panel (b): Exact rational slope vs irrational partner for odd a in {3,5,7,9,11}
    a_vals = np.array([3, 5, 7, 9, 11])
    slopes_rat = a_vals * (a_vals + 1.0) / ((a_vals - 1.0) * (a_vals + 2.0) * (a_vals * a_vals + a_vals - 3.0))
    slopes_irr = []
    for a in a_vals:
        k = a * a - 2
        L_k = (k + 1) * (k + 2) / (k * math.sqrt(k + 3) + 2)
        Mb = k * (a + 1) / (k + a)
        slopes_irr.append(L_k - Mb)
    slopes_irr = np.array(slopes_irr)

    x = np.arange(len(a_vals))
    w = 0.34
    b1 = ax2.bar(x - w / 2, slopes_rat, width=w, color="#2471a3", label=r"Rational family $k = a^2 - 3$")
    b2 = ax2.bar(x + w / 2, slopes_irr, width=w, color="#d35400", label=r"Maximal partner $k = a^2 - 2$")

    for rect, val in zip(b1, slopes_rat):
        ax2.text(rect.get_x() + rect.get_width() / 2, val + 0.005, f"{val:.3f}", ha="center", va="bottom", fontsize=7.5, color="#1b4f72")
    for rect, val in zip(b2, slopes_irr):
        ax2.text(rect.get_x() + rect.get_width() / 2, val + 0.005, f"{val:.3f}", ha="center", va="bottom", fontsize=7.5, color="#a04000")

    ax2.set_xticks(x)
    ax2.set_xticklabels([f"$a={a}$\n($k={a*a-3},{a*a-2}$)" for a in a_vals])
    ax2.set_ylim(0, 0.215)
    ax2.set_ylabel(r"Asymptotic interval slope $L_k - M/b$")
    ax2.set_title(r"(b) Exact Interval Slopes for $k = a^2 - 3$ vs. $k = a^2 - 2$")
    ax2.legend(loc="upper right", framealpha=0.94)

    fig.savefig(out_dir / "fig1_positive_slope_seed_classification.png", bbox_inches="tight")
    plt.close(fig)


def fig2_thresholds_and_contact(out_dir: Path):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.2), constrained_layout=True)

    # Panel (a): Threshold comparison across the 6 realized families
    fams = ["$k=3$\n(Tet)", "$k=5$\n(Pet)", "$k=6$\n(Clebsch)", "$k=7$\n($E_7$)", "$k=22$\n(HS)", "$k=23$\n(Leech)"]
    our_all = [7, 155, 161, 245, 8643, 5267]
    dly_vals = [np.nan, np.nan, np.nan, 319, np.nan, 5599]
    our_best_res = [7, 11, 89, 125, 8359, 5159]

    x = np.arange(len(fams))
    w = 0.26
    ax1.bar(x - w, our_best_res, width=w, color="#196f3d", label=r"Best residue class ($q \equiv 1$ or $3\;\mathrm{mod}\;4$)")
    ax1.bar(x, our_all, width=w, color="#2471a3", label=r"All odd $q \geq q_0(k)$ (This work)")
    dly_x = [3 + w, 5 + w]
    dly_y = [319, 5599]
    ax1.bar(dly_x, dly_y, width=w, color="#c0392b", alpha=0.85, label=r"DLY (2026) Thm. 5.1 ($k=7, 23$ only)")

    for idx, val in enumerate(our_all):
        dx = -0.10 if idx == 5 else 0.0
        ax1.text(idx + dx, val * 1.16, f"{val}", ha="center", va="bottom", fontsize=7.3, color="#1b4f72", fontweight="bold")
    for xp, yp in zip(dly_x, dly_y):
        dx = 0.14 if yp == 5599 else 0.04
        ax1.text(xp + dx, yp * 1.24 if yp == 5599 else yp * 1.16, f"{yp}", ha="center", va="bottom", fontsize=7.3, color="#922b21")

    ax1.set_yscale("log")
    ax1.set_ylim(3, 25000)
    ax1.set_xticks(x)
    ax1.set_xticklabels(fams)
    ax1.set_ylabel(r"Exact odd denominator threshold $q_0(k)$ (log scale)")
    ax1.set_title(r"(a) Exact Thresholds Across All Six Realized Families")
    ax1.legend(loc="upper left", framealpha=0.94)

    # Panel (b): Zero-gap adjacent-dimension contact between k=6 and k=7 at q = 199 (Q = 200)
    # At Q = 200: k=6 has t_6 = ceil(200/6) = 34 (even!), r=2, d_- = 16*34 - 6 = 538, d_+ = floor((14*200-1)/5) - 7 = 559 - 7 = 552!
    # k=7 has t_7 = 200/10 = 20, r=0, d_- = 28*20 - 7 = 553, d_+ = floor(L_7*200) - 8 = 596 - 8 = 588!
    d6 = np.arange(538, 553)
    d7 = np.arange(553, 589)
    ax2.plot(d6, np.full_like(d6, 6), color="#2471a3", lw=3.0, label=r"Clebsch $k=6$: $N_{1/199}(d) = d + 6$ ($538 \leq d \leq 552$)")
    ax2.plot(d7, np.full_like(d7, 7), color="#d35400", lw=3.0, label=r"$E_7$ $k=7$: $N_{1/199}(d) = d + 7$ ($553 \leq d \leq 588$)")
    ax2.scatter([552], [6], color="#2471a3", s=65, zorder=6)
    ax2.scatter([553], [7], color="#d35400", s=65, zorder=6)
    ax2.axvline(552.5, color="#555555", ls="--", lw=1.2)
    ax2.annotate("Zero-gap contact:\n$d_+^{(6)} = 552,\\; d_-^{(7)} = 553$\n($N_{1/199}$ jumps $558 \\to 560$)",
                 xy=(552.5, 6.5), xytext=(562, 6.18),
                 fontsize=8.0, ha="left", va="center",
                 bbox=dict(boxstyle="round,pad=0.35", facecolor="#fef9e7", edgecolor="#b7950b"),
                 arrowprops=dict(arrowstyle="->", color="#7d6608", lw=1.1))
    ax2.set_xlim(535, 591)
    ax2.set_ylim(5.6, 7.55)
    ax2.set_yticks([6, 7])
    ax2.set_xlabel(r"Ambient dimension $d$ (at fixed cosine $1/q = 1/199$)")
    ax2.set_ylabel(r"Exact line excess $N_{1/199}(d) - d$")
    ax2.set_title(r"(b) Exact Adjacent Contact $d_+^{(6)} + 1 = d_-^{(7)}$ at $q = 199$")
    ax2.legend(loc="lower right", framealpha=0.94)

    fig.savefig(out_dir / "fig2_six_families_thresholds_and_contact.png", bbox_inches="tight")
    plt.close(fig)


def fig3_extensions(out_dir: Path):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.2), constrained_layout=True)

    # Panel (a): Conference-matrix consecutive interval length vs even t (Theorem 3A)
    ts = np.arange(2, 22, 2)
    for m, col, mk in [(6, "#1b4f72", "o"), (14, "#196f3d", "s"), (18, "#d35400", "^"), (30, "#7d3c98", "D")]:
        lens = []
        for t in ts:
            u = 0
            while (m * t + (u + 1) + 1) ** 2 < (m * t) ** 2 + 2 * m * t * t:
                u += 1
            lens.append(u + 1)
        ax1.plot(ts, lens, marker=mk, lw=1.9, markersize=5.2, color=col, label=f"$m={m}$ ($p={m-1}$)")
    ax1.axhline(1.0, color="#c0392b", ls="--", lw=1.4, label="DLY (2026) Thm. 5.2 (length 1)")
    ax1.set_xticks(ts)
    ax1.set_xlabel(r"Even block multiplicity $t$")
    ax1.set_ylabel(r"Certified sharp interval length $d_+ - d_- + 1$")
    ax1.set_title(r"(a) Quadratic-Irrational Intervals (Upgrading DLY Thm. 5.2)")
    ax1.legend(loc="upper left", framealpha=0.94)

    # Panel (b): Infinite s=2, 3 relative-bound block intervals + s>=4 barrier (Theorem 3B)
    qs = np.arange(5, 61, 2)
    d2_lo = qs.astype(float)
    d2_hi = np.array([max(d for d in range(q, 2 * q) if d * (d + 1) < 2 * q * q) for q in qs], dtype=float)
    d3_lo = (3 * qs - 1) / 2.0
    d3_hi = np.array([max(d for d in range((3 * q - 1) // 2, 2 * q) if (d + 1) ** 2 < 3 * q * q + 1) for q in qs], dtype=float)
    d4_lo = 2.0 * qs - 1.0

    ax2.fill_between(qs, d2_lo, d2_hi, color="#2471a3", alpha=0.28, label=r"$s=2$: $N_{1/q}(d)=d+1$ ($d(d+1)<2q^2$)")
    ax2.plot(qs, d2_lo, color="#1b4f72", lw=1.3)
    ax2.plot(qs, d2_hi, color="#1b4f72", lw=1.3)

    ax2.fill_between(qs, d3_lo, d3_hi, color="#196f3d", alpha=0.32, label=r"$s=3$: $N_{1/q}(d)=d+2$ ($(d+1)^2<3q^2+1$)")
    ax2.plot(qs, d3_lo, color="#145a32", lw=1.3)
    ax2.plot(qs, d3_hi, color="#145a32", lw=1.3)

    ax2.plot(qs, d4_lo, color="#c0392b", lw=1.8, ls="--", label=r"$s=4$ floor $2q-1$ (relative bound $\geq d+4$)")

    # Mark DLY Prop 5.3 (q=7, d=10,11) and Pell catches (q=15, d=25; q=35, d=49)
    ax2.scatter([7, 7], [10, 11], color="#145a32", s=45, zorder=6)
    ax2.annotate("DLY Prop. 5.3\n($q=7$)", xy=(7, 11), xytext=(15.5, 4.5), fontsize=7.6, color="#145a32", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color="#145a32", lw=0.9))
    ax2.scatter([15, 35], [25, 49], color="#b7950b", marker="x", s=65, lw=2.0, zorder=7, label="Pell jumps ($q=15, d=25$; $q=35, d=49$)")

    ax2.set_xlim(4, 60)
    ax2.set_ylim(0, 122)
    ax2.set_xlabel(r"Odd reciprocal denominator $q$")
    ax2.set_ylabel(r"Ambient dimension $d$")
    ax2.set_title(r"(b) Infinite $s \in \{2,3\}$ Block Windows and $s \geq 4$ Barrier")
    ax2.legend(loc="upper left", framealpha=0.94)

    fig.savefig(out_dir / "fig3_conference_and_block_extensions.png", bbox_inches="tight")
    plt.close(fig)


def fig4_leech_d4_and_chain(out_dir: Path):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.2), constrained_layout=True)

    # Panel (a): Exhaustive PG(3,2) 4D subcode elimination leading to d_4(C) = 204
    stages = [
        "All $S \\subset \\mathrm{PG}(3,2)$\n($K \\geq 5$)",
        "Plane-valid\n($k(H) \\leq 5$)",
        "Weight-sum $\\leq 1624$\n(supp $\\leq 203$)",
        "After 4th-moment\n($W \\geq 132 > 112$)",
    ]
    counts = [30827, 17243, 420]
    colors = ["#2471a3", "#2e86c1", "#d35400"]
    x = np.arange(len(stages))
    bars = ax1.bar(x[:3], counts, width=0.52, color=colors, edgecolor="black", linewidth=0.6)
    ax1.set_yscale("log")
    ax1.set_ylim(0.8, 150000)
    labels_txt = ["30,827", "17,243", "420\n(unique $K=6$)"]
    for bar, lbl, val in zip(bars, labels_txt, counts):
        ax1.text(bar.get_x() + bar.get_width() / 2, val * 1.35, lbl,
                 ha="center", va="bottom", fontsize=7.8, fontweight="bold", color="#1c2833")
    # Plot exact 0 survivors at stage 4 as a clean baseline badge rather than a height-1 bar on log scale
    ax1.plot([3 - 0.26, 3 + 0.26], [1.0, 1.0], color="#196f3d", lw=3.0, solid_capstyle="butt")
    ax1.scatter([3], [1.0], color="#196f3d", s=55, zorder=6)
    ax1.text(3, 1.85, "0 survivors\n($d_4(C) \\geq 204$)", ha="center", va="bottom",
             fontsize=8.0, fontweight="bold", color="#145a32",
             bbox=dict(boxstyle="round,pad=0.25", facecolor="#eafaf1", edgecolor="#196f3d"))
    ax1.set_xticks(x)
    ax1.set_xticklabels(stages, fontsize=8.0)
    ax1.set_ylabel("Surviving 4D subcode patterns (log scale)")
    ax1.set_title(r"(a) Unconditional Elimination of Support $\leq 203$ in $\mathrm{PG}(3,2)$")

    # Panel (b): Five-level nested optimal Leech section chain 23D -> 19D + 18D break
    dims = [23, 22, 21, 20, 19, 18]
    leech_axes = [276, 176, 126, 90, 72, 56]
    exact_Nd = [276, 176, 126, 90, 72, 57]
    ax2.plot(dims, exact_Nd, color="#c0392b", lw=2.0, ls="--", marker="s", markersize=5.5,
             label=r"Exact maximum $N(d)$ (DLY 2026)")
    ax2.plot(dims[:5], leech_axes[:5], color="#196f3d", lw=2.6, marker="o", markersize=7.0,
             label=r"Nested Leech chain ($d_j = 0,100,150,186,204$)")
    ax2.scatter([18], [56], color="#d35400", s=75, marker="D", zorder=6,
                label=r"5D octad extension: $56 < 57 = N(18)$")
    for d_v, a_v, dy in [(23, 276, 12), (22, 176, 12), (21, 126, 12), (20, 90, 12), (19, 72, 16)]:
        ax2.annotate(f"{a_v}", (d_v, a_v), xytext=(d_v, a_v + dy), ha="center",
                     fontsize=8.2, fontweight="bold", color="#145a32")
    ax2.annotate("NEW $d_4(C)=204$\n$V_{19}=\\ker(y_a,y_{O_1},y_b,y_{O_2})$\n$72 = N(19)$ exact",
                 xy=(19, 72), xytext=(20.6, 198), fontsize=7.8, ha="center",
                 bbox=dict(boxstyle="round,pad=0.32", facecolor="#eafaf1", edgecolor="#196f3d"),
                 arrowprops=dict(arrowstyle="->", color="#196f3d", lw=1.1))
    ax2.annotate("56 vs. 57", xy=(18, 56), xytext=(18.45, 22), fontsize=7.8, color="#a04000", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color="#d35400", lw=0.9))
    ax2.set_xlim(23.5, 17.5)
    ax2.set_ylim(10, 310)
    ax2.set_xticks(dims)
    ax2.set_xlabel(r"Ambient dimension $d$ (decreasing along nested chain)")
    ax2.set_ylabel(r"Number of real equiangular lines")
    ax2.set_title(r"(b) Five-Level Optimal Nested Leech Chain ($d = 23 \to 19$)")
    ax2.legend(loc="upper right", framealpha=0.94, fontsize=7.6)

    fig.savefig(out_dir / "fig4_leech_d4_and_nested_chain.png", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    out = root.joinpath("paper").joinpath("figures")
    out.mkdir(parents=True, exist_ok=True)
    fig1_classification(out)
    fig2_thresholds_and_contact(out)
    fig3_extensions(out)
    fig4_leech_d4_and_chain(out)
    print("GENERATED_4_FIGURES_P106_V2")
