"""Page-1 hero figure: odd metamour periods of connected circulant graphs.

Standalone, 3.7:1 wide 3-panel banner at 300 DPI:
  Left:   The 3-cycle orbit of C_7 under M (steps {+-1} -> {+-2} -> {+-3}).
  Middle: The unique non-cycle odd-period orbit: C_11^2 (period 5, dilation x4).
  Right:  Signed doubling order mu(n) for odd 3 <= n <= 33, highlighting odd
          periods >= 3 (cycles) and the isolated n = 11 squared-cycle family.
"""

# Standard Library
from pathlib import Path

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

HERE = Path(__file__).resolve().parent
NAVY, BLUE, ORANGE, AQUA, INK, MUTED = (
    '#142b52', '#257de0', '#e6611c', '#009e73', '#1e1e1e', '#888888'
)


def signed_doubling_order(n):
    val = 1 % n
    for j in range(1, n + 1):
        val = (2 * val) % n
        if val == 1 or val == n - 1:
            return j
    raise ValueError(n)


def draw_circulant(ax, n, pos_steps, cx, cy, r, edge_color, lw=1.05,
                   alpha=0.85, node_s=12):
    """Draw Cay(Z/nZ, {+-s : s in pos_steps}) with all 1 <= s < n/2."""
    angles = np.linspace(np.pi / 2, np.pi / 2 - 2 * np.pi, n, endpoint=False)
    xs = cx + r * np.cos(angles)
    ys = cy + r * np.sin(angles)
    for i in range(n):
        for s in pos_steps:
            j = (i + s) % n
            ax.plot([xs[i], xs[j]], [ys[i], ys[j]],
                    color=edge_color, lw=lw, alpha=alpha, zorder=2)
    ax.scatter(xs, ys, s=node_s, color='white', edgecolors=NAVY,
               linewidths=0.8, zorder=3)


def main():
    plt.rcParams.update({
        'font.size': 8,
        'font.family': 'DejaVu Sans',
        'axes.edgecolor': '#bbbbbb',
        'axes.linewidth': 0.7,
    })
    fig = plt.figure(figsize=(7.6, 2.05), dpi=300)
    gs = fig.add_gridspec(
        1, 3, width_ratios=[1.05, 1.94, 1.44], wspace=0.18,
        left=0.010, right=0.990, top=0.84, bottom=0.20
    )

    # Panel A: C_7 period-3 doubling orbit
    ax0 = fig.add_subplot(gs[0, 0])
    ax0.set_aspect('equal')
    ax0.set_xlim(0.0, 2.76)
    ax0.set_ylim(-0.92, 1.12)
    ax0.axis('off')
    ax0.set_title(r'A. Odd cycles: $C_7$, $\mu(7)=3$', fontsize=8.1,
                  fontweight='bold', color=NAVY, pad=3)
    c7_steps = [({1}, r'$\{\pm 1\}$'), ({2}, r'$\{\pm 2\}$'),
                ({3}, r'$\{\pm 3\}$')]
    c7_xs = [0.40, 1.38, 2.36]
    for x, (st, lbl) in zip(c7_xs, c7_steps):
        draw_circulant(ax0, 7, st, x, 0.04, 0.34, BLUE, lw=1.15, node_s=13)
        ax0.text(x, -0.58, lbl, ha='center', va='center', fontsize=7.4,
                 color=INK)
    for i in range(2):
        ax0.annotate('', xy=(c7_xs[i + 1] - 0.39, 0.04),
                     xytext=(c7_xs[i] + 0.39, 0.04),
                     arrowprops=dict(arrowstyle='-|>', color=NAVY, lw=0.95,
                                     mutation_scale=7.5))
    ax0.annotate('', xy=(c7_xs[0], 0.45), xytext=(c7_xs[-1], 0.45),
                 arrowprops=dict(arrowstyle='-|>', color=BLUE, lw=0.95,
                                 connectionstyle='arc3,rad=0.22',
                                 mutation_scale=8))
    ax0.text(1.38, 0.90, r'$M^3(C_7)=C_7$', ha='center', va='center',
             fontsize=7.3, color=BLUE, fontweight='bold')

    # Panel B: Squared 11-cycle period-5 orbit
    ax1 = fig.add_subplot(gs[0, 1])
    ax1.set_aspect('equal')
    ax1.set_xlim(-0.05, 5.26)
    ax1.set_ylim(-0.92, 1.12)
    ax1.axis('off')
    ax1.set_title(r'B. Unique exception: $C_{11}^2$ ($k=5$, $\times 4$ mod $11$)',
                  fontsize=8.1, fontweight='bold', color=NAVY, pad=3)
    sq_orbit = [
        ({1, 2}, r'$\{\pm 1,\pm 2\}$'),
        ({3, 4}, r'$\{\pm 3,\pm 4\}$'),
        ({1, 5}, r'$\{\pm 1,\pm 5\}$'),
        ({2, 4}, r'$\{\pm 2,\pm 4\}$'),
        ({3, 5}, r'$\{\pm 3,\pm 5\}$'),
    ]
    sq_xs = [0.43, 1.47, 2.51, 3.55, 4.59]
    for x, (st, lbl) in zip(sq_xs, sq_orbit):
        draw_circulant(ax1, 11, st, x, 0.04, 0.35, ORANGE, lw=0.72,
                       alpha=0.80, node_s=8)
        ax1.text(x, -0.58, lbl, ha='center', va='center', fontsize=6.4,
                 color=INK)
    for i in range(4):
        ax1.annotate('', xy=(sq_xs[i + 1] - 0.40, 0.04),
                     xytext=(sq_xs[i] + 0.40, 0.04),
                     arrowprops=dict(arrowstyle='-|>', color=NAVY, lw=0.85,
                                     mutation_scale=7))
    ax1.annotate('', xy=(sq_xs[0], 0.46), xytext=(sq_xs[-1], 0.46),
                 arrowprops=dict(arrowstyle='-|>', color=ORANGE, lw=0.95,
                                 connectionstyle='arc3,rad=0.14',
                                 mutation_scale=8))
    ax1.text(2.51, 0.90, r'$M^5(C_{11}^2)=C_{11}^2$', ha='center', va='center',
             fontsize=7.3, color=ORANGE, fontweight='bold')

    # Panel C: Signed doubling order mu(n) for odd 3 <= n <= 33
    ax2 = fig.add_subplot(gs[0, 2])
    odds = list(range(3, 35, 2))
    mus = [signed_doubling_order(n) for n in odds]
    for n, mu in zip(odds, mus):
        is_odd_ge3 = (mu >= 3 and mu % 2 == 1)
        is_comp = any(n % d == 0 for d in range(2, int(n**0.5) + 1))
        if is_odd_ge3:
            col = AQUA if is_comp else BLUE
            mk = 's' if is_comp else 'o'
            ax2.vlines(n, 0, mu, color=col, lw=1.2, alpha=0.55, zorder=2)
            ax2.scatter([n], [mu], color=col, s=25, marker=mk, zorder=4)
        else:
            ax2.vlines(n, 0, mu, color='#d0d0d0', lw=0.9, zorder=1)
            ax2.scatter([n], [mu], color=MUTED, s=14, zorder=3)
    ax2.scatter([11], [5], facecolors='none', edgecolors=ORANGE, s=72,
                linewidths=1.4, zorder=5)
    ax2.annotate(r'$C_{11}^2$', xy=(11, 5.4), xytext=(12.8, 9.6),
                 fontsize=7.1, fontweight='bold', color=ORANGE,
                 arrowprops=dict(arrowstyle='->', color=ORANGE, lw=0.8))
    ax2.scatter([], [], color=BLUE, s=18, marker='o', label='prime $n$, odd $\\mu\\geq 3$')
    ax2.scatter([], [], color=AQUA, s=18, marker='s', label='composite $n$, odd $\\mu\\geq 3$')
    ax2.scatter([], [], color=MUTED, s=13, marker='o', label='even $\\mu$ or $\\mu=1$')
    ax2.set_title(r'C. Signed doubling order $\mu(n)$ ($n\leq 33$)', fontsize=7.9,
                  fontweight='bold', color=NAVY, pad=3)
    ax2.set_xlim(1.8, 34.5)
    ax2.set_ylim(0, 15.8)
    ax2.set_xticks([3, 7, 11, 15, 19, 23, 27, 31])
    ax2.set_yticks([0, 5, 10, 15])
    ax2.set_xlabel(r'odd order $n$', fontsize=7.4, labelpad=1)
    ax2.set_ylabel(r'$\mu(n)$', fontsize=7.4, labelpad=2)
    ax2.tick_params(labelsize=6.9, pad=1.5)
    ax2.spines['top'].set_visible(False)
    ax2.spines['right'].set_visible(False)
    ax2.grid(axis='y', color='#ebebeb', lw=0.5, zorder=0)
    ax2.legend(loc='upper left', frameon=False, fontsize=6.1,
               handletextpad=0.25, labelspacing=0.2, borderaxespad=0.1)

    fig.savefig(HERE / 'hero.png', dpi=300)


if __name__ == '__main__':
    main()
