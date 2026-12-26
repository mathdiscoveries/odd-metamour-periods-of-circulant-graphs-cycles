"""Discovery and proof architecture for odd metamour periods of circulants.

Standalone 300-DPI schematic showing: (i) exhaustive orbit search and two-step
reduction, (ii) finite Kneser, odd-orbit rigidity, 2-atoms, and radius bound,
(iii) Theorem 1 and converse orbits, and (iv) Lean 4 + independent verification.
"""

# Standard Library
import json
from pathlib import Path

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyArrowPatch  # noqa: E402
from matplotlib.patches import FancyBboxPatch  # noqa: E402

HERE = Path(__file__).resolve().parent

# Counts come from the emitted numbers.json so the panel cannot drift from
# compute.py; a missing key raises instead of drawing a stale literal.
VALUES = json.loads((HERE.parent / 'numbers.json').read_text())['values']


def num(key):
    raw = int(VALUES[key]['raw'])
    return f'{raw:,}'


BLUE, ORANGE, AQUA, INK = '#257de0', '#e6611c', '#009e73', '#1e1e1e'
FILL = {'compute': '#e3effc', 'proof': '#fde7dc', 'lean': '#d9f3ec'}
EDGE = {'compute': BLUE, 'proof': ORANGE, 'lean': AQUA}

BOXES = {
    'search': (
        0.005, 0.54, 0.215, 0.41, 'compute', 'Exhaustive orbit scan',
        f"{num('connected_circulants_total')} connected circulants\n"
        f"($3\\leq n\\leq {num('n_exhaust_max')}$); "
        f"{num('odd_period_hits_total')} odd-period\n"
        f"hits ({num('odd_cycle_hits')} cycles + "
        f"{num('sq11_hits')} of $C_{{11}}^2$)"
    ),
    'reduction': (
        0.005, 0.05, 0.215, 0.41, 'proof', 'Two-step reduction',
        '$M(\\mathrm{Cay}(S)) = \\mathrm{Cay}(D(S))$\n$D(S)=(A+A)\\backslash A$, $A=S\\cup\\{0\\}$\nconnected $\\Rightarrow$ spanning'
    ),
    'rigidity': (
        0.250, 0.54, 0.230, 0.41, 'proof', 'Kneser & odd rigidity',
        'self-contained finite Kneser\n+ stabilizer propagation $\\Rightarrow$\n$|A_i+A_i|=2|A_i|-1$, $\\mathrm{Stab}=\\{0\\}$'
    ),
    'atoms': (
        0.250, 0.05, 0.230, 0.41, 'proof', '2-Atoms & radius bound',
        'exclude quasi-periodic coset;\ncentered $d_i[-u,u]$ ($4u+3\\leq n$)\n$\\Rightarrow u=1$ or $(u,n)=(2,11)$'
    ),
    'theorem': (
        0.510, 0.54, 0.225, 0.41, 'proof', 'Theorem 1 (all $n\\geq 3$)',
        'complete classification\nfor prime & composite $n$;\nzero external hypotheses'
    ),
    'converse': (
        0.510, 0.05, 0.225, 0.41, 'proof', 'Converse orbits',
        'odd cycles ($n\\geq 5$) double\nstep ($\\mu(n)$); $C_{11}^2$ dilates\n$\\times 4$ mod $11$, exact period $5$'
    ),
    'lean': (
        0.765, 0.54, 0.230, 0.41, 'lean', 'Lean 4 + Mathlib',
        f"{num('main_lean')}/{num('main_claims')} main theorem,\n"
        'locally compared;\n'
        '200 audited declarations,\n0 sorry, standard axioms'
    ),
    'checks': (
        0.765, 0.05, 0.230, 0.41, 'lean', 'Independent checks',
        '16 Lean sanity theorems;\n'
        f"BFS check ($3\\leq n\\leq {num('n_bfs_max')}$),\n"
        f"bitmask scan ($3\\leq n\\leq {num('n_exhaust_max')}$)"
    ),
}

ARROWS = [
    ('search', 'rigidity'),
    ('reduction', 'rigidity'),
    ('rigidity', 'atoms'),
    ('atoms', 'theorem'),
    ('converse', 'theorem'),
    ('theorem', 'lean'),
    ('theorem', 'checks'),
    ('lean', 'checks'),
]


def anchor(key, side):
    x, y, w, h = BOXES[key][:4]
    return {
        'l': (x, y + h / 2),
        'r': (x + w, y + h / 2),
        't': (x + w / 2, y + h),
        'b': (x + w / 2, y),
    }[side]


def sides(a, b):
    ax, ay, aw, ah = BOXES[a][:4]
    bx, by, bw, bh = BOXES[b][:4]
    if abs(ax - bx) < 1e-9:
        return ('b', 't') if ay > by else ('t', 'b')
    return ('r', 'l') if ax < bx else ('l', 'r')


def main():
    plt.rcParams.update({'font.size': 8, 'font.family': 'DejaVu Sans'})
    fig, ax = plt.subplots(figsize=(7.0, 2.35), dpi=300)
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis('off')
    for key, (x, y, w, h, kind, title, body) in BOXES.items():
        ax.add_patch(FancyBboxPatch(
            (x, y), w, h,
            boxstyle='round,pad=0,rounding_size=0.02',
            fc=FILL[kind], ec=EDGE[kind], lw=1.0,
        ))
        ax.text(x + w / 2, y + h - 0.045, title, ha='center', va='top',
                fontsize=7.3, fontweight='bold', color=INK)
        ax.text(x + w / 2, y + h * 0.37, body, ha='center', va='center',
                fontsize=6.7, color=INK, linespacing=1.24)
    for a, b in ARROWS:
        sa, sb = sides(a, b)
        is_mot = (a == 'search')
        ax.add_patch(FancyArrowPatch(
            anchor(a, sa), anchor(b, sb),
            arrowstyle='-|>', mutation_scale=8,
            color='#666666' if is_mot else '#555555',
            lw=0.9, ls='--' if is_mot else '-', shrinkA=1, shrinkB=1,
        ))
        if is_mot:
            ax.text(
                0.215, 0.562, 'motivates proof \u2192',
                ha='right', va='bottom', fontsize=5.8,
                style='italic', color='#555555',
            )
    fig.subplots_adjust(left=0.005, right=0.995, top=0.99, bottom=0.01)
    fig.savefig(HERE / 'discovery_architecture.png', dpi=300)


if __name__ == '__main__':
    main()
