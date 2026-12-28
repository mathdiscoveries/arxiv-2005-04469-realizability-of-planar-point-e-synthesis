"""Draw four centroid placements and the two local reflections."""

# Standard Library
from itertools import combinations
from math import sqrt
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyArrowPatch

OUT = Path(__file__).resolve().parent
INK = '#122e49'
TEAL = '#006c69'
RUST = '#aa421b'


def canvas(width, height):
    fig = plt.figure(figsize=(width, height), dpi=360)
    ax = fig.add_axes([0, 0, 1, 1], xlim=(0, width), ylim=(0, height))
    ax.axis('off')
    return fig, ax


def label(ax, x, y, text, color=INK, size=9, bold=False, align='center'):
    ax.text(x, y, text, fontsize=size, color=color, ha=align, va='center',
            fontweight='bold' if bold else 'normal')


def hero():
    fig, ax = canvas(5.6, 1.6)
    r = .42
    a = r * sqrt(3) / 2
    points = [(0, 0), (0, r), (a, -r / 2), (-a, -r / 2)]
    # Label at O,T,R,L respectively, in each of the four drawings.
    orders = ['1234', '2143', '3124', '4132']
    label(ax, 1.98, 1.46, 'One clockwise class', TEAL, bold=True)
    label(ax, 4.91, 1.46, 'Tetrahedron', RUST, bold=True)
    for i, order in enumerate(orders):
        x = .5 + i * .985
        for j, k in combinations(range(4), 2):
            ax.plot([x + points[h][0] for h in (j, k)],
                    [.77 + points[h][1] for h in (j, k)],
                    lw=.9, color=TEAL if j else '#78a6a9')
        for (dx, dy), number in zip(points, order):
            color = TEAL if (dx, dy) == (0, 0) else INK
            ax.add_patch(Circle((x + dx, .77 + dy), .092, fc=color,
                                ec='white', lw=.5, zorder=3))
            label(ax, x + dx, .77 + dy, number, 'white', 8.5, True)
    ax.add_patch(FancyArrowPatch((3.97, .84), (4.31, .84),
                                 arrowstyle='-|>', mutation_scale=11,
                                 color=INK))
    vertices = [(4.44, .64), (5.14, .44), (5.4, .82), (4.85, 1.22)]
    for j, k in combinations(range(4), 2):
        ax.plot(*zip(vertices[j], vertices[k]), color=RUST, lw=1.2,
                ls='--' if (j, k) == (0, 2) else '-')
    ax.scatter(*zip(*vertices), color=RUST, s=15, zorder=3)
    label(ax, 1.98, .17, r'Slot values in sixths of $\pi$:   $4, 1, 1, 2$', INK)
    label(ax, 4.91, .17, r'Mean $\pi/3$', RUST)
    fig.savefig(OUT / 'hero.png')
    plt.close(fig)


def reflections():
    """Show both ways to shorten 23 while preserving one block."""
    plt.rcParams.update({'font.family': 'DejaVu Serif',
                         'mathtext.fontset': 'dejavuserif'})
    fig, ax = canvas(3.16, 2.74)

    def point(x, y, name, color):
        x, y = 1.58 + .32 * x, 1.32 + .32 * y
        ax.add_patch(Circle((x, y), .105, fc=color, ec='white', zorder=3))
        label(ax, x, y, name, 'white', 8.5, True)
        return x, y

    top = point(0, 3, '2', INK)
    fixed = point(0, -1, '3', INK)
    ax.plot(*zip(top, fixed), color=INK, ls=':', lw=1)
    for side, pair, name in [(1, '16', 'AB'), (-1, '54', 'BC')]:
        ends = [point(-side * k, -k, n, TEAL) for n, k in zip(pair, (3, 2))]
        image = point(side * 3, 0, '2', RUST)
        ax.plot(*zip(ends[0], (1.58 + side * .84, 2.16)),
                color=TEAL, lw=1, ls='--')
        ax.plot(*zip(fixed, image), color=RUST, lw=1.6)
        ax.add_patch(FancyArrowPatch(top, image, connectionstyle=(
            'arc3,rad=' + str(-side * .38)), arrowstyle='-|>',
            shrinkA=9, shrinkB=9, mutation_scale=9, color=RUST))
        label(ax, 1.58 + side * 1.17, 1.6, name, RUST, bold=True)
    label(ax, 1.58, 2.58, r'Reflections of point 2 at $t=3$',
          INK, 9, True)
    label(ax, 1.58, .13, 'Same new length on both blocks', RUST)
    fig.savefig(OUT / 'discovery_architecture.png')
    plt.close(fig)


if __name__ == '__main__':
    hero()
    reflections()
