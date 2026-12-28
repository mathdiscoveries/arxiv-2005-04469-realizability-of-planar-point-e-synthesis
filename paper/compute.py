"""Enumerate determinant signs and certify them with lattice drawings."""

# Standard Library
from collections import Counter, defaultdict
from itertools import chain, permutations, product
from itertools import combinations
from math import factorial

# First Party
from ouropen_emit import Emitter


PIN = [(3, 1), (-2, 4), (-3, 5), (-6, -5), (-4, -1), (6, 1)]
SEEDS = [
    [(9, -7), (6, -1), (-8, -9), (-5, 9), (6, 2), (1, -9)],
    [(-1, 6), (-3, 4), (8, 8), (-6, -3), (9, 8), (-1, -7)],
    [(4, 1), (-7, 2), (4, -1), (5, -6), (-3, 0), (-6, -8)],
    [(0, 2), (3, 7), (3, 0), (-5, 6), (-8, -4), (4, 3)],
    [(4, -7), (-3, -1), (5, 6), (-4, -9), (-9, 8), (-6, -1)],
    [(3, -1), (1, 3), (6, -4), (0, 8), (-9, 5), (-8, -4)],
    [(-5, -8), (-6, -6), (-8, 6), (5, -7), (-9, 8), (-5, -7)],
    [(-1, -1), (6, 4), (5, 2), (-8, -7), (-2, -2), (8, -8)],
    [(5, -9), (3, 7), (8, -5), (-2, 8), (2, -1), (-4, -5)],
    [(9, 2), (-2, -9), (0, -4), (-7, 4), (-2, -7), (-3, 3)],
    [(-7, -6), (-3, 2), (1, -4), (-2, -4), (-4, -2), (-5, 6)],
    [(4, 3), (0, 2), (7, 9), (2, 9), (-8, 4), (9, -4)],
    [(-2, 4), (2, -8), (1, 2), (2, 3), (4, 2), (7, 4)],
    [(2, -6), (-5, -9), (9, -8), (-8, 0), (-2, -3), (-2, -8)],
    [(3, 5), (-9, -6), (-3, -1), (0, -3), (1, -6), (-2, -2)],
    [(-5, -1), (-7, -9), (-4, -2), (-4, -4), (8, -5), (3, -4)],
]


def orientation(p, q, r):
    x, y = p
    det = (q[0] - x) * (r[1] - y) - (q[1] - y) * (r[0] - x)
    return (det > 0) - (det < 0)


def sign_table(triples, word):
    signs = {}
    for (a, b, c), s in zip(triples, word):
        for i, j, k in ((a, b, c), (b, c, a), (c, a, b)):
            signs[i, j, k] = s
            signs[i, k, j] = -s
    return signs


def candidates(labels, triples):
    """Check each necessary condition as its last variable is set."""
    pending = defaultdict(list)

    def index(i, j, k):
        t = (i, j, k)
        parity = sum(a > b for a, b in combinations(t, 2))
        return triples.index(tuple(sorted(t))), (-1)**parity

    for a, b, c, d in combinations(labels, 4):
        row = [index(b, c, d), index(a, d, c), index(a, b, d),
               index(a, c, b)]
        pending[max(row)[0]].append(row)
    for i in labels:
        rest = [x for x in labels if x != i]
        for a, b, c, d in combinations(rest, 4):
            row = [index(i, a, b), index(i, c, d), index(i, b, d),
                   index(i, c, a), index(i, a, d), index(i, b, c)]
            pending[max(row)[0]].append(row)

    def allowed(row):
        vals = [word[j] * s for j, s in row]
        if len(row) == 4:
            return len(set(vals)) > 1
        return len({x * y for x, y in zip(vals[::2], vals[1::2])}) > 1

    word = []

    def extend():
        k = len(word)
        if k == len(triples):
            yield tuple(word)
            return
        for s in (-1, 1):
            word.append(s)
            if all(allowed(row) for row in pending[k]):
                yield from extend()
            word.pop()

    return set(extend())


def realize(labels, triples, needed):
    """Search a lattice and close each new type under symmetries."""
    found = set()
    subsets = (combinations(seed, len(labels)) for seed in SEEDS)
    for pts in chain.from_iterable(subsets):
        word = tuple(orientation(pts[i], pts[j], pts[k])
                     for i, j, k in triples)
        if 0 in word or word in found:
            continue
        signs = sign_table(triples, word)
        for p in permutations(labels):
            image = tuple(signs[p[i], p[j], p[k]] for i, j, k in triples)
            found.add(image)
            found.add(tuple(-s for s in image))
        if found == needed:
            break
    return found


def radial(labels, signs):
    for i in labels:
        others = [j for j in labels if j != i]
        for a, b, c in combinations(others, 3):
            yield signs[i, a, b] + signs[i, b, c] + signs[i, c, a] > 0


def rank(rows):
    """Eliminate over the rationals using integer cross multiplication."""
    basis = {}
    for row in rows:
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in basis:
                basis[j] = row
                break
            pivot = basis[j]
            row = [pivot[j] * x - row[j] * y for x, y in zip(row, pivot)]
    return len(basis)


def affine_ranks(out, labels, triples, classes):
    """Check the upper and lower dimension bounds independently."""
    n = len(labels)
    if n == 4:
        group = next(g for g in classes.values() if len(g) > 1)
        blocks = []
    else:
        if n == 5:
            points = [(0, 0), (4, 0), (3, 1), (1, 1), (2, 3)]
            blocks = [range(4)]
        else:
            points = PIN
            pairs = [(0, 5), (1, 2), (3, 4)]
            blocks = [sorted(x + y) for x, y in combinations(pairs, 2)]
        word = [orientation(points[i], points[j], points[k])
                for i, j, k in triples]
        key = tuple(radial(labels, sign_table(triples, word)))
        group = classes[key]

    slots = [(i, j, k) for i in labels for j, k in combinations(labels, 2)
             if i not in (j, k)]

    def slot(i, j, k):
        return slots.index((i, min(j, k), max(j, k)))

    signs = [sign_table(triples, w) for w in group]
    equations = [[int({i, j, k} == set(t)) for i, j, k in slots]
                 for t in triples]
    for block in blocks:
        for i in block:
            a, b, c = [j for j in block if i != j]
            row = [0] * len(slots)
            for j, k in ((a, b), (b, c), (c, a)):
                row[slot(i, j, k)] = signs[0][i, j, k]
            equations.append(row)
    if n == 6:
        for i in labels:
            left, right = [p for p in pairs if i not in p]
            row = [0] * len(slots)
            for j, k in product(left, right):
                sign = 1 if left.index(j) == right.index(k) else -1
                row[slot(i, j, k)] = sign
            equations.append(row)

    rotations = []
    for chi in signs:
        for a, b in combinations(labels, 2):
            row = [0] * len(slots)
            for i, j in ((a, b), (b, a)):
                for k in labels:
                    if k not in (a, b):
                        row[slot(i, j, k)] = chi[i, k, j]
            rotations.append(row)
    out.check(f'orthogonal_{n}', all(
        sum(x * y for x, y in zip(r, e)) == 0
        for r in rotations for e in equations))
    dim = rank(rotations)
    codim = rank(equations)
    out.check(f'gap_{n}', dim + codim + int(n == 6) == len(slots))
    for name, rows, value in [('eq', equations, codim),
                              ('rot', rotations, dim)]:
        out.emit(f'{name}_rows_{n}', len(rows), note='Rows before reduction')
        out.emit(f'{name}_rank_{n}', value, note='Rank over the rationals')


def census(out, n):
    labels = range(n)
    triples = list(combinations(labels, 3))
    words = candidates(labels, triples)
    out.check(f'grid_{n}', realize(labels, triples, words) == words)
    classes = defaultdict(list)
    for word in words:
        key = tuple(radial(labels, sign_table(triples, word)))
        classes[key].append(word)
    affine_ranks(out, labels, triples, classes)
    flips = {tuple(a in t and b in t for t in triples)
             for a, b in combinations(labels, 2)}
    sizes = Counter(map(len, classes.values()))
    exceptional = set()
    for group in classes.values():
        if len(group) < 2:
            continue
        if not any(tuple(x != y for x, y in zip(u, v)) in flips
                   for u, v in combinations(group, 2)):
            exceptional.add(frozenset(group))
    def emit_count(key, value, note):
        tex = f'{value:,}'.replace(',', '{,}')
        out.emit(key, value, tex=tex, note=note)

    emit_count(f'words_{n}', len(words), note='Realized sign words')
    emit_count(f'classes_{n}', len(classes), note='Clockwise classes')
    for k, count in sorted(sizes.items()):
        emit_count(f'size_{n}_{k}', count, note=f'Classes with {k} sign words')
    if n < 6:
        out.check(f'flips_{n}', not exceptional)
        return
    orbit = set()
    for pts in permutations(PIN):
        word = tuple(orientation(pts[i], pts[j], pts[k])
                     for i, j, k in triples)
        for w in (word, tuple(-x for x in word)):
            key = tuple(radial(labels, sign_table(triples, w)))
            orbit.add(frozenset(classes[key]))
    out.check('pinwheel_orbit', orbit == exceptional)
    out.check('pinwheel_pairs', all(len(group) == 2 for group in orbit))
    out.emit('pinwheels', len(orbit), note='Flip-free nonsingleton classes')
    emit_count('with_flip', len(classes) - sizes[1] - len(orbit),
             note='Classes with a one-edge flip')


def main():
    out = Emitter()
    # Slot angles measured in sixths of a straight angle.
    turns = [4, 1, 1, 2]
    assert sum(turns) == 2 * len(turns)
    points = [(1, 1, 1), (1, -1, -1),
              (-1, 1, -1), (-1, -1, 1)]
    edges = {sum((x-y)**2 for x, y in zip(p, q))
             for p, q in combinations(points, 2)}
    assert len(edges) == 1
    out.check('centroid_average', sum(turns) == 2 * len(turns))
    out.emit('tet_square', edges.pop(), note='Common squared edge length')
    out.emit('orders', factorial(4), note='Assignments per four-set')
    for n in range(4, 7):
        census(out, n)
    out.save()


if __name__ == '__main__':
    main()
