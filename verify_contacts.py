"""Check Sections 2 and 5 of two_contacts.tex, using only exact arithmetic.

We independently intersect weak inequalities in each parity/minimum chamber.
A full-dimensional pointed polyhedral cone in R^6 is spanned by extreme rays,
each on at least five independent supporting hyperplanes. The same test works
for lower-dimensional pointed cones given by ambient inequalities. All input
cones are in the nonnegative orthant. Every label is equivalent to a positive
axis or the all-positive sign word by permutations and even sign changes.
See Borsuk47.lean for all geometric and compactness arguments.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd, prod


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def scalars():
    # Reconstruct the quartic by squaring the positive sides.
    a = [1, 15, 32]
    p = [sum(x*y for i, x in enumerate(a) for j, y in enumerate(a)
             if i+j == k) - 576*(k in (2, 3)) for k in range(5)]
    check(p == [1, 30, -287, 384, 1024], "squared inequality")
    intervals = [
        (F(1, 8), F(1, 5), [F(81, 64), F(621, 160), F(6057, 1600),
                              F(171, 125), F(144, 625)]),
        (F(1, 5), F(1, 3), [F(144, 625), F(16, 125), F(532, 225),
                              F(1096, 135), F(484, 81)]),
    ]
    for b, c, published in intervals:
        q = [F(0)]*5
        for i, v in enumerate(p):
            for j in range(i+1):
                for k in range(5-i):
                    q[j+k] += v*comb(i, j)*b**(i-j)*c**j*comb(4-i, k)
        check(q == published and min(q) > 0, "polynomial coefficients")
        print("P", b, c, *q)
    s2 = F(9, 16)
    check(9*F(9, 8) > 64*F(1, 3)**2, "first squaring")
    check(3*s2-1-F(2, 3) > 0, "|t| >= s forces z > 0")
    check(s2*F(6, 5)/4 > F(2, 5)**2, "large alpha")
    h = 3*s2-1-F(2, 5)
    check(h == F(".2875") and h*h > 4*(1-s2)*F(".21")**2, "small alpha, z")
    check((1-F(3, 5))/4 > F(".31")**2, "u")
    check(s2*F(9, 8)/4 > F(".397")**2, "vs")
    check(F(".21")*F(".31")+F(".397") > F(7, 16), "side margin")
    print("All strict scalar comparisons passed.")


D = 6
I = range(D)
axes = [tuple(int(i == j) for j in I) for i in I]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def gap(i, j):
    # B_i - X_i for even, B_i - X_i - 3 X_j for odd with minimum at j.
    return tuple(1-2*(l == i)-3*(l == j) for l in I)


def line(rows):
    """Primitive ray orthogonal to five independent rows, if unique."""
    m = list(rows)
    k = 0
    pivots = []
    for j in I:
        r = next((i for i in range(k, D-1) if m[i][j]), None)
        if r is None:
            continue
        m[k], m[r] = m[r], m[k]
        for i in range(D-1):
            if i == k or not m[i][j]:
                continue
            row = [m[k][j]*x-m[i][j]*y for x, y in zip(m[i], m[k])]
            g = gcd(*row) or 1
            m[i] = tuple(x//g for x in row)
        pivots.append(j)
        k += 1
    if len(pivots) != D-1:
        return None
    free = next(i for i in I if i not in pivots)
    v = [0]*D
    v[free] = abs(prod(m[i][j] for i, j in enumerate(pivots)))
    for i, j in enumerate(pivots):
        v[j] = -m[i][free]*v[free]//m[i][j]
    check(all(dot(v, row) == 0 for row in rows), "nullspace")
    g = gcd(*v)
    return tuple(x//g for x in v)


def rays(axis, j):
    # All rows express a nonnegative dot product with absolute coordinates.
    rows = list(axes) if j is None else (
        [axes[j]]+[tuple((k == i)-(k == j) for k in I) for i in I if i != j])
    rows += [tuple(-x for x in gap(0, j))] if axis else [gap(i, j) for i in I]
    out = set()
    for tight in combinations(rows, D-1):
        v = line(tight)
        if v and all(dot(v, row) >= 0 for row in rows):
            out.add(v)
    return out


def cells():
    labels = {}
    masks = list(product((-1, 1), repeat=D))
    for axis in (True, False):
        name = "signed axis" if axis else "even sign word"
        vectors = set()
        for j in [None, *I]:
            chamber = rays(axis, j)
            if axis and j == 0:
                check(not chamber, "odd axis cannot be minimum")
                continue
            check(bool(chamber), "empty chamber")
            if axis:
                patterns = [s for s in masks if s[0] == 1 and
                            prod(s) == (1 if j is None else -1)]
            else:
                patterns = [tuple(1-2*(i == j) for i in I)]
            for v, sig in product(chamber, patterns):
                vectors.add(tuple(x*s for x, s in zip(v, sig)))
        values = [dot(a, b) for a, b in product(vectors, repeat=2)]
        check(min(values) == 0, "bad pair in "+name)
        check(len(vectors) == (27 if axis else 51), "generator count")
        check(values.count(0) == (10 if axis else 420), "zero products")
        print(f"{name}: {len(vectors)} rays, {len(values)} ordered pairs, min {min(values)}")
        labels[name] = vectors
    check(2*D+2**(D-1) == 44, "label count")
    print("All sign and minimum chambers passed. 44 labels, 47 total classes.")


if __name__ == "__main__":
    scalars()
    cells()
