"""How much of the twist the hash to the twist reaches, counted exactly on small curves.

The book's page on rho for the ToIronwood statements gives four fractions and a collision constant
for the map after the hash to the field. They come from a heuristic argument. This script counts
the same quantities on random small curves that have what the argument uses: a simplified SWU map,
and an isogeny of degree 3 whose kernel's points are rational on the quadratic twist and not on the
curve. Nothing here is a proof, and nothing here is about Pallas's own constants. It fails if a
mean is far from the page's figure, and the book's build runs it."""

import random

PRIMES = (10009, 10037, 10061, 10069, 10093, 20021, 20029, 30013)  # each is 1 modulo 4


def count(p, rng):
    """The fractions and the collision constant for one random curve over the field of p."""

    def chi(a):
        return 0 if a % p == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)

    def inv(a):
        return pow(a, p - 2, p)

    while True:
        a, b = rng.randrange(1, p), rng.randrange(1, p)
        if (4 * a**3 + 27 * b * b) % p == 0:
            continue
        if any((x**3 + a * x + b) % p == 0 for x in range(p)):
            continue  # a point of order 2, on the curve and on the twist
        # a root of the division polynomial of degree 3 at which g is a nonsquare
        kernel = [
            x
            for x in range(p)
            if (3 * x**4 + 6 * a * x * x + 12 * b * x - a * a) % p == 0
            and chi(x**3 + a * x + b) == -1
        ]
        if kernel:
            break
    x0 = kernel[0]

    def g(x):
        return (x**3 + a * x + b) % p

    z = next(c for c in range(2, p) if chi(c) == -1)
    v, u4 = 2 * (3 * x0 * x0 + a) % p, 4 * g(x0) % p
    # the codomain, by Velu's formulae with no scaling
    a2, b2 = (a - 5 * v) % p, (b - 7 * (u4 + v * x0)) % p
    curve_x = {x for x in range(p) if chi(g(x)) == 1}
    twist_x = {x for x in range(p) if chi(g(x)) == -1}
    twist2_x = {x for x in range(p) if chi(x**3 + a2 * x + b2) == -1}

    def iso_x(x):
        d = (x - x0) % p
        return (x * d * d + v * d + u4) * inv(d * d) % p

    taken, by_x, by_rho = set(), {}, {}
    for u in range(1, p):
        t = z * u * u % p
        ta = (t * t + t) % p
        x1 = b * (ta + 1) * inv(-a * ta) % p
        x2 = t * x1 % p
        on1 = chi(g(x1)) == 1
        assert on1 != (chi(g(x2)) == 1)
        taken.add(x1 if on1 else x2)
        other = x2 if on1 else x1
        by_x[other] = by_x.get(other, 0) + 1
        if other != x0:
            rho = iso_x(other)
            by_rho[rho] = by_rho.get(rho, 0) + 1
    assert taken <= curve_x and set(by_x) <= twist_x and set(by_rho) <= twist2_x
    assert set(by_x.values()) <= {4, 8} and max(by_rho.values()) <= 24
    whole = {iso_x(x) for x in twist_x if x != x0}
    return (
        len(taken) / len(curve_x),
        len(by_x) / len(twist_x),
        len(whole) / len(twist2_x),
        len(by_rho) / len(twist2_x),
        # the probability that two inputs collide, times the number of inputs
        sum(k * k for k in by_rho.values()) / (p - 1),
    )


LABELS = (
    ("x-coordinates of the curve that the map's own candidate reaches", 3 / 8, 0.01),
    ("x-coordinates of the twist that the other candidate reaches", 3 / 8, 0.01),
    ("x-coordinates of the codomain's twist in the isogeny's image", 1 / 3, 0.001),
    ("x-coordinates of the codomain's twist that the whole map reaches", 129 / 512, 0.01),
    ("collision probability, times the number of inputs", 10, 0.3),
)

rng = random.Random(20261214)
rows = [count(p, rng) for p in PRIMES]
for i, (label, predicted, tolerance) in enumerate(LABELS):
    mean = sum(row[i] for row in rows) / len(rows)
    print(f"{label}: mean {mean:.3f}, the page's figure {predicted:.3f}")
    assert abs(mean - predicted) < tolerance, label
print("hash to the twist: the coverage figures agree with", len(rows), "small curves")
