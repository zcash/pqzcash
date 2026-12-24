"""A numerical check of the hash to the twist's exceptional cases, over Pallas's base field, with
the constants of iso-Pallas and its 3-isogeny (the protocol specification's § 5.4.9.8, and the
kernel's abscissa and the scaling of the isogeny's Vélu form). Nothing here is a proof. It fails
if a fact that the book's page on rho for the recovery statements relies on does not hold, and
the book's build runs it."""

import random

p = 0x40000000000000000000000000000000224698FC094CF91B992D30ED00000001
A = 0x18354A2EB0EA8C9C49BE2D7258370742B74134581A27A59F92BB4B0B657A014B
B = 1265
Z = p - 13
X0 = 7838456566140329779539982655430940346658055915816802388238595436199677105265
S = 19298681539552699237261830834781317975575370987961040477303117842899978420225


def inv(a):
    return pow(a, p - 2, p)


def is_square(a):
    return a % p == 0 or pow(a, (p - 1) // 2, p) == 1


def sqrt(a):
    """A square root modulo p, or None, by Tonelli-Shanks."""
    a %= p
    if a == 0:
        return 0
    if not is_square(a):
        return None
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while is_square(z):
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    return r


def g(x):
    return (x * x * x + A * x + B) % p


def candidates(u):
    """(x1, x2, whether the map's special branch is taken) of the simplified SWU map."""
    zuu = Z * u * u % p
    ta = (zuu * zuu + zuu) % p
    x1num = B * (ta + 1) % p
    xdiv = A * (Z if ta == 0 else -ta) % p
    x1 = x1num * inv(xdiv) % p
    return x1, zuu * x1 % p, ta == 0


V = 2 * (3 * X0 * X0 + A) % p
U4 = 4 * g(X0) % p


def xnum(x):
    d = (x - X0) % p
    return (x * d * d + V * d + U4) % p


def ynum(x):
    d = (x - X0) % p
    return (d * d * d - V * d - 2 * U4) % p


def iso_x(x):
    d = (x - X0) % p
    return S * S * xnum(x) * inv(d * d) % p


print("closed facts")
print("  5 is a square:", is_square(5), "| 13 is a square:", is_square(13), "| -13:", is_square(Z))
print("  g_iso(x0) =", g(X0), "(a nonsquare, so x0 is an abscissa of the twist)")
# g_iso has a root exactly when a point of order 2 exists: test by gcd with x^p - x
print("  -5 is a cube (x^3 + 5 has a root):", pow(p - 5, (p - 1) // 3, p) == 1)

random.seed(20261213)
both = neither = bad = 0
N = 2000
for _ in range(N):
    u = random.randrange(1, p)
    x1, x2, special = candidates(u)
    assert not special  # 13 is a nonsquare, so only u = 0 takes the special branch
    s1, s2 = is_square(g(x1)), is_square(g(x2))
    both += s1 and s2
    neither += (not s1) and (not s2)
    x = x2 if s1 else x1
    assert not is_square(g(x))
    if x == X0:
        bad += 1
        continue
    rho = iso_x(x)
    assert not is_square((rho * rho * rho + 5) % p), "rho is a Pallas abscissa"
    assert ynum(x) != 0
print(f"{N} random u: both candidates square {both}, neither {neither}, x = x0 {bad}")

# u = 0: the special branch
x1, x2, special = candidates(0)
print(
    "u = 0: special branch",
    special,
    "| g(x1) square:",
    is_square(g(x1)),
    "| x2 =",
    x2,
    "| g(x2) = B, square:",
    is_square(g(x2)),
)

# Which u give the twist's candidate x = x0?  x1(t) = x0 or x2(t) = x0, with t = Z u^2.
found = []
c = inv((-A * X0 * inv(B) - 1) % p)  # x1 = x0  <=>  t^2 + t = c
r = sqrt((1 + 4 * c) % p)
if r is not None:
    for sign in (1, -1):
        t = (-1 + sign * r) * inv(2) % p
        found.append(("x1", t))
# x2 = x0  <=>  (-B/A)(t^2 + t + 1) = x0 (t + 1)  <=>  t^2 + (1 + k) t + (1 + k) = 0, k = A x0 / B
k = A * X0 * inv(B) % p
r = sqrt(((1 + k) * (1 + k) - 4 * (1 + k)) % p)
if r is not None:
    for sign in (1, -1):
        t = (-(1 + k) + sign * r) * inv(2) % p
        found.append(("x2", t))
reach = 0
for which, t in found:
    usq = t * inv(Z) % p
    if not is_square(usq):
        continue
    u = sqrt(usq)
    x1, x2, _ = candidates(u)
    chosen = x2 if is_square(g(x1)) else x1
    hit = chosen == X0
    print(f"  {which} = x0 at a u that exists: the twist's candidate is x0: {hit}")
    reach += 2 * hit  # u and -u
print("values of u whose candidate is the kernel's abscissa x0:", reach)

# Which twist abscissas x give rho' = 0?  xnum(x) = 0, a cubic: count its roots that are twist
# abscissas by brute force is not possible; report whether the cubic has a root at all.
# x^p - x gcd is costly by hand; test instead that 0 is a twist abscissa of Pallas.
print("0 is an abscissa of Pallas's twist (5 is a nonsquare):", not is_square(5))


# ---- rho' = 0: the roots of the isogeny's abscissa numerator, and whether a u reaches them ----
def pmul(a, b, mod):
    """a * b modulo the monic polynomial `mod`, coefficients low to high."""
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = (out[i + j] + x * y) % p
    n = len(mod) - 1
    for i in range(len(out) - 1, n - 1, -1):
        c = out[i]
        if c:
            for j in range(n + 1):
                out[i - n + j] = (out[i - n + j] - c * mod[j]) % p
    out = out[:n]
    return out + [0] * (n - len(out))


def ppow(base, e, mod):
    result = [1] + [0] * (len(mod) - 2)
    while e:
        if e & 1:
            result = pmul(result, base, mod)
        base = pmul(base, base, mod)
        e >>= 1
    return result


def trim(a):
    while a and a[-1] == 0:
        a = a[:-1]
    return a


def pgcd(a, b):
    a, b = trim(a), trim(b)
    while b:
        while len(a) >= len(b) and a:
            c = a[-1] * inv(b[-1]) % p
            s = len(a) - len(b)
            a = trim([(x - c * b[i - s]) % p if i >= s else x for i, x in enumerate(a)])
        a, b = b, a
    lead = inv(a[-1])
    return [x * lead % p for x in a]


def roots(poly):
    """The roots in the field of a monic polynomial of small degree."""
    poly = trim(poly)
    xp = ppow([0, 1], p, poly)
    split = pgcd(poly, [(xp[0]) % p, (xp[1] - 1) % p] + xp[2:])
    found, work = [], [split]
    while work:
        f = work.pop()
        if len(f) == 1:
            continue
        if len(f) == 2:
            found.append(-f[0] % p)
            continue
        while True:
            a = random.randrange(p)
            h = ppow([a, 1], (p - 1) // 2, f)
            h[0] = (h[0] - 1) % p
            d = pgcd(f, h) if trim(h) else f
            if 1 < len(d) < len(f):
                quotient, rem = [], f[:]
                # divide f by d
                q = [0] * (len(f) - len(d) + 1)
                rem = f[:]
                for i in range(len(q) - 1, -1, -1):
                    c = rem[i + len(d) - 1] * inv(d[-1]) % p
                    q[i] = c
                    for j, y in enumerate(d):
                        rem[i + j] = (rem[i + j] - c * y) % p
                work += [d, q]
                break
    return found


def reach(target):
    """The values of u whose twist candidate is `target`."""
    ts = []
    if (-A * target * inv(B) - 1) % p:
        c = inv((-A * target * inv(B) - 1) % p)
        r = sqrt((1 + 4 * c) % p)
        if r is not None:
            ts += [(-1 + sgn * r) * inv(2) % p for sgn in (1, -1)]
    k = A * target * inv(B) % p
    r = sqrt(((1 + k) * (1 + k) - 4 * (1 + k)) % p)
    if r is not None:
        ts += [(-(1 + k) + sgn * r) * inv(2) % p for sgn in (1, -1)]
    us = set()
    for t in ts:
        usq = t * inv(Z) % p
        if usq and is_square(usq):
            u = sqrt(usq)
            x1, x2, _ = candidates(u)
            if (x2 if is_square(g(x1)) else x1) == target:
                us |= {u, p - u}
    return us


# xnum(x) = x (x - x0)^2 + v (x - x0) + u4, monic of degree 3
cubic = [(-V * X0 + U4) % p, (X0 * X0 + V) % p, (-2 * X0) % p, 1]
zeros = roots(cubic)
print("roots of the abscissa numerator (rho' = 0):", len(zeros))
total = 0
for x in zeros:
    assert xnum(x) == 0
    us = reach(x)
    print(
        "  a root: abscissa of the twist:",
        not is_square(g(x)),
        "| values of u that reach it:",
        len(us),
    )
    total += len(us)
print("values of u with rho' = 0:", total)
print("values of u whose candidate is x0 (again, by reach):", len(reach(X0)))

# ---- controls: the two searches find what is known to be there ----
ok = 0
for _ in range(200):
    u = random.randrange(1, p)
    x1, x2, _ = candidates(u)
    target = x2 if is_square(g(x1)) else x1
    us = reach(target)
    assert u in us, "reach missed a known input"
    ok += 1
print("control: reach finds the input of", ok, "random candidates; preimages of the last:", len(us))
a, b, c = (random.randrange(p) for _ in range(3))
known = [(-a * b * c) % p, (a * b + a * c + b * c) % p, (-(a + b + c)) % p, 1]
assert sorted(roots(known)) == sorted({a, b, c}), "roots missed a known root"
print("control: roots finds the three roots of a cubic built from them")

# ---- the facts that the page relies on ----
assert not is_square(5) and not is_square(13)
assert g(X0) == 5
assert pow(p - 5, (p - 1) // 3, p) != 1  # x^3 + 5 has no root: no point of order 2 on Pallas
assert both == 0 and neither == 0 and bad == 0
assert candidates(0)[2] and is_square(g(candidates(0)[0])) and is_square(g(candidates(0)[1]))
assert len(reach(X0)) == 0, "some u gives the kernel's abscissa"
assert zeros == [], "the isogeny's abscissa numerator has a root"
print("hash to the twist: the facts about Pallas's constants hold")
