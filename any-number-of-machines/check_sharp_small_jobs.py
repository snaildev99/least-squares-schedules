#!/usr/bin/env python3
"""Exact checks for SHARP_SMALL_JOBS.md. Standard library only, no floating point
in any decision.

Run:  python -I check_sharp_small_jobs.py          (under a minute)
      python -I check_sharp_small_jobs.py --weak   (only shows that the test for
      Theorem 6 can fail: 0.07 in place of 1/30)

Part 1  The numerical inequalities of the proof of Theorem 6 and of the comparisons.
        Each one says that a polynomial of degree at most 2 in one variable is
        negative (or at most 0) on a whole interval. The exact maximum is taken at an
        end of the interval or at the vertex. Nothing is sampled.
Part 2  The algebra: identities between polynomials in several variables. Both sides
        are expanded and all coefficients are compared, so these checks are complete.
Part 3  TESTS, not proofs: the rearrangements of both proofs are carried out on
        random chains, with whole numbers, and the cost must drop every time.
"""
import random
import sys
from fractions import Fraction as F

count = {"inequalities": 0, "identities": 0}


class Poly:
    """Polynomial with rational coefficients: {tuple of (name, power): coefficient}."""

    def __init__(self, terms=None):
        self.t = {k: v for k, v in (terms or {}).items() if v}

    def __add__(self, o):
        out = dict(self.t)
        for k, v in poly(o).t.items():
            out[k] = out.get(k, 0) + v
        return Poly(out)

    def __mul__(self, o):
        out = {}
        for k1, v1 in self.t.items():
            for k2, v2 in poly(o).t.items():
                e = dict(k1)
                for name, n in k2:
                    e[name] = e.get(name, 0) + n
                k = tuple(sorted(e.items()))
                out[k] = out.get(k, 0) + v1 * v2
        return Poly(out)

    __radd__, __rmul__ = __add__, __mul__

    def __neg__(self):
        return self * -1

    def __sub__(self, o):
        return self + -poly(o)

    def __rsub__(self, o):
        return poly(o) - self

    def put(self, **values):
        """Insert polynomials or numbers for some of the variables."""
        out = Poly()
        for k, v in self.t.items():
            term = poly(v)
            for name, n in k:
                for _ in range(n):
                    term = term * values.get(name, var(name))
            out = out + term
        return out

    def diff(self, name):
        out = Poly()
        for k, v in self.t.items():
            e = dict(k)
            n = e.pop(name, 0)
            if n:
                if n > 1:
                    e[name] = n - 1
                out = out + Poly({tuple(sorted(e.items())): v * n})
        return out


def poly(f):
    return f if isinstance(f, Poly) else Poly({(): F(f)})


def var(name):
    return Poly({((name, 1),): F(1)})


def sq(f):
    return f * f


def maximum(f, lo, hi):
    """Exact maximum on [lo, hi] of a polynomial of degree at most 2 in one variable."""
    c, names = [F(0)] * 3, set()
    for k, v in poly(f).t.items():
        assert len(k) <= 1
        n = k[0][1] if k else 0
        names |= {name for name, _ in k}
        c[n] += v                       # an IndexError here means: degree too high
    assert len(names) <= 1 and lo <= hi
    points = [lo, hi]
    if c[2] < 0 and lo < -c[1] / (2 * c[2]) < hi:
        points.append(-c[1] / (2 * c[2]))
    return max(c[0] + c[1] * x + c[2] * x * x for x in points)


def neg(name, f, lo, hi, strict=True):
    """Check f < 0 (strict) or f <= 0 on the whole interval [lo, hi]."""
    top = maximum(f, lo, hi)
    assert top < 0 or (top == 0 and not strict), ("FAILED", name, top)
    count["inequalities"] += 1
    print("  %-52s max %.6f" % (name, float(top)))


def same(name, f, g):
    """Check that two polynomials are identical."""
    assert not (poly(f) - g).t, ("FAILED", name)
    count["identities"] += 1


# ---------------------------------------------------------------- Part 1

MU, D1 = F(1, 30), F(811, 5000)         # D1 = 0.1622
P_LO, P_HI = F(3, 10), F(1, 3)


def part_1():
    print("Part 1: inequalities on whole intervals")
    p, D = var("p"), var("D")
    plam = 5 * sq(p) - 3 * p + F(1, 2)  # p * Lambda(p)
    lo, hi = P_LO, P_HI

    # (52): inequalities in p, multiplied by p > 0 where Lambda(p) occurs
    neg("Lambda(p) > 0.1622", D1 * p - plam, F(1, 100), F(1))
    neg("Lambda(p) <= 1/6", plam - F(1, 6) * p, lo, hi, False)
    neg("lambda_0 >= 2/15", F(2, 15) * p - (sq(p) - plam), lo, hi, False)
    neg("lambda_0 <= 1/6", (sq(p) - plam) - F(1, 6) * p, lo, hi, False)
    neg("D_0 <= lambda_0 + k", 2 * plam - (1 - 2 * p) * p, lo, hi, False)
    neg("k >= 0", -(1 - 3 * p), lo, hi, False)
    neg("k <= 1/10", (1 - 3 * p) - F(1, 10), lo, hi, False)
    neg("1/10 < 4 mu", poly(F(1, 10) - 4 * MU), lo, hi)
    neg("4 mu <= 2/15", poly(4 * MU - F(2, 15)), lo, hi, False)

    # inequalities in D on [0.1622, 1/3]
    lo, hi = D1, F(1, 3)
    neg("D - mu > 1/10", F(1, 10) - (D - MU), lo, hi)
    neg("4 mu < D", 4 * MU - D, lo, hi)
    neg("case 1, B received: 2/100 < D^2", F(2, 100) - sq(D), lo, hi)
    neg("case 1, only A received: mu^2 + 1/100 < D^2", MU ** 2 + F(1, 100) - sq(D), lo, hi)
    neg("case 1, (59): 8 mu^2 + mu/6 < D^2", 8 * MU ** 2 + MU / 6 - sq(D), lo, hi)
    neg("case 2, f < 0: 8 mu^2 + 0.24 mu < D^2", 8 * MU ** 2 + F(24, 100) * MU - sq(D), lo, hi)
    neg("lambda + k < 0.24", F(4, 10) - D - F(24, 100), lo, hi)
    neg("case 2, f < 0: 13 mu^2 < D^2", 13 * MU ** 2 - sq(D), lo, hi)
    neg("(62): 0.4 mu + 2 mu D + mu^2 < D^2", F(4, 10) * MU + 2 * MU * D + MU ** 2 - sq(D), lo, hi)
    neg("(C), t <= mu", -(D - MU) * (D - 2 * MU), lo, hi)
    neg("(C), t > mu", 4 * MU * D - 5 * MU ** 2 + F(1, 450) - sq(D), lo, hi)
    neg("H = T_0, c <= 0: 2 mu^2 + mu/10 < D^2", 2 * MU ** 2 + MU / 10 - sq(D), lo, hi)
    neg("H = T_0, c > 0", 4 * MU * D - 2 * MU ** 2 + MU / 10 - sq(D), lo, hi)

    # comparisons in section 2
    t = var("t")
    neg("Theorem Q says nothing for mu = 1/30",
        F(1, 36) - 16 * sq(F(1, 3) - t) - (6 * t - 1) * MU - 7 * MU ** 2, F(1, 4), F(1, 3))
    neg("Lambda(p) < 0.202 for 7/25 <= p <= 1/3",
        plam - F(202, 1000) * p, F(7, 25), F(1, 3))
    assert F(7, 6) + F(1, 24) == F(29, 24)


# ---------------------------------------------------------------- Part 2

def part_2():
    print("Part 2: identities")
    p, D, mu, k, z, t, e0, x, e, c, q = map(var, "p D mu k z t e0 x e c q".split())
    lam = p - D

    # Theorem 6
    same("(51)", sq(D) - sq(lam), p * (2 * D - p))
    same("D_0 - L, times p", 2 * (5 * sq(p) - 3 * p + F(1, 2)) - p * (1 - 2 * p),
         (3 * p - 1) * (4 * p - 1))
    u, d = c - x, e - x
    same("row bound, g = 2c", sq(x) - sq(e) - 2 * c * (x - e), d * (2 * u - d))
    same("row bound, g = c + mu", sq(x) - sq(e) - (c + mu) * (x - e), d * (u + mu - e))

    L = lam + k
    low = 2 * (z + mu) * (D - 2 * z - t) + sq(z + mu) + mu * (2 * z + t + L) + sq(z) + sq(z + t) - sq(D)
    full = ((z + 2 * mu) * (D + e0 - 2 * z - t) + sq(z) + sq(z + t) - sq(e0) - sq(D)).put(e0=mu)
    mid, high = full + mu * (2 * z + t + L), full + (2 * mu - z) * (2 * z + t + L)
    same("(A) z <= 0", low.diff("z"), 2 * D - 2 * z)
    same("(A) joint at 0", low.put(z=0), mid.put(z=0))
    base = z * (D - mu) + 2 * mu * D + sq(mu) + mu * L - sq(D)
    same("(A) 0 <= z <= mu, t = 0", mid.put(t=0), base)
    same("(A) 0 <= z <= mu, t = mu", mid.put(t=mu), base + mu * z)
    same("(A) joint at mu", mid.put(z=mu), high.put(z=mu))
    same("(A) z >= mu", high.diff("z"), D - L + mu - 4 * z)
    end_a = 3 * mu * D + mu * L + sq(mu) - sq(D)
    same("(62)", mid.put(t=mu, z=mu), end_a)
    same("(62), second form", end_a.put(k=1 - 3 * p), mu * (1 - 2 * p) + 2 * mu * D + sq(mu) - sq(D))

    low = 2 * (z + mu) * (D - z - q) + sq(z + mu) + mu * (z + lam) + sq(z) + sq(q) - sq(D)
    full = (z + 2 * mu) * (D + mu - z - q) + sq(z) + sq(q) - sq(mu) - sq(D)
    mid, high = full + mu * (z + lam), full + (2 * mu - z) * (z + lam)
    same("(B) z <= 0", low.diff("z"), 2 * (D - q) + mu)
    same("(B) joint at 0", low.put(z=0), mid.put(z=0))
    same("(B) 0 <= z <= mu", mid.diff("z"), D - q)
    same("(B) joint at mu", mid.put(z=mu), high.put(z=mu))
    same("(B) z >= mu", high.diff("z"), D - q - lam - 2 * z + mu)
    same("(B) end", mid.put(z=mu, q=k), end_a + k * (k - 4 * mu))

    full = (z + 2 * mu) * (D + mu - 2 * z - t) + sq(z) + sq(z + t) - sq(mu) - sq(D)
    same("(C)", full, z * (D - 3 * mu) + 2 * mu * D + sq(mu) - sq(D) + t * (z + t - 2 * mu))
    same("(C) t <= mu", 2 * ((D + mu) * (D - 2 * mu) * F(1, 2) + 2 * mu * D - sq(D)),
         -(D - mu) * (D - 2 * mu))

    f = (2 * mu - z) * (2 * z + mu + lam + k) + sq(z) + sq(z + mu)
    same("f < 0, linear in z", f.diff("z").diff("z"), 0)
    same("f < 0, z = mu", f.put(z=mu), 8 * sq(mu) + mu * (lam + k))
    same("f < 0, z = 2 mu", f.put(z=2 * mu), 13 * sq(mu))
    f = (2 * mu - z) * (z + lam) + sq(z)
    same("f < 0, second part, linear in z", f.diff("z").diff("z"), 0)
    same("f < 0, second part, z = mu", f.put(z=mu), 2 * sq(mu) + mu * lam)
    same("f < 0, second part, z = 2 mu", f.put(z=2 * mu), 4 * sq(mu))

    b = var("b")
    f = 2 * (b + mu) * (D - b) + mu * (b + k) + sq(b) - sq(D)
    same("H = T_0, b <= 0", f.diff("b"), 2 * D - 2 * b - mu)
    f = (b + 2 * mu) * (D - b) + mu * (b + k) + sq(b) - sq(D)
    same("H = T_0, b >= 0", f, b * (D - mu) + 2 * mu * D + mu * k - sq(D))
    same("H = T_0, no theta", (b + 2 * mu) * (D - b) + sq(b) - sq(D), (D - b) * (2 * mu - D))

    # Theorem 7
    B, a, v, s, be, w, g, y, ta, S, G, n = map(var, "B a v s be w g y ta S G n".split())
    A = p - B
    ka = 2 * B - p                      # kappa
    K2 = ka * p                         # K^2
    N = 2 * a * v - sq(a) + sq(g) - K2
    u = a + g
    same("K^2", K2, sq(B) - sq(A))
    same("p - 2A = kappa", p - 2 * A, ka)
    same("A + kappa = B", A + ka, B)
    same("row keeps its tail", sq(s - w) - sq(w), s * (s - 2 * w))
    old = sq(B) + sq(v - a)
    same("(67)", sq(v - A) + sq(g) - old, N - 2 * A * v)
    V = be - w
    gain = 2 * V * (s + A - v - be)
    same("(69) tail to H", sq(v + V - A) + sq(s - be), sq(v - A) + sq(s - w) - gain)
    same("(69) at beta = s", gain.put(be=s) - 2 * (s - 2 * w) * (A - v), 2 * w * (A - v))
    same("(69) at beta = s, second step", 2 * G * (A - v) - 2 * A * (G - v), 2 * v * (A - G))
    same("(69) at beta = A", gain.put(be=A) - 2 * A * (s - 2 * w - v), 2 * w * (2 * A - s + v))
    same("case 1, v = a", (N - v * (u - ka)).put(v=a), sq(g) - K2 - a * (g - ka))
    same("case 1, slope in v", (N - v * (u - ka)).diff("v"), a - g + ka)
    same("case 1, g = 0", K2 - A * ka, ka * (p - A))
    same("case 2, L keeps its tail", s.put(s=y + ta) * (y + ta - 2 * w) + sq(ta) - sq(y),
         2 * (y + ta) * (ta - w))
    change = sq(V - A) + sq(s - be) - sq(w) - sq(A)
    same("(72)", change, s * (s - 2 * w) - gain.put(v=0))
    same("(72) at beta = A", gain.put(v=0, be=A) - 2 * A * (s - w), 2 * w * (A - s))
    same("(72) at beta = s", gain.put(v=0, be=s), 2 * A * (s - w))
    phi4 = (s * (s - 2 * w) - 2 * A * (s - w) + sq(A) + sq(v - ta) - old).put(s=y + ta, w=ta)
    Ny = N.put(g=y)
    same("(74) collapses", phi4, Ny - 2 * A * y - 2 * ta * v)
    same("slope in w", (A - y) * (a + y - ka) - y * (p - a - y), -A * (y - a + ka))
    same("N <= y(u - kappa)", y * (a + y - ka) - Ny.put(v=a), a * (y - a) + ka * (p - y))
    same("strictness", (sq(S - A) - sq(B)).diff("B"), 2 * (S - p))
    print("  all expanded and compared")


# ---------------------------------------------------------------- Part 3

def column(rng, low, lam, mu):
    """A random exposed column as in section 4: a hole alpha with low <= alpha <= lam and
    small jobs, all <= mu and larger than the deviation e. Often the small jobs are equal
    and e is just below their size. That is the critical case."""
    r = rng.choice([mu, mu, mu, rng.randint(1, mu), rng.randint(mu // 2, mu)])
    al = rng.choice([low, lam, rng.randint(low, lam)])
    if rng.random() < 0.7:                          # e = r - 1 if alpha = 1 mod r
        critical = [y for y in (al + (1 - al) % r, al - (al - 1) % r) if low <= y <= lam]
        al = rng.choice(critical or [al])
    n = (al + r - 1) // r                           # now 0 <= n r - alpha < r
    if rng.random() < 0.1:
        n = rng.randint(0, n)                       # a lower load
    jobs, e = [r] * n, n * r - al
    if n > 1 and rng.random() < 0.3:                # make the sizes uneven
        for _ in range(n):
            a, b = rng.randrange(n), rng.randrange(n)
            d = min(mu - jobs[a], jobs[b] - max(e, 0) - 1)
            if a != b and d > 0:
                d = rng.randint(0, d)
                jobs[a] += d
                jobs[b] -= d
    assert low <= al <= lam and all(max(e, 0) < y <= mu for y in jobs)
    return al, jobs


def chain(rng, unit, p, lam, al0, sizes=()):
    """Loose jobs and steps of a random chain as in Lemma C (weights left out)."""
    low = max((unit - al0 + 1) // 2, unit - al0 - unit // 2)
    a1 = rng.randint(low, min(unit // 2, unit - al0 - p))
    z, steps = [a1, unit - al0 - a1], []
    size = rng.choice([lam, lam, max(1, lam // 3), max(1, lam // 10), *sizes])
    for i in (0, 1):
        while z[i] > unit - 2 * p:
            s = min(rng.choice([size, rng.randint(1, size)]), z[i] - p)
            steps.append(s)
            z[i] -= s
    rng.shuffle(steps)
    return z, steps


def test_6(rng, unit=3 * 10 ** 6, mu=10 ** 5):
    """One random chain for Theorem 6. Returns the change of the cost."""
    p = rng.choice([unit // 3, 3 * unit // 10, rng.randint(3 * unit // 10, unit // 3)])
    k = unit - 3 * p
    D = (p * p + k * k) // (2 * p) + 1              # just above Lambda(p)
    assert p * (2 * D - p) > k * k
    lam = p - D
    first_is_H = rng.random() < 0.1
    al0, pile = (lam, []) if first_is_H else column(rng, 0, lam, mu)
    z, steps = chain(rng, unit, p, lam, al0, (mu, mu, mu // 2, mu // 10))
    old, rows, a = D * D + (0 if first_is_H else (sum(pile) - al0) ** 2), [], -lam
    h_row = rng.randrange(len(steps)) if steps and not first_is_H and rng.random() < 0.2 else -1
    for j, s in enumerate(steps):
        if j == h_row:
            a += s
            continue
        al, small = column(rng, s, lam, mu)
        e = sum(small) - al
        old += e * e
        rows.append([e + s, small])
    spots = [p + sum(z) - unit] + ([] if first_is_H else [a])
    rng.shuffle(pile)
    for r in pile:
        spots[spots.index(min(spots))] += r
    while rows:
        row, low = max(rows, key=lambda y: y[0]), min(spots)
        if row[0] <= 0 or row[0] <= low + mu:
            break
        r = row[1].pop(rng.randrange(len(row[1])))
        row[0] -= r
        spots[spots.index(low)] += r
    return sum(y * y for y in spots) + sum(y[0] ** 2 for y in rows) - old


def test_7(rng, unit=3 * 10 ** 6):
    """One random chain for Theorem 7. Returns the least change of the cost."""
    p = rng.choice([unit // 3, 3 * unit // 10, rng.randint(unit // 4 + 1, unit // 3)])
    eps = rng.choice([0, 0, unit // 50, rng.randint(0, unit // 10)])
    r = max(0, unit - 3 * p - eps)
    B = (p * p + r * r) // (2 * p) + 1
    A = p - B
    lam = A - eps
    if lam <= 0:
        return None
    al0 = rng.choice([0, lam, rng.randint(0, lam)])
    z, steps = chain(rng, unit, p, lam, al0)
    a = al0 + eps
    v = rng.choice([0, a, rng.randint(0, a)])
    rows = []
    for s in steps:
        be = rng.choice([s, lam, rng.randint(s, lam)]) + eps
        rows.append((s, be, rng.choice([0, be, rng.randint(0, be), min(be, s // 2)])))
    K2, g, n = B * B - A * A, p - a, 0
    while g > 0 and g * g > K2:                     # first prefix with g <= K
        g -= rows[n][0]
        n += 1

    def change(used, g, to_H, to_triple):
        """Tails of T_0 (index -1) and of rows go to H or the triple, or stay."""
        size = lambda j: v if j < 0 else rows[j][1] - rows[j][2]
        cost = sum(x * x for x in (sum(map(size, to_H)) - A, sum(map(size, to_triple)) + g))
        for j, (s, be, w) in enumerate(rows[:used]):
            cost += (s - be if j in to_H else s - w) ** 2 - w * w
        return cost - B * B - (v - a) ** 2

    def best_row(used):
        j = max(range(used), key=lambda j: rows[j][0] - 2 * rows[j][2])
        return [j] if rows[j][0] > 2 * rows[j][2] else []

    if g >= 0:
        return min(change(n, g, [-1], []), change(n, g, [-1] + best_row(n), []))
    i, before = best_row(n - 1), g + rows[n - 1][0]
    return min(change(n - 1, before, [-1], []), change(n - 1, before, [-1] + i, []),
               change(n, g, [-1] + i, []), change(n, g, [n - 1], [-1]))


def part_3(number=20000):
    print("Part 3: random tests (not a proof)")
    for name, test in (("Theorem 6", test_6), ("Theorem 7", test_7)):
        rng, done, worst = random.Random(1), 0, None
        while done < number:
            change = test(rng)
            if change is None:
                continue
            assert change < 0, ("FAILED", name, change)
            worst = change if worst is None else max(worst, change)
            done += 1
        print("  %s: %d chains, the cost dropped every time" % (name, done))


def weak(number=20000):
    """The test for Theorem 6 with 0.07 in place of 1/30. Here failures are expected."""
    rng = random.Random(1)
    bad = sum(test_6(rng, mu=210000) >= 0 for _ in range(number))
    print("0.07 in place of 1/30: on %d of %d chains the cost does not drop" % (bad, number))


if __name__ == "__main__":
    if sys.argv[1:] == ["--weak"]:
        weak()
        sys.exit()
    if sys.argv[1:]:
        sys.exit("the only option is --weak")
    part_1()
    part_2()
    part_3()
    print("All checks passed: %d inequalities, %d identities."
          % (count["inequalities"], count["identities"]))
