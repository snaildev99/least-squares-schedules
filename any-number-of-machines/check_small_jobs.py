#!/usr/bin/env python3
"""Exact check of the numerical inequalities used in SMALL_JOBS.md.

Standard library only, fractions only, no floating point in any decision.
Run:  python -I check_small_jobs.py        (a few seconds at most)

Every inequality has the form "f < 0 (or f <= 0) on an interval", where f is a
polynomial of degree at most 2 in one variable. The largest value of such an f on
an interval is taken at an end of the interval, or at the vertex if f is concave.
So the program computes the exact maximum over the WHOLE interval; nothing is
sampled. A square of a maximum of two numbers >= 0 is handled by checking both.
"""
from fractions import Fraction as F
from itertools import product

count = 0


class Poly:
    """A polynomial with rational coefficients, constant term first."""

    def __init__(self, *coeffs):
        self.c = [F(x) for x in coeffs]

    def __add__(self, other):
        a, b = self.c, poly(other).c
        n = max(len(a), len(b))
        return Poly(*[(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])

    def __mul__(self, other):
        a, b = self.c, poly(other).c
        out = [F(0)] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i + j] += x * y
        return Poly(*out)

    __radd__, __rmul__ = __add__, __mul__

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + -poly(other)

    def __rsub__(self, other):
        return poly(other) - self

    def __call__(self, x):
        return sum(k * x ** i for i, k in enumerate(self.c))


def poly(f):
    return f if isinstance(f, Poly) else Poly(f)


def sq(f):
    return f * f


def maximum(f, lo, hi):
    """Exact maximum on [lo, hi] of a polynomial of degree at most 2."""
    c = poly(f).c + [F(0)] * 3
    assert lo <= hi and not any(c[3:])
    points = [lo, hi]
    if c[2] < 0 and lo < -c[1] / (2 * c[2]) < hi:
        points.append(-c[1] / (2 * c[2]))
    return max(poly(f)(x) for x in points)


def check(name, f, lo, hi, strict=True, show=False):
    """Check f < 0 (strict) or f <= 0 on the whole interval [lo, hi]."""
    global count
    top = maximum(f, lo, hi)
    assert top < 0 or (top == 0 and not strict), (name, top)
    count += 1
    if show:
        print("  %-34s maximum %.6f" % (name, float(top)))
    return top


X = Poly(0, 1)  # the variable (p, q or D, as the case may be)


def theorem_3():
    """Section 4. mu = 2/25 and 1/5 <= D <= 1/3."""
    print("Theorem 3")
    mu, lo, hi = F(2, 25), F(1, 5), F(1, 3)
    check("D - mu > mu", 2 * mu - X, lo, hi)
    # Sub-case 1: -(D - e2)^2/2 + 3 mu^2/4 with D - e2 > D - mu > 0
    check("sub-case 1", -sq(X - mu) * F(1, 2) + F(3, 4) * mu ** 2, lo, hi, show=True)
    # Sub-case 2: e - e2 > 1/4 - D/4 - mu/2 > 0
    low = F(1, 4) - X * F(1, 4) - mu / 2
    check("sub-case 2, e - e2 > 0.126", F(63, 500) - low, lo, hi)
    check("sub-case 2", -F(63, 500) ** 2 / 2 + mu ** 2 / 2, lo, hi, show=True)
    # Sub-cases 3 and 4: cost at most 6/225
    check("sub-cases 3 and 4, 6/225 < D^2", F(6, 225) - sq(X), lo, hi, show=True)
    check("sub-case 4, 1/15 < mu", F(1, 15) - mu, lo, hi)
    # Sub-case 3, formula (27): the variable is q
    check("(27), q <= 1/3", F(2, 225) - X * (F(2, 5) - X), F(4, 15), F(1, 3), show=True)
    check("(27), q >= 1/3", F(2, 225) - X * (F(2, 5) - X) - 2 * (2 * X - F(2, 3)) * (X - F(1, 5)),
          F(1, 3), F(2, 5), show=True)


def theorem_4():
    """Section 6. The variable is p."""
    kappa, L, r = F(1, 4) - X * F(1, 2), 2 * X - F(1, 2), 1 - 3 * X
    # name, interval of p, D0, mu, c, row bound b0, stop value q0, most counted rows k0
    table = [
        ("i", F(3, 10), F(1, 3), F(1, 5), F(2, 25), F(1, 50), kappa, kappa, 3),
        ("ii", F(29, 100), F(3, 10), F(1, 5), F(2, 25), F(1, 50), L, r, 2),
        ("iii", F(7, 25), F(3, 10), F(1, 5), F(1, 15), F(1, 100), L, r, 2),
        ("iv", F(27, 100), F(7, 25), F(83, 400), F(9, 200), F(1, 100), L, r, 2),
    ]
    for name, lo, hi, D0, mu, c, b0, q0, k0 in table:
        print("Theorem 4, line (%s)" % name)
        lam = X - D0          # the largest possible lambda
        A = lam + c
        old = (D0 - c) ** 2   # the old cost is at least this
        tau = [q0 - c, poly(mu)]     # tau = max of these two
        rho = [b0 - c, poly(mu)]     # rho = max of these two

        def ck(label, f, strict=True):
            return check(label, f, lo, hi, strict)

        # (31), (32) and the counting of the rows in (35)
        ck("2 mu < D0", 2 * mu - D0)
        ck("q0 < D0", q0 - D0)
        ck("b0 <= q0", b0 - q0, False)
        ck("b0 - c >= 1/100", F(1, 100) - (b0 - c), False)
        ck("mu >= 1/100", F(1, 100) - mu, False)
        ck("q0 - lambda >= c - mu", c - mu - (q0 - lam), False)
        ck("q0 - 2c + mu - lambda >= -1/100", -F(1, 100) - (q0 - 2 * c + mu - lam), False)
        ck("lambda/2 <= mu", lam * F(1, 2) - mu, False)
        ck("1 - 3p <= q0", r - q0, False)
        if name == "i":
            ck("1/2 - 2 kappa <= 1 - 2p", F(1, 2) - 2 * kappa - (1 - 2 * X), False)
            ck("1/2 - p - kappa <= kappa", F(1, 2) - X - 2 * kappa, False)

        worst = {}

        def note(case, f):
            worst[case] = max(worst.get(case, -1), ck(case, f))

        # Case I
        for v in range(k0 + 1):
            for t in tau:
                f = sq(A - v * c) + v * sq(b0 - c) + sq(t)
                note("(40)", f - old)
            if name == "i":   # here tau = mu; the polynomials printed in the text
                f = sq(A - v * c) + v * sq(b0 - c) + mu ** 2
                print("  (40), v=%d: %s, maximum %.6f"
                      % (v, " ".join(map(str, f.c)), float(maximum(f, lo, hi))))
        for v in range(k0):
            f = sq(A - v * c) + (v + 1) * sq(b0 - c) + sq(lam * F(1, 2))
            note("(41)", f - old)
            if name == "i":
                print("  (41), v=%d: %s, maximum %.6f"
                      % (v, " ".join(map(str, f.c)), float(maximum(f, lo, hi))))
        # Case II
        for t in tau:
            note("(42), n = 1", sq(t) - old)
        for t, s in product(tau, rho):
            note("(42)", sq(t) + (k0 + 1) * sq(s) - old)
        for n in range(2, k0 + 3):
            for s in rho:
                note("(44)", -F(n - 1, n) * (D0 - mu) ** 2 + F(n, 4) * sq(s))
        if name != "i":       # in line (i) q0 = b0 and case II.3 is empty
            for n1 in range(1, k0 + 2):
                for t, s in product([q0, poly(c + mu)], rho):
                    g = (D0 - t) * ((1 - F(1, n1)) * D0 - 2 * mu + (1 + F(1, n1)) * t)
                    note("(46)", F(n1, 4) * sq(s) - g)
        for case, top in worst.items():
            print("  %-12s margin %.6f" % (case, float(-top)))


def theorem_5():
    """Section 7. The variable is p, 7/25 <= p <= 1/3, B0 = 101/500."""
    print("Theorem 5")
    lo, hi, B0 = F(7, 25), F(1, 3), F(101, 500)
    A, r = X - B0, 1 - 3 * X
    w = F(9, 50) - F(9, 10) * (X - lo)
    check("2A < p", 2 * A - X, lo, hi)
    check("A < B0", A - B0, lo, hi)
    check("r < B0", r - B0, lo, hi)
    check("r < omega", r - w, lo, hi)
    check("omega < p", w - X, lo, hi)
    for name, f in [
        ("(E1)", sq(A) + sq(X) * F(1, 8) - B0 ** 2),
        ("(E2)", 2 * sq(A) - F(7, 8) * B0 ** 2),
        ("(E3)", sq(A) + sq(w) + sq(X - w) * F(1, 8) - B0 ** 2),
        ("(E4)", sq(A) - sq(w) + 2 * w * r + A * (X - w) - B0 ** 2),
    ]:
        check(name, f, lo, hi, show=True)


def comparison():
    """Section 2: Theorem Q of the first note with t = 1/3."""
    psi = X + 7 * sq(X)
    assert psi(F(1, 42)) == F(1, 36)
    assert F(7, 6) + F(3, 2) * F(1, 36) == F(29, 24)
    assert F(7, 6) + F(3, 2) * psi(F(1, 52)) < F(6, 5) < F(7, 6) + F(3, 2) * psi(F(1, 51))
    assert F(483, 400) < F(29, 24) and F(483, 400) == 1 + F(83, 400)
    print("Comparison with Theorem Q: checked")


if __name__ == "__main__":
    theorem_3()
    theorem_4()
    theorem_5()
    comparison()
    print("All %d inequalities verified." % count)
