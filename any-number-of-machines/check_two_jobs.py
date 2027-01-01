#!/usr/bin/env python3
"""Exact checks for TWO_JOBS.md. Standard library only, exact numbers only.
Run:  python -I check_two_jobs.py        (well under a minute)

No proof in TWO_JOBS.md needs a computer. This program checks three things.
Part 1: the formulas for the change of the sum of squares. Each side is a
        polynomial of degree at most 2 in every variable. Two such polynomials
        are equal if they agree at all points with coordinates 0, 1, 2. So
        part 1 proves these formulas.
Part 2: the weights and the shapes of the columns in section 4, for all integer
        sizes with X = 7k and bins below 6k, k = 2..8. This is only a test.
Part 3: the lemmas of sections 3 and 5 on least-squares schedules (at most 10 per
        instance) of random small instances. This is only a test.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random


# ---------------------------------------------------------------- part 1

def same(name, n, f, g):
    for v in product(range(3), repeat=n):
        assert f(*v) == g(*v), (name, v)
    print("  formula ok:", name)


def change(old, new):
    assert sum(old) == sum(new)
    return sum(b * b for b in new) - sum(a * a for a in old)


def phi(K, w, spread, v):
    return K * w + v * (v - spread - w)


def part1():
    print("Part 1: formulas")
    same("Lemma E", 5,
         lambda X, e, t, dl, v: change((X, X - e, t), (X - dl, X - e + dl - v, t + v)),
         lambda X, e, t, dl, v: 2 * phi(dl, dl - e, X - t, v))
    same("Three-Cycle Lemma, first part", 5,
         lambda X, L, M, dl, c: change((X, L, M), (X - dl, L - c, M + dl + c)),
         lambda X, L, M, dl, c: 2 * (dl + c) * (dl + c - X + M) - 2 * c * (L - X + dl))
    same("Three-Cycle Lemma, second part", 7,
         lambda X, L, M, t, dl, c, v:
         change((X, L, M, t), (X - dl, L - c, M + dl + c - v, t + v)),
         lambda X, L, M, t, dl, c, v:
         2 * phi(dl + c, dl + c - X + M, X - t, v) - 2 * c * (L - X + dl))
    same("value of phi at v = spread - K + w", 3,
         lambda K, w, s: phi(K, w, s, s - K + w), lambda K, w, s: -K * (s - K))
    same("value of phi at v = spread", 3,
         lambda K, w, s: phi(K, w, s, s), lambda K, w, s: -(s - K) * w)
    # v = spread + (1 - K/spread) w, multiplied by spread^2
    same("value of phi at v = spread + (1 - K/spread) w", 3,
         lambda K, w, s: s * s * K * w + (s * s + (s - K) * w) * ((s - K) * w - s * w),
         lambda K, w, s: -K * (s - K) * w * w)
    # Pair Lemma: deviations (load minus 1); D = p - lam
    main = lambda lam, p, a: 2 * lam * p - 2 * a * (p - a)
    same("Pair Lemma, no dust moved", 5,
         lambda lam, p, a, e, f: change((p - lam, e, f), (-lam, e + p - a, f + a)),
         lambda lam, p, a, e, f: main(lam, p, a) + 2 * e * (p - a) + 2 * f * a)
    same("Pair Lemma, dust of one column moved", 6,
         lambda lam, p, a, k, R, f:
         change((p - lam, k + R, f), (R - lam, k + p - a, f + a)),
         lambda lam, p, a, k, R, f:
         main(lam, p, a) + 2 * k * (p - a) + 2 * f * a - 2 * R * (lam + k))
    same("Pair Lemma, dust of both columns moved", 8,
         lambda lam, p, a, k, R, k2, R2, d:
         change((p - lam, k + R, k2 + R2, -d), (R - lam, k + p - a, k2 + a, R2 - d)),
         lambda lam, p, a, k, R, k2, R2, d:
         main(lam, p, a) + 2 * k * (p - a) + 2 * k2 * a - 2 * R * (lam + k) - 2 * R2 * (d + k2))


# ---------------------------------------------------------------- part 2

def lists(lo, cap, top):
    """Non-increasing lists of integers from lo to top with sum at most cap."""
    yield ()
    for a in range(min(cap, top), lo - 1, -1):
        for rest in lists(lo, cap - a, a):
            yield (a,) + rest


def part2():
    print("Part 2: weights and shapes on integer grids")
    F = Fraction
    bins_seen = cols_seen = exchanges = 0
    for k in range(2, 9):
        low = (3 * k + 1) // 2                       # spread at least 3X/14 = 3k/2
        all_bins = list(lists(low, 6 * k - 1, 6 * k - 1))
        all_cols = list(lists(low, 7 * k, 7 * k))
        for p in range(low, 2 * k + 1):
            h = 7 * k - p
            for s in range(low, p + 1):              # s is the spread
                w1 = lambda a: F(0) if a < s else F(1, 4) if a < p else F(3, 8) if a < 3 * k \
                    else F(5, 8) if a < h else F(1)
                w2 = lambda a: F(0) if a < p else F(1, 2) if a < h else F(1)
                w3 = lambda a: F(0) if 2 * a < 3 * k else F(1, 3) if a < 3 * k \
                    else F(2, 3) if a < h else F(1)
                W = [[w(a) for a in range(7 * k + 1)] for w in (w1, w2, w3)]
                assert [w[h] + w[p] for w in W] == [F(11, 8), F(3, 2), F(4, 3)]
                for b in all_bins:
                    bins_seen += 1
                    assert sum(W[2][a] for a in b) <= 1
                    if sum(a >= p for a in b) <= 2:
                        assert sum(W[0][a] for a in b) <= 1 and sum(W[1][a] for a in b) <= 1
                first, second = set(), set()
                for c in all_cols:
                    if c and c[-1] < s:
                        continue
                    total = sum(c)
                    if any(sum(q) < p and total - sum(q) < h
                           for r in range(len(c) + 1) for q in combinations(c, r)):
                        continue                     # excluded by (6)
                    cols_seen += 1
                    medium = [a for a in c if a < p]
                    if sum(W[0][a] for a in c) < 1 or sum(W[2][a] for a in c) < 1:
                        assert len(c) == 2 and p <= c[1] <= c[0] < 3 * k
                        first.add(c)
                    if sum(W[1][a] for a in c) < 1 or (len(c) - len(medium) <= 1 and c[0] < h):
                        assert len(medium) >= 2
                    if len(medium) >= 2:
                        second.update((x, y) for i, x in enumerate(medium)
                                      for j, y in enumerate(medium) if i != j)
                for a, b in first:
                    for v1, v2 in second:
                        exchanges += 1
                        assert p - s < a - v2 <= v1 and b < 7 * k - p - v2
    print("  bins: %d, columns: %d, exchanges: %d, all as claimed" % (bins_seen, cols_seen, exchanges))


# ---------------------------------------------------------------- part 3

def optimal(jobs, m):
    """All least-squares schedules, up to the order of the machines."""
    best, found = [None], []
    load, cols = [0] * m, [[] for _ in range(m)]

    def go(i, used, squares):
        if best[0] is not None and squares > best[0]:
            return
        if i == len(jobs):
            if best[0] is None or squares < best[0]:
                best[0] = squares
                found.clear()
            found.append([tuple(c) for c in cols])
            return
        b = jobs[i]
        for j in range(min(m, used + 1)):
            extra = 2 * load[j] * b + b * b
            load[j] += b
            cols[j].append(b)
            go(i + 1, max(used, j + 1), squares + extra)
            cols[j].pop()
            load[j] -= b

    go(0, 0, 0)
    return found


def splits(c):
    """All pairs (total of a subset, list of the other jobs)."""
    for mask in range(1 << len(c)):
        yield (sum(a for i, a in enumerate(c) if mask >> i & 1),
               [a for i, a in enumerate(c) if not mask >> i & 1])


def test_schedule(x, n):
    loads = [sum(c) for c in x]
    X, t = max(loads), min(loads)
    s = X - t                                        # the spread
    if s == 0:
        return
    i0 = loads.index(X)
    P = x[i0]
    others = [c for i, c in enumerate(x) if i != i0]
    sigmas = {a for a, rest in splits(P) if a and rest}
    parts = [list(splits(c)) for c in others]
    for sg in sigmas:
        for i, T in enumerate(others):
            L = sum(T)
            for a, rest in parts[i]:
                if a >= sg:
                    continue
                n["Corollary E1"] += 1
                inside = list(rest)
                small = sum(b for b in inside if b < s)
                assert a + small < sg and L - a - small >= X - sg
                dl = sg - a
                if dl < s:
                    w = dl - (X - L)
                    assert w >= 0
                    for v in rest:
                        n["Lemma E"] += 1
                        assert v >= s
                        if w:
                            n["Lemma E, sharper form"] += 1
                            assert s * (v - s) > (s - dl) * w
                for u, _ in splits(rest):
                    for j, T2 in enumerate(others):
                        if j == i:
                            continue
                        for g, rest2 in parts[j]:
                            d = g - u
                            if not sg - s < d <= a:
                                continue
                            K = sg - d
                            w = K - (X - sum(T2))
                            n["Three-Cycle Lemma"] += 1
                            assert w >= 0
                            for v in rest2:
                                assert v >= s
                                if w:
                                    n["Three-Cycle Lemma, sharper form"] += 1
                                    assert s * (v - s) > (s - K) * w
    # Pair Lemma, with every integer strictly between t and X in the role of 1
    for unit in range(t + 1, X):
        D = X - unit
        cores = [[a for a in c if a > D] for c in others]
        for p in set(P):
            lam = p - D
            assert lam > 0
            for c, core in zip(others, cores):
                assert sum(core) - unit >= -lam and sum(c) - sum(core) < p
            for i, j in product(range(len(others)), repeat=2):
                if i == j:
                    continue
                k1, k2 = (max(sum(cores[q]) - unit, 0) for q in (i, j))
                for g1, g2 in product({a for a, _ in splits(cores[i])},
                                      {a for a, _ in splits(cores[j])}):
                    for a in (g1 - g2, g1 - g2 + p):
                        if 0 <= a <= p:
                            n["Pair Lemma"] += 1
                            assert a * (p - a) <= lam * p + k1 * (p - a) + k2 * a


def part3():
    print("Part 3: least-squares schedules of random small instances")
    rnd, n = Random(2026), Counter()
    for _ in range(8000):
        m = rnd.choice((3, 3, 4))
        top = rnd.choice((6, 12, 30))
        low = rnd.randint(1, top // 3)
        jobs = [rnd.randint(low, top) for _ in range(rnd.randint(m + 1, 8))]
        if rnd.random() < 0.3:
            jobs[:2] = [rnd.randint(1, max(1, top // 6)) for _ in range(2)]
        n["instances"] += 1
        for x in optimal(sorted(jobs, reverse=True), m)[:10]:
            n["schedules"] += 1
            test_schedule(x, n)
    for key in n:
        print("  %s: %d" % (key, n[key]))
    print("  no violation")


if __name__ == "__main__":
    part1()
    part2()
    part3()
    print("All checks passed.")
