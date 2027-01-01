#!/usr/bin/env python3
"""Exact checks for THIRD_JOB.md. Standard library only, exact fractions only.

Run:  python -I check_third_job.py        (less than a minute)

Part 1 is a part of the proofs of Theorems Z2 and Z3. It proves the inequalities
        of Lemma Z7 in two variables S and r, and the inequalities in one variable
        that are evaluated at end points.
Part 2 is only a test of Theorem Z1. It builds random chains, carries out the
        rearrangements of section 4 with the true loads and looks at the change.
Part 3 is only a test of Theorems Z2 and Z3. It builds random chains with
        single small jobs, follows the rules of section 5 and computes the exact
        expected change.
"""
import sys
from fractions import Fraction as F
from itertools import product
from math import factorial
from random import Random

# ---------------------------------------------------------------- part 1
# A polynomial in S and r is a dictionary {(i, j): coefficient of S^i r^j}.


def add(*ps):
    out = {}
    for p in ps:
        for k, v in p.items():
            out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v}


def mul(p, q):
    out = {}
    for (a, b), v in p.items():
        for (c, d), w in q.items():
            out[a + c, b + d] = out.get((a + c, b + d), 0) + v * w
    return {k: v for k, v in out.items() if v}


def num(c):
    return {(0, 0): F(c)} if c else {}


def times(c, p):
    return mul(num(c), p)


def value(p, x, y):
    return sum((v * x ** a * y ** b for (a, b), v in p.items()), F(0))


S, R = {(1, 0): F(1)}, {(0, 1): F(1)}


def bernstein_max(p, tri):
    """The largest Bernstein coefficient of p on a triangle. On the triangle p is a
    weighted mean of these coefficients, so p is at most this number."""
    n = max([a + b for a, b in p] + [0])

    def step(f, line):
        g = {}
        for (i, j, k), v in f.items():
            for key, c in (((i + 1, j, k), line[0]), ((i, j + 1, k), line[1]),
                           ((i, j, k + 1), line[2])):
                g[key] = g.get(key, 0) + v * c
        return g

    xs, ys, ones = [t[0] for t in tri], [t[1] for t in tri], [1, 1, 1]
    total = {(i, j, n - i - j): F(0) for i in range(n + 1) for j in range(n + 1 - i)}
    for (a, b), v in p.items():
        f = {(0, 0, 0): v}
        for line, times_ in ((xs, a), (ys, b), (ones, n - a - b)):
            for _ in range(times_):
                f = step(f, line)
        for k, w in f.items():
            total[k] += w
    return max(w * factorial(i) * factorial(j) * factorial(k) / F(factorial(n))
               for (i, j, k), w in total.items())


def at_most_zero(p, polygon):
    """Proves p <= 0 on a convex polygon. Returns the number of triangles."""
    todo = [(polygon[0], polygon[i], polygon[i + 1]) for i in range(1, len(polygon) - 1)]
    count = 0
    while todo:
        tri = todo.pop()
        count += 1
        if bernstein_max(p, tri) <= 0:
            continue
        for corner in tri:
            assert value(p, *corner) <= 0, ('FALSE at', corner)
        assert count < 20000, 'undecided'

        def size(t):
            return (t[0][0] - t[1][0]) ** 2 + (t[0][1] - t[1][1]) ** 2
        a, b, c = max((tri, tri[1:] + tri[:1], tri[2:] + tri[:2]), key=size)
        m = ((a[0] + b[0]) / 2, (a[1] + b[1]) / 2)
        todo += [(a, m, c), (m, b, c)]
    return count


def cut(polygon, p):
    """The part of a convex polygon where the linear polynomial p is >= 0."""
    out = []
    for i, c in enumerate(polygon):
        last = polygon[i - 1]
        u, v = value(p, *last), value(p, *c)
        if u * v < 0:
            s = u / (u - v)
            out.append((last[0] + s * (c[0] - last[0]), last[1] + s * (c[1] - last[1])))
        if v >= 0:
            out.append(c)
    return out


def excess(n, beta, m0, y, f):
    """The two polynomials whose maximum is E (section 5.6)."""
    g = times(2, mul(R, add(num(1), times(-1, R), y)))
    b = add(g, times(-2, mul(R, R)))
    SS = mul(S, S)
    if n == 4:
        return [add(f, times(-4 * beta, mul(S, g)), times(6 * beta ** 2, mul(SS, b)))]
    first = add(f, times(-3 * beta, mul(S, g)),
                times(3 * beta ** 2, mul(SS, add(b, times(-2 * m0, R)))))
    cube = times(beta ** 3, mul(mul(SS, S), add(times(6, mul(R, R)), times(-1, g))))
    return [first, add(first, cube)]


# In this program m is the number "r bar" of the note, m0 is r_0 and w is epsilon.
#        name  theorem  rho     beta             n  m from         m to           m0
TABLE = (('P1', 'Z2', F(1, 2), F(1, 2), 3, F(0), F(1, 6), F(0),
          F(0), F(-1, 2), F(0)),                       # alpha, eta, sigma
         ('P2', 'Z2', F(1, 2), F(1, 2), 3, F(1, 6), F(9, 25), F(1, 6),
          F(7, 50), F(-3, 2), F(1, 200)),
         ('P3', 'Z2', F(1, 2), F(1, 2), 3, F(9, 25), F(2, 5), F(1, 4),
          F(37, 200), F(-17, 10), F(9, 1000)),
         ('Q1', 'Z3', F(1, 4), F(3819, 10000), 3, F(0), F(67, 1000), F(0),
          F(0), F(-157, 1000), F(0)),
         ('Q2', 'Z3', F(1, 4), F(3819, 10000), 4, F(67, 1000), F(963, 10000), F(0),
          F(37, 2500), F(-3, 5), F(1, 20000)),
         ('Q3', 'Z3', F(1, 4), F(3819, 10000), 3, F(963, 10000), F(1, 4), F(963, 10000),
          F(121, 2000), F(-22, 25), F(3, 1250)))


def part1():
    print('Part 1: the inequalities of section 5')
    minus = lambda p, q: add(p, times(-1, q))
    for name, theorem, rho, beta, n, lo, hi, m0, alpha, eta, sigma in TABLE:
        w, theta = rho / 3, 2 * rho / 3
        y0 = times(F(1, 2), add(num(theta), S))
        keep = mul(S, minus(times(2, R), S))
        own = add(mul(S, R), times(F(1, 4), mul(R, R)))
        # case: (y, f, conditions ">= 0" that describe the domain, allowed excess)
        cases = {
            'cheap': (y0, times(theta, S), [minus(R, y0)], F(0)),
            'middle': (R, keep, [minus(R, S), add(minus(S, R), num(w))], F(0)),
            'own': (R, own, [minus(S, R)], F(0)),
            'jump': (R, mul(S, S), [minus(S, R), add(minus(R, S), num(w)), add(R, num(-w))], F(0)),
            'short': (R, keep, [add(minus(R, S), num(-w))], sigma),
            'long, S <= r': (R, keep, [minus(R, S), add(S, num(-theta))], -sigma),
            'long, S >= r': (R, own, [minus(S, R), add(S, num(-theta))], -sigma),
        }
        used = []
        for y, f, conditions, extra in cases.values():
            domain = [(F(0), F(0)), (F(1), F(0)), (F(1), rho), (F(0), rho)]
            for c in conditions:
                domain = cut(domain, c)
            assert len(domain) >= 3
            bound = add(times(alpha, S), times(eta, mul(S, R)), num(extra))
            used.append(sum(at_most_zero(minus(e, bound), domain)
                            for e in excess(n, beta, m0, y, f)))
        assert alpha * theta >= sigma and m0 <= lo
        ends = [alpha / beta + 3 * sigma + eta * m / beta + n * (n - 1) * m * m for m in (lo, hi)]
        assert max(ends) <= 0
        print('  (%s) for Theorem %s: proved with %s triangles; totals at the ends %.5f and %.5f'
              % (name, theorem, '+'.join(map(str, used)), *map(float, ends)))
    beta = TABLE[3][3]
    assert (1 / beta - F(3, 2)) ** 2 >= F(5, 4) and 1 / beta > F(3, 2)
    print('  1/beta is at least (3 + sqrt 5)/2')
    # the end points used for two random jobs
    f = lambda s: F(1, 16) - s / 6 + s * s / 8
    k = F(711, 1000)
    assert k * k / 8 <= F(633, 10000) and max(f(k), f(F(1))) <= F(209, 10000)
    assert F(5, 12) + F(633, 10000) <= F(12, 25)
    assert F(5, 12) + F(1, 36) + F(209, 10000) <= F(12, 25) == 2 * F(2, 5) * F(3, 5)
    g = lambda s: s * s / 8 - s / 6 + F(1, 36)
    assert g(F(1, 2)) < 0 and g(F(2, 3)) < 0 and F(1, 16) - F(1, 9) + F(1, 36) < 0
    # -7/8 s^2 + 5/6 s - 2/9 has negative discriminant
    assert F(5, 6) ** 2 - 4 * F(7, 8) * F(2, 9) < 0
    print('  numbers in section 5.5 ok')


# ---------------------------------------------------------------- part 2
# Unit C/6, all numbers are deviations (load minus 6), and D = 1.
# A chain: d, hole a and bundle v of T0, and for both branches the position z of
# the first loose job and the rows (position, hole, bundle). light says where the
# least loaded column is: 'apart', 'T0', or (branch, row).

def random_chain(rnd):
    q = rnd.choice((4, 6, 8, 12, 20, 30, 60))
    pick = lambda lo, hi: rnd.choice((lo, hi, lo + (hi - lo) * F(rnd.randint(0, q), q)))
    half, one = F(1, 2), F(1)
    d = pick(half, one)

    def fill(hole, cap):
        """a bundle for this hole, or None"""
        lo, hi = max(hole - d, F(0)), min(cap, F(2) - F(1, 1000))
        return pick(lo, hi) if hole >= d and lo < hi else None

    light = rnd.choice(('apart', 'apart', 'T0', 'row', 'row'))
    if rnd.random() < .3:
        a, v = (d if light == 'T0' else pick(F(0), d)), F(0)
    else:
        a = pick(d, one)
        v = a - d if light == 'T0' else fill(a, F(2))
        if v is None:
            return None
    z1 = pick(1 - a / 2, min(one, 2 - a))
    branches = []
    for z in (z1, 2 - a - z1):
        rows, last = [], z
        count = rnd.randint(1, 4) if z > 0 else 0
        places = sorted({z * F(rnd.randint(0, q - 1), q) for _ in range(count - 1)} | {F(0)},
                        reverse=True) if count else []
        for b in places:
            step = last - b
            if step <= 0:
                continue
            hole, r = pick(step, max(step, d)), F(0)
            if rnd.random() < .6 or step > d:
                hole = pick(max(step, d), one)
                r = fill(hole, max(one, 2 - 2 * last))
                if r is None:
                    return None
            rows.append([b, hole, r])
            last = b
        branches.append((z, rows))
    if light == 'row':
        spots = [(i, j) for i in (0, 1) for j in range(len(branches[i][1]))]
        if not spots:
            return None
        light = rnd.choice(spots)
        row = branches[light[0]][1][light[1]]
        before = branches[light[0]][0] if light[1] == 0 else branches[light[0]][1][light[1] - 1][0]
        row[1] = max(row[1], d)
        row[2] = row[1] - d
        if row[2] > max(one, 2 - 2 * before) or row[1] > one:
            return None
    return d, a, v, branches, light


def true_change(chain, paths, where):
    """Change of the sum of squares. paths[i]: numbers of the rows used in branch i.
    where: for the bundle of T0 ('T0') and for bundles of rows (i, j) the new place."""
    d, a, v, branches, light = chain
    old = {'P': F(1), 'T0': v - a}
    new = {'P': F(-1), 'T0': F(0), 'pad': F(0)}
    if light == 'apart':
        old['L'] = new['L'] = -d
    for i, (z, rows) in enumerate(branches):
        for j, (b, hole, r) in enumerate(rows):
            old[i, j] = new[i, j] = r - hole
        for j in paths[i]:
            new[i, j] += z - rows[j][0]
            z = rows[j][0]
        new['T0'] += z
    for source, place in where.items():
        size = v if source == 'T0' else branches[source[0]][1][source[1]][2]
        if source != 'T0':
            new[source] -= size
        new[{'L': 'L' if light == 'apart' else light, 'H': 'P'}.get(place, place)] += size
    assert sum(old.values()) == sum(new.values())
    return sum(x * x for x in new.values()) - sum(x * x for x in old.values())


def rearrangements(chain):
    """The rearrangements that section 4 uses for this chain."""
    d, a, v, branches, light = chain
    half = F(1, 2)
    last = [max([j for j, row in enumerate(rows) if row[2] > 0], default=None)
            for _, rows in branches]
    full = [list(range(last[i] or 0, len(branches[i][1]))) for i in (0, 1)]
    t0 = {'T0': 'L'} if v > 0 else {}

    def high(i):
        return {(i, last[i]): 'H'} if last[i] is not None else {}

    def both(i, x, y):
        """paths: x for branch i, y for the other branch"""
        return (x, y) if i == 0 else (y, x)

    light_branch = None
    if isinstance(light, tuple) and (last[light[0]] is None or light[1] >= last[light[0]]):
        light_branch = light[0]
    if light_branch is not None:
        i, j = light_branch, 1 - light_branch
        via = list(range(light[1], len(branches[i][1])))
        if v == 0:
            return '4.3', [(both(i, via, full[j]), high(j))]
        return '4.4', [(both(i, via, []), {'T0': 'H'}),
                       (both(i, via, full[j]), dict(high(j), T0='L'))]
    if v == 0 and light != 'T0':
        if None in last:
            return '4.3', [(full, {**high(0), **high(1)})]
        return '4.3', [(full, {**high(i), **other}) for i in (0, 1)
                       for other in ({}, {(1 - i, last[1 - i]): 'L'})]
    if light == 'T0' or v <= half:
        if light == 'T0':
            t0 = {'T0': 'pad'} if v > 0 else {}
        if None in last:
            return '4.5', [(full, {**t0, **high(0), **high(1)})]
        return '4.5', [(both(i, full[i], other), {**t0, **high(i)}) for i in (0, 1)
                       for other in ([], full[1 - i])]
    if v <= F(3, 2):
        i = 0 if branches[0][0] >= branches[1][0] else 1
        paths = both(i, full[i], [])
        if last[i] is None:
            return '4.6', [(paths, {'T0': 'H'})]
        row = (i, last[i])
        return '4.6', [(paths, {'T0': 'H'}), (paths, {'T0': row, row: 'H'}),
                       (paths, {'T0': 'H', row: 'L'}), (paths, {'T0': 'L', row: 'H'})]
    # v >= 3/2: go down to positions at most 1/2 only
    ways, heavy = [], []
    for i, (z, rows) in enumerate(branches):
        if z <= half:
            ways.append([])
            heavy.append(None)
            continue
        stop = min(j for j, row in enumerate(rows) if row[0] <= half)
        u = max([j for j in range(stop + 1) if rows[j][2] > 0], default=None)
        heavy.append(u)
        ways.append(list(range(u or 0, stop + 1)))
    if isinstance(light, tuple) and light[1] in ways[light[0]]:
        i, j = light[0], 1 - light[0]
        via = [x for x in ways[i] if x >= light[1]]
        out = [(both(i, via, ways[j]), {'T0': 'H'})]
        if heavy[j] is not None:
            out.append((both(i, [], ways[j]), {'T0': 'H', (j, heavy[j]): 'L'}))
        return '4.7', out
    out = [(ways, {'T0': 'H'})]
    out += [(ways, {'T0': 'H', (i, heavy[i]): 'L'}) for i in (0, 1) if heavy[i] is not None]
    return '4.7', out


def part2(rounds):
    print('Part 2: Theorem Z1 on random chains (a test)')
    rnd, seen = Random(1), {}
    while sum(c for c, _ in seen.values()) < rounds:
        chain = random_chain(rnd)
        if chain is None:
            continue
        case, moves = rearrangements(chain)
        best = min(true_change(chain, *move) for move in moves)
        assert best <= 0, (case, best, chain)
        count, worst = seen.get(case, (0, best))
        seen[case] = count + 1, max(worst, best)
    for case in sorted(seen):
        print('  section %s: %d chains, largest change %.4f' % (case, seen[case][0], seen[case][1]))


# ---------------------------------------------------------------- part 3
# Unit omega(c) C, and D = D_0. K is chosen such that the square root is rational.

PYTHAGORAS = ((F(0), F(2)), (F(3, 4), F(9, 4)), (F(5, 12), F(25, 12)), (F(8, 15), F(32, 15)),
              (F(7, 24), F(49, 24)), (F(12, 35), F(72, 35)), (F(20, 99), F(200, 99)))


def small_jobs(rnd, hole, rho):
    """small jobs, each larger than (their total minus the hole)"""
    for _ in range(30):
        k = rnd.choice((0, 1, 1, 2, 3, 4, 6))
        jobs = [rho if rnd.random() < .5 else rho * F(rnd.randint(1, 12), 12) for _ in range(k)]
        if all(x > sum(jobs) - hole for x in jobs):
            return jobs
    return []


def treat(hole, jobs, size, kind):
    """Lemma Z5 and the column T0, with the true loads. kind is 'own', 'jump' or 'T0'.
    Returns the cost f, the job r, and the new deviation of the machine if r stays
    there (None if r is on a pad)."""
    e = sum(jobs) - hole
    if not jobs:
        return (-e * e if kind == 'T0' else (size - hole) ** 2 - hole * hole), F(0), None
    jobs = sorted(jobs, reverse=True)
    r = jobs[0]
    if kind == 'T0':
        f, kept = sum(x * x for x in jobs) - e * e, None
    else:
        now = size + e
        if now <= r:
            f, kept = now * now - e * e, now
        else:
            pads, kept, rest = F(0), None, list(jobs)
            while rest and rest[0] < now:
                now -= rest[0]
                pads += rest.pop(0) ** 2
                if kind == 'jump':
                    break
            f = pads + now * now - e * e
    if f <= 0:
        return f, F(0), None          # a null step
    return f, r, kept


def part3(rounds):
    print('Part 3: Theorems Z2 and Z3 on random chains (a test)')
    rnd, seen = Random(2), {}
    while sum(c for c, _ in seen.values()) < rounds:
        theorem = rnd.choice(('Z2', 'Z3'))
        K, p = PYTHAGORAS[0] if theorem == 'Z2' else rnd.choice(PYTHAGORAS)
        rho = F(1, 2) if theorem == 'Z2' else F(1, 4)
        beta = F(1, 2) if theorem == 'Z2' else F(3819, 10000)
        w, theta, C = rho / 3, 2 * rho / 3, K + 3 * p
        q = rnd.choice((6, 12, 24, 30))
        a = rnd.choice((F(0), F(rnd.randint(0, q), q)))
        lo, hi = (C - a) / 2, min(C / 2, C - a - p)
        a1 = lo + (hi - lo) * rnd.choice((F(0), F(1), F(rnd.randint(0, q), q)))
        branches = []
        for top in (a1, C - a - a1):
            lengths, u = [], top
            while u > C - 2 * p:
                s = min(F(1), u - p) * F(rnd.randint(1, q), q)
                lengths.append(s)
                u -= s
            rows = []
            for s in lengths:
                hole = s + (1 - s) * rnd.choice((F(0), F(1), F(rnd.randint(0, q), q)))
                rows.append((s, hole, small_jobs(rnd, hole, rho)))
            branches.append(rows)
        t_jobs = small_jobs(rnd, a, rho)
        # the stop rule
        dev = p - a - sum(s for rows in branches for s, _, _ in rows)
        assert abs(dev) <= K
        while dev < 0:
            rows = rnd.choice([x for x in branches if x])
            row = rows.pop()
            dev += row[0]
            if dev > K:
                rows.append(row)
                dev -= row[0]
                break
        assert abs(dev) <= K
        # the path
        steps = [(a,) + treat(a, t_jobs, a, 'T0')]
        for rows in branches:
            point = [F(0)]
            for s, _, _ in rows:
                point.append(point[-1] + s)
            j = len(rows)
            while j > 0:
                s, hole, jobs = rows[j - 1]
                own = treat(hole, jobs, s, 'own')
                if own[0] <= theta * s or s >= theta:
                    steps.append((s,) + own)
                    j -= 1
                    continue
                r = max(jobs)
                assert r > w
                window = [i for i in range(j) if r - w <= point[j] - point[i] <= r + w]
                i = window[0] if window else min(i for i in range(j) if point[j] - point[i] < r - w)
                steps.append((point[j] - point[i],) + treat(hole, jobs, point[j] - point[i], 'jump'))
                j = i
                if not window and i > 0:
                    s, hole, jobs = rows[i - 1]
                    assert s > theta
                    steps.append((s,) + treat(hole, jobs, s, 'own'))
                    j = i - 1
        total = sum(s[0] for s in steps)
        assert total == p - dev and total * beta <= 1 and max(s[0] for s in steps) <= 1
        m = beta * sum(s * r for s, _, r, _ in steps)
        base = dev * dev - K * K + sum(s[1] for s in steps)

        def change(chosen):
            c, x = base, F(0)
            for k in set(chosen):
                if k < len(steps) and steps[k][2]:
                    _, _, r, kept = steps[k]
                    c += -r * r if kept is None else (kept - r) ** 2 - kept ** 2
                    c += (x + r - 1) ** 2 - (x - 1) ** 2
                    x += r
            return c

        if theorem == 'Z2' and m >= F(2, 5):
            name = 'Z2, two jobs'
            k = len(steps)
            size = [s[0] for s in steps]
            miss = [s * s / 2 for s in size]
            first = miss.index(max(miss))
            expected = sum((size[i] * size[j] / 2 * change((i, j))
                            for i in range(k) for j in range(i)), F(0))
            rest = sum(miss) - miss[first]
            if miss[first] >= rest:
                expected += sum(miss[j] * change((first, j)) for j in range(k) if j != first)
                expected += (miss[first] - rest) / 2 * change((first,))
            else:                       # antipodal points on a circle
                half, arcs, at = sum(miss) / 2, [], F(0)
                for x in miss:
                    arcs.append((at, at + x))
                    at += x
                for i, j in product(range(k), repeat=2):
                    length = (min(arcs[i][1], arcs[j][1] - half) - max(arcs[i][0], arcs[j][0] - half))
                    if length > 0:
                        assert i != j
                        expected += length * change((i, j))
        else:
            name, n = next((row[0], row[4]) for row in TABLE if row[1] == theorem and row[5] <= m <= row[6])
            name = theorem + ', ' + name
            useful = [i for i, s in enumerate(steps) if s[2]]
            chance = {i: beta * steps[i][0] for i in useful}
            chance[len(steps)] = 1 - sum(chance.values())
            expected = F(0)
            for chosen in product(chance, repeat=n):
                weight = F(1)
                for i in chosen:
                    weight *= chance[i]
                if weight:
                    expected += weight * change(chosen)
        assert expected <= 0, (name, expected)
        count, worst = seen.get(name, (0, expected))
        seen[name] = count + 1, max(worst, expected)
    for name in sorted(seen):
        print('  %s: %d chains, largest expected change %.4f' % (name, *seen[name]))


if __name__ == '__main__':
    part1()
    part2(int(sys.argv[1]) if len(sys.argv) > 1 else 20000)
    part3(int(sys.argv[2]) if len(sys.argv) > 2 else 2000)
    print('All checks passed.')
