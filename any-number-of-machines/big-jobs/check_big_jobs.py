#!/usr/bin/env python3
"""Checks the five certificates for Theorems B2, B3 and B4 of BIG_JOBS.md.

    python -I check_big_jobs.py                 all certificates in the folder of this program
    python -I check_big_jobs.py FILE ...        only these files (.txt.xz or .txt)
    option -j N                                 use N processes (default: all processors)

Only the standard library of Python 3 is needed. All arithmetic uses integers.
The file format, the numbering of the rows and the reason why an accepted
certificate proves its statement are explained in sections 5 to 7 of BIG_JOBS.md.

A linear row with n variables is a list c of n+1 integers. It stands for
c[0]*x0 + ... + c[n-1]*x(n-1) + c[n] >= 0  (or > 0 if the row is strict).
Every row is stored multiplied by SCALE. All variables are > 0 and < 2.
"""
import lzma
import math
import os
import sys
from itertools import combinations
from multiprocessing import Pool, freeze_support

U = 983040                      # box ends and ranges are integers in units of 1/U
CELL = U // 960                 # cuts of step functions are given in units of 1/960
SCALE = 15 << 68                # a multiple of U and of 2^68
UNIT = SCALE // U               # 1/U, times SCALE
FINE = SCALE >> 34              # 2^-34, times SCALE


class Rejected(Exception):
    pass


def need(condition, message):
    if not condition:
        raise Rejected(message)


# ---------------------------------------------------------------- linear rows

def form(n, terms, const=0):
    """terms = list of (variable, integer coefficient); const in units of 1/U"""
    r = [0] * (n + 1)
    for j, a in terms:
        r[j] += a * SCALE
    r[n] = const * UNIT
    return r


def minus(terms):
    return [(j, -a) for j, a in terms]


def neg(row):
    return [-a for a in row]


class Rows:
    def __init__(self, n):
        self.n = n
        self.rows = []
        self.strict = []

    def add(self, terms, const=0, strict=False):
        self.rows.append(form(self.n, terms, const))
        self.strict.append(strict)


def combine(mult, rows, n):
    r = [0] * (n + 1)
    for i, y in mult:
        row = rows[i]
        for j in range(n + 1):
            r[j] += y * row[j]
    return r


def largest(row):
    """an upper bound for the value of a linear form, from 0 < x < 2"""
    return row[-1] + sum(2 * a for a in row[:-1] if a > 0)


def upper(f, mult, rows, n):
    """an upper bound for f (times SCALE * 2^40) on the region given by the rows"""
    r = combine(mult, rows, n)
    return largest([a + (b << 40) for a, b in zip(r, f)])


def read_mult(t, k, nrows):
    """reads  count  row multiplier  row multiplier ...  from position k of the list t"""
    count = int(t[k])
    k += 1
    need(count >= 0, 'bad count')
    mult = []
    for _ in range(count):
        i, y = int(t[k]), int(t[k + 1])
        k += 2
        need(0 <= i < nrows and y >= 0, 'bad row number or multiplier')
        mult.append((i, y))
    return mult, k


# ------------------------------------------------- step functions and ranges

class Step:
    """weight u on the level from a to b; each end is cut/960 plus a moving part.
    A level is (a, ta, b, tb, u, closed). closed = 1: the left end belongs to the level."""

    def __init__(self, K, levels):
        self.K = K
        self.lev = levels

    def left(self, x):
        return self.lev[x][:2] if x >= 0 else (0, 0)

    def right(self, x):
        return self.lev[x][2:4] if x >= 0 else self.lev[0][:2]

    def closed(self, x):                 # is the left end of level x included?
        return x >= 0 and self.lev[x][5] == 1

    def right_open(self, x):             # is the right end of level x excluded?
        return x + 1 < len(self.lev) and self.lev[x + 1][5] == 1

    def weight(self, x):
        return self.lev[x][4] if x >= 0 else 0


class Header:
    """the line HEAD, and p, D, lambda as linear forms in the first two variables"""

    def __init__(self, numbers):
        need(len(numbers) == 6, 'HEAD')
        self.kind, self.three, self.D0, self.D1, self.p0, self.p1 = numbers
        need(self.kind in (1, 5) and self.three in (0, 1), 'HEAD')
        need(0 < self.D0 < self.D1 <= U and U // 3 <= self.p0 < self.p1 <= U, 'HEAD')
        if self.kind == 1:               # x0 = p, x1 = D
            need(5 * self.p1 <= 2 * U and self.D1 >= U - 2 * self.p0, 'range of kind 1')
            need(3 * (self.p1 - self.D0) <= U, 'lambda can exceed 1/3')
            self.p, self.D, self.lam = [(0, 1)], [(1, 1)], [(0, 1), (1, -1)]
        else:                            # x0 = D, x1 = lambda
            need(5 * self.p0 >= 2 * U and 2 * self.D1 >= self.p1, 'range of kind 5')
            need(self.three == 0, 'kind 5 needs a peak with two jobs')
            self.p, self.D, self.lam = [(0, 1), (1, 1)], [(0, 1)], [(1, 1)]

    def moving(self, t):
        need(-3 <= t <= 3, 'kind of a cut')
        terms = [[], self.lam, self.p, self.D][abs(t)]
        return minus(terms) if t < 0 else terms

    def corners(self, lo, hi):
        """the values of (0, lambda, p, D) at the four corners of a box"""
        out = []
        for a in (lo[0], hi[0]):
            for b in (lo[1], hi[1]):
                out.append((0, a - b, a, b) if self.kind == 1 else (0, b, a + b, a))
        return out

    def ranges(self, lo, hi):
        """plo < p <= phi and Dlo < D <= Dhi on a box"""
        if self.kind == 1:
            return max(self.p0, lo[0]), min(self.p1, hi[0]), max(self.D0, lo[1]), min(self.D1, hi[1])
        plo, phi = max(self.p0, lo[0] + lo[1]), min(self.p1, hi[0] + hi[1])
        return plo, phi, max(self.D0, lo[0]), min(self.D1, hi[0], (phi + 1) // 2)


def cut_value(cut, corner):
    a, t = cut
    return a * CELL + (corner[t] if t >= 0 else -corner[-t])


class Ends:
    """smallest left ends and largest right ends of the levels of f over a box"""

    def __init__(self, f, corners):
        xs = range(-1, len(f.lev))
        self.a = {x: min(cut_value(f.left(x), c) for c in corners) if x >= 0 else 0 for x in xs}
        self.b = {x: max(cut_value(f.right(x), c) for c in corners) for x in xs}


def check_step(f, corners):
    """every set of jobs of total size <= 1 has weight <= K, on the whole box"""
    need(f.K >= 1 and len(f.lev) >= 1, 'step function')
    for v in f.lev:
        need(len(v) == 6 and abs(v[1]) <= 3 and abs(v[3]) <= 3 and 0 < v[4] <= f.K and v[5] in (0, 1), 'level')
    need(f.lev[-1][2:4] == (960, 0), 'last level must end at 1')
    for v, w in zip(f.lev, f.lev[1:]):
        need(v[2:4] == w[:2] and v[4] <= w[4], 'levels must touch and weights must not decrease')
    for c in corners:
        left = [cut_value(v[:2], c) for v in f.lev]
        right = [cut_value(v[2:4], c) for v in f.lev]
        need(left[0] > 0 and all(x < y for x, y in zip(left, right)), 'order of the cuts')
        need(all(2 * x > U for x, v in zip(left, f.lev) if v[5]), 'a closed left end must be above 1/2')
        least = [0]                      # least[w] = smallest total of left ends with weight >= w
        for w in range(1, f.K + 2):
            least.append(min(least[max(0, w - v[4])] + x for x, v in zip(left, f.lev)))
        need(least[f.K + 1] >= U, 'a bin can weigh more than K')


# ------------------------------------------------- rows for a column and a box
# A class is (B, S, m1, op, ns): B = levels of the jobs > D, S = levels of the jobs <= D
# with positive weight, m1 = number of jobs >= p, op = 0 or 1, ns = number of blocks.

def column_rows(R, H, f, cls, g):
    """the rows (c1) to (c8) for a column of class cls whose variables start at x_g"""
    B, S, m1, op, ns = cls
    nb, t0, s0 = len(B), g + len(B), g + len(B) + len(S)
    end = s0 + ns
    first, mfirst = f.lev[0][0] * CELL, H.moving(f.lev[0][1])

    def level(j, x):
        if x >= 0:
            a, t = f.left(x)
            R.add([(j, 1)] + minus(H.moving(t)), -a * CELL, not f.closed(x))
        b, t = f.right(x)
        R.add([(j, -1)] + H.moving(t), b * CELL, x >= 0 and f.right_open(x))

    for q in range(nb):                                                     # (c1)
        R.add([(g + q, 1)] + minus(H.D), 0, True)
        level(g + q, B[q])
        if q:
            R.add([(g + q - 1, 1), (g + q, -1)])
    for q in range(len(S)):                                                 # (c2)
        R.add([(t0 + q, -1)] + H.D)
        level(t0 + q, S[q])
        if q:
            R.add([(t0 + q - 1, 1), (t0 + q, -1)])
    for q in range(ns):                                                     # (c3)
        R.add([(s0 + q, 1)], 0, True)
    full = min(ns, 3)
    for q in range(full):                                                   # (c4)
        if q == 0:
            R.add([(s0, -1)] + mfirst, first)
        else:
            R.add([(s0 + q - 1, 1), (s0 + q, -1)])
    if full > 1:                                                            # (c5)
        R.add([(s0 + full - 1, 1), (s0 + full - 2, 1)] + minus(mfirst), -first, True)
    R.add(H.D + [(j, -1) for j in range(g, end)], U)                        # (c6)
    if m1 > 0:                                                              # (c7)
        R.add([(g + m1 - 1, 1)] + minus(H.p))
    if m1 < nb:
        R.add([(g + m1, -1)] + H.p, 0, True)
    if op == 0:                                                             # (c8)
        R.add(H.lam + [(g + q, 1) for q in range(m1)], -U)
    else:
        R.add(minus(H.p) + [(g + q, 1) for q in range(m1, nb)])
        R.add(H.lam + [(g + q, 1) for q in range(nb) if q != m1], -U)


class Box:
    """a line BOX; fam is (m1, m2, r) for kind 1 and a class for kind 5"""

    def __init__(self, H, line):
        t = line.split()
        need(len(t) > 6 and t[0] == 'BOX' and t[1] in ('E', 'L'), 'BOX')
        self.type = t[1]
        v = [int(x) for x in t[2:]]
        if H.kind == 1:
            self.fam = tuple(v[:3])
            v = v[3:]
            m1, m2, r = self.fam
            self.key = (m1, m2, 1, r)
            size = 2 + m1 + m2 + r
        else:
            self.fam, k = read_class(v)
            v = v[k:]
            B, S, m1, op, ns = self.fam
            self.key = (m1, len(B) - m1, op, ns) if not S and ns <= 3 else None
            size = 2 + len(B) + len(S) + ns
        self.lo, self.hi = v[0::2], v[1::2]
        need(len(v) == 2 * size and all(0 <= x < y for x, y in zip(self.lo, self.hi)), 'box')


def read_class(v):
    nb, nt, m1, op, ns = v[:5]
    need(nb >= 1 and nt >= 0 and 0 <= m1 <= nb and op in (0, 1) and 0 <= ns <= 4, 'class')
    need(op == 0 or m1 < nb, 'class')
    need(len(v) >= 5 + nb + nt, 'class')
    return (tuple(v[5:5 + nb]), tuple(v[5 + nb:5 + nb + nt]), m1, op, ns), 5 + nb + nt


def box_rows(R, H, F0, box):
    """the rows for (p, D) and for the known column Q; its variables are x2, x3, ..."""
    nv = len(box.lo)
    for j in range(nv):                                                     # (b1)
        R.add([(j, 1)], -box.lo[j], True)
        R.add([(j, -1)], box.hi[j])
    twice = [(j, -2 * a) for j, a in H.p]
    if H.kind == 5:
        R.add(H.p, -H.p0, True)                                             # (b2)
        R.add(minus(H.p), H.p1)
        R.add(H.D + twice, U)                                               # (b3)
        R.add(H.p + [(j, -2 * a) for j, a in H.D])                          # (b4)
        column_rows(R, H, F0, box.fam, 2)
        return
    m1, m2, r = box.fam
    last = 1 + m1 + m2
    R.add(H.D + twice, U)                                                   # (a2)
    R.add(minus(H.D) + twice, U)                                            # (a3)
    if H.three:                                                             # (a4)
        R.add(H.D + [(j, -3 * a) for j, a in H.p], U)
    R.add(H.D + [(j, -1) for j in range(2, nv)], U)                         # (a5)
    for j in range(2, last):                                                # (a6)
        R.add([(j, 1), (j + 1, -1)])
    R.add([(last, 1)] + minus(H.D), 0, True)                                # (a7)
    if m1:                                                                  # (a8)
        R.add([(1 + m1, 1)] + minus(H.p))
    R.add([(2 + m1, -1)] + H.p, 0, True)
    R.add(minus(H.p) + [(j, 1) for j in range(2 + m1, last + 1)])           # (a9)
    R.add(H.lam + [(j, 1) for j in range(2, last + 1) if j != 2 + m1], -U)  # (a10)


# ------------------------------------------------------------ proof trees

class Tree:
    """Follows a proof tree. Every leaf must show that the rows on its path are contradictory."""

    def __init__(self, H, lines, pos, n, nv, excluded):
        self.lines, self.pos, self.n, self.excluded = lines, pos, n, excluded
        self.machines = 4 if n > nv else 3
        self.parts = [form(n, minus(H.lam), U), form(n, H.p)]               # H and p, both on P
        home = [0, 0]
        for j in range(2, n):
            self.parts.append(form(n, [(j, 1)]))
            home.append(1 if j < nv else 2)
        self.parts.append(form(n, [], U))                                   # the unit job of T
        home.append(self.machines - 1)
        self.old = self.loads(home)

    def loads(self, where):
        out = [[0] * (self.n + 1) for _ in range(self.machines)]
        for part, k in zip(self.parts, where):
            load = out[k]
            for j, a in enumerate(part):
                load[j] += a
        return out

    def move(self, word):
        """the new loads and the old loads, after removing loads that occur in both lists"""
        need(len(word) == len(self.parts) and all('0' <= c < str(self.machines) for c in word), 'move')
        used = [False] * self.machines
        new = []
        for load in self.loads([int(c) for c in word]):
            for k in range(self.machines):
                if not used[k] and load == self.old[k]:
                    used[k] = True
                    break
            else:
                new.append(load)
        return new, [self.old[k] for k in range(self.machines) if not used[k]]

    def run(self, rows, strict):
        n = self.n
        need(self.pos < len(self.lines), 'the tree is not complete')
        t = self.lines[self.pos].split()
        self.pos += 1
        node = t[0]
        if node == 'X':
            mult, k = read_mult(t, 1, len(rows))
            need(k == len(t), 'X')
            r = combine(mult, rows, n)
            if largest(r) < 0:
                return
            need(all(a <= 0 for a in r), 'X: no contradiction')
            need(any(a < 0 for a in r) or any(strict[i] for i, y in mult if y > 0), 'X: no contradiction')
        elif node == 'D':
            need(len(t) == 3 and t[2] in ('0', '1'), 'D')
            new, old = self.move(t[1])
            need(len(new) == 2 and len(old) == 2, 'D: two loads must change')
            need([a + b for a, b in zip(*new)] == [a + b for a, b in zip(*old)], 'D: sum')
            d = [a - b for a, b in zip(old[0], new[0])]
            e = [a - b for a, b in zip(old[0], old[1])]
            if t[2] == '1':
                d, e = neg(d), neg(e)
            e_d = [a - b for a, b in zip(e, d)]
            self.run(rows + [neg(d), e_d], strict + [False, False])
            self.run(rows + [d, neg(e_d)], strict + [False, False])
        elif node == 'C':
            new, old = self.move(t[1])
            need(new, 'C: nothing moves')
            k = 2
            cut = [0] * (n + 1)
            for load in new:
                lo, hi = int(t[k]), int(t[k + 1])
                m1, k = read_mult(t, k + 2, len(rows))
                m2, k = read_mult(t, k, len(rows))
                need(upper(neg(load), m1, rows, n) <= (-lo * FINE) << 40, 'C: lower bound')
                need(upper(load, m2, rows, n) <= (hi * FINE) << 40, 'C: upper bound')
                for j in range(n + 1):
                    cut[j] += (lo + hi) * (load[j] >> 34)                   # exact: 2^52 divides load[j]
                cut[n] -= lo * hi * 15
            for load in old:
                v = int(t[k])
                k += 1
                for j in range(n + 1):
                    cut[j] -= 2 * v * (load[j] >> 34)
                cut[n] += v * v * 15
            need(k == len(t), 'C')
            self.run(rows + [cut], strict + [False])
        elif node == 'S':
            need(len(t) == n + 3, 'S')
            f = [int(a) * SCALE for a in t[1:n + 2]]
            f[n] -= int(t[n + 2]) * FINE
            self.run(rows + [f], strict + [False])
            self.run(rows + [neg(f)], strict + [False])
        elif node == 'E':
            need(self.excluded is not None, 'E: not allowed in a box of type E')
            for (out, out_strict), (ins, ins_strict) in self.excluded([int(a) for a in t[1:]]):
                self.run(rows + [out], strict + [out_strict])
                rows, strict = rows + [ins], strict + [ins_strict]
        else:
            need(False, 'unknown node')


def exclusion(H, F0, f, ends, box, cls, earlier, numbers):
    """The faces of an earlier box G of type L, for a further column c of class cls.
    Returns a list of (row for 'outside this face', row for 'inside this face')."""
    B, S, m1, op, ns = cls
    nb, g, R = len(B), len(box.lo), len(S) + ns
    t0, n = g + nb, g + nb + R
    if H.kind == 1:
        need(len(numbers) == 1 and op == 1, 'E')
        r, index = (1 if R > 0 else 0), numbers[0]
    else:
        need(len(numbers) == 2, 'E')
        r, index = numbers
    need((r == 1 and R >= 1) or (r == R and ns < 4 and r <= 3), 'E: number of blocks')
    boxes = earlier.get((m1, nb - m1, op, r), [])
    need(0 <= index < len(boxes), 'E: no such earlier box')
    G = boxes[index]
    need(len(G.lo) == 2 + nb + r, 'E: dimension')
    plo, phi, Dlo, Dhi = H.ranges(box.lo, box.hi)
    faces = []

    def upper_face(terms, end, is_open):
        row = form(n, terms, -end)                                          # x - end
        faces.append(((row, not is_open), (neg(row), is_open)))

    def lower_face(terms, end, is_closed):
        row = form(n, minus(terms), end)                                    # end - x
        faces.append(((row, is_closed), (neg(row), not is_closed)))

    for q in range(2):                                                      # p, D  or  D, lambda
        if box.hi[q] > G.hi[q]:
            upper_face([(q, 1)], G.hi[q], False)
        if box.lo[q] < G.lo[q]:
            lower_face([(q, 1)], G.lo[q], False)
    for i in range(nb):                                                     # the jobs > D
        lo, lo_closed, hi, hi_open = G.lo[2 + i], False, G.hi[2 + i], False
        if H.kind == 5:                  # intersect with the level of F0 that G assumes
            x = G.fam[0][i]
            a, b = cut_value(F0.left(x), (0, 0, 0, 0)), cut_value(F0.right(x), (0, 0, 0, 0))
            if a > lo:
                lo, lo_closed = a, F0.closed(x)
            if b < hi or (b == hi and F0.right_open(x)):
                hi, hi_open = b, F0.right_open(x)
        a, b = ends.a[B[i]], ends.b[B[i]]
        a_closed, b_open = f.closed(B[i]), f.right_open(B[i])
        if not (b < hi or (b == hi and (b_open or not hi_open)) or (i >= m1 and phi <= hi)):
            upper_face([(g + i, 1)], hi, hi_open)
        if not (Dlo >= lo or (i < m1 and plo >= lo) or a > lo or (a == lo and (lo_closed or not a_closed))):
            lower_face([(g + i, 1)], lo, lo_closed)
    for i in range(r):                                                      # the jobs <= D in r blocks
        terms = [(j, 1) for j in range(t0, n)] if r == 1 else [(t0 + i, 1)]
        upper_face(terms, G.hi[2 + nb + i], False)
        if G.lo[2 + nb + i] > 0:
            lower_face(terms, G.lo[2 + nb + i], False)
    if r >= 2:                                                              # two smallest blocks > first cut of F0
        row = form(n, [(t0 + r - 1, 1), (t0 + r - 2, 1)], -F0.lev[0][0] * CELL)
        faces.append(((neg(row), False), (row, True)))
    return faces


# ------------------------------------------- all classes of weight less than K

def classes(f, ends, ranges):
    """all classes that a column of weight < K can have, by crude size bounds"""
    plo, phi, Dlo, Dhi = ranges
    top, K, cap = len(f.lev) - 1, f.K, U + Dhi
    a, b = ends.a, ends.b
    out = []

    def fits(total, attained):           # can a total above (or equal to, if attained) be <= cap?
        return total < cap or (total == cap and attained)

    def small(B, S, start, w, total, attained):
        for m1 in range(len(B) + 1):
            if any(b[x] <= plo for x in B[:m1]) or any(a[x] >= phi for x in B[m1:]):
                continue
            for op in (0, 1):
                if (op == 0 and m1 == 0) or (op == 1 and len(B) - m1 < 2):
                    continue
                for ns in range(5):
                    out.append((B, S, m1, op, ns))
        for x in range(start, -1, -1):
            c = f.closed(x)
            if (a[x] < Dhi or (c and a[x] == Dhi)) and w + f.weight(x) < K and fits(total + a[x], attained and c):
                small(B, S + (x,), x, w + f.weight(x), total + a[x], attained and c)

    def big(B, start, w, total, attained):
        if B:
            small(B, (), top, w, total, attained)
        for x in range(start, -2, -1):
            least = max(a[x], Dlo)
            c = f.closed(x) and a[x] > Dlo
            if b[x] > Dlo and w + f.weight(x) < K and fits(total + least, attained and c):
                big(B + (x,), x, w + f.weight(x), total + least, attained and c)

    big((), top, 0, 0, True)
    return out


# ------------------------------------------------------------- one box

def read_step(H, numbers):
    K, m = numbers[:2]
    size = 3 if H.kind == 1 else 6
    need(1 <= m <= 100 and 1 <= K <= 1000 and len(numbers) == 2 + size * m, 'step function')
    levels = []
    for i in range(m):
        v = tuple(numbers[2 + size * i:2 + size * (i + 1)])
        levels.append((v[0], 0, v[1], 0, v[2], 0) if H.kind == 1 else v)
    return Step(K, levels)


def weight_kind1(H, f, box, base, lines):
    """a lower bound for the weight of P and Q together, from the lines after T"""
    nv = len(box.lo)
    low, high = [], []
    for j in range(nv + 1):              # the variables, then h
        t = lines[j].split()
        x = form(nv, [(j, 1)]) if j < nv else form(nv, minus(H.lam), U)
        m1, k = read_mult(t, 0, len(base.rows))
        m2, k = read_mult(t, k, len(base.rows))
        need(k == len(t), 'line after T')
        low.append(-upper(neg(x), m1, base.rows, nv))
        high.append(upper(x, m2, base.rows, nv))
    unit, xs = UNIT << 40, range(-1, len(f.lev))
    right = {x: f.right(x)[0] * CELL for x in xs}
    left = {x: f.left(x)[0] * CELL for x in xs}

    def least(j):                        # job x_j is > lo[j] and >= low[j]
        return min(f.weight(x) for x in xs if right[x] > box.lo[j] and right[x] * unit >= low[j])

    m1, m2, r = box.fam
    total = least(0) + sum(least(j) for j in range(2, 2 + m1 + m2))
    if not H.three:
        return total + min(f.weight(x) for x in xs if right[x] * unit >= low[nv])
    plo = box.lo[0]                      # H = two jobs, both >= p > plo, with sum h
    return total + min(f.weight(x) + f.weight(y) for x in xs for y in xs
                       if right[x] > plo and right[y] > plo
                       and (max(left[x], plo) + max(left[y], plo)) * unit <= high[nv]
                       and (right[x] + right[y]) * unit >= low[nv])


def weight_kind5(H, f, box, base, lines):
    """the same from the lines W"""
    nv = len(box.lo)
    B, S = box.fam[:2]
    jobs = [form(nv, minus(H.lam), U), form(nv, H.p)] + [form(nv, [(j, 1)]) for j in range(2, 2 + len(B) + len(S))]
    total = 0
    for job, line in zip(jobs, lines):
        t = line.split()
        need(t[0] == 'W', 'W')
        x = int(t[1])
        need(-1 <= x < len(f.lev), 'W: level')
        if x < 0:
            need(len(t) == 2, 'W')
            continue
        mult, k = read_mult(t, 2, len(base.rows))
        need(k == len(t), 'W')
        a, kind = f.left(x)
        gap = [u - v for u, v in zip(form(nv, H.moving(kind), a * CELL), job)]   # left end - job
        r = [y + (z << 40) for y, z in zip(combine(mult, base.rows, nv), gap)]
        need(largest(r) <= 0, 'W: bound')
        if not f.closed(x):
            need(largest(r) < 0 or any(base.strict[i] for i, y in mult if y > 0) or any(c < 0 for c in r[:nv]), 'W: strict')
        total += f.weight(x)
    return total


def check_box(H, F0, text, earlier):
    lines = text.splitlines()
    box = Box(H, lines[0])
    nv = len(box.lo)
    base = Rows(nv)
    box_rows(base, H, F0, box)
    if box.type == 'E':
        tree = Tree(H, lines, 1, nv, nv, None)
        tree.run(base.rows, base.strict)
        need(tree.pos == len(lines), 'lines after the tree')
        return 0
    t = lines[1].split()
    need(t[0] == 'F', 'F')
    f = read_step(H, [int(x) for x in t[1:]])
    corners = H.corners(box.lo, box.hi)
    check_step(f, corners)
    ends, ranges = Ends(f, corners), H.ranges(box.lo, box.hi)
    if H.kind == 1:
        need(lines[2] == 'T', 'T')
        pos = 3 + nv + 1
        weight = weight_kind1(H, f, box, base, lines[3:pos])
    else:
        pos = 2 + 2 + len(box.fam[0]) + len(box.fam[1])
        weight = weight_kind5(H, f, box, base, lines[2:pos])
    need(weight > 2 * f.K, 'weight of P and Q')
    done = set()
    while pos < len(lines):
        t = lines[pos].split()
        need(t[0] == 'K', 'K')
        v = [int(x) for x in t[1:]]
        cls, k = read_class(v)
        need(k == len(v), 'K')
        B, S, m1, op, ns = cls
        need(all(-1 <= x < len(f.lev) for x in B) and all(0 <= x < len(f.lev) for x in S), 'K: level')
        n = nv + len(B) + len(S) + ns
        R = Rows(n)
        box_rows(R, H, F0, box)
        column_rows(R, H, f, cls, nv)

        def excluded(numbers, cls=cls):
            return exclusion(H, F0, f, ends, box, cls, earlier, numbers)

        tree = Tree(H, lines, pos + 1, n, nv, excluded)
        tree.run(R.rows, R.strict)
        pos = tree.pos
        done.add(cls)
    for cls in classes(f, ends, ranges):
        need(cls in done, 'missing class %s' % (cls,))
    return len(done)


def work(task):
    name, index, head, root, text, earlier = task
    sys.setrecursionlimit(20000)
    try:
        H = Header(head)
        F0 = read_step(H, root) if root else None
        return name, index, check_box(H, F0, text, earlier), None
    except Rejected as e:
        return name, index, 0, str(e)
    except (ValueError, IndexError, KeyError, TypeError) as e:
        return name, index, 0, 'unreadable: %r' % (e,)


# ---------------------------------------------------------- families and roots

def families(H, F0):
    """all families with their root boxes: {family: (lo, hi)}"""
    out = {}
    if H.kind == 1:
        third = U // 3
        for m1 in (0, 1):
            m2 = 2
            while m1 * H.p0 + (m2 - 1) * H.D0 < U:
                for r in (0, 1):
                    lo, hi = [H.p0, H.D0], [H.p1, H.D1]
                    if m1:
                        lo.append(H.p0)
                        hi.append(2 * third)
                    for i in range(m2):
                        lo.append(H.D0)
                        hi.append(H.p1 if m1 == 0 and i == 0 else third)
                    if r:
                        lo.append(0)
                        hi.append(H.p1)
                    out[m1, m2, r] = lo, hi
                m2 += 1
        return out
    lo0, hi0 = [H.D0, H.p0 // 2], [min(H.D1, (H.p1 + 1) // 2), H.p1 - H.D0]
    need(all(v[1] == v[3] == 0 for v in F0.lev) and not F0.closed(0), 'the first function must have fixed cuts')
    corners = H.corners(lo0, hi0)
    check_step(F0, corners)
    ends, ranges = Ends(F0, corners), H.ranges(lo0, hi0)
    plo, phi, Dlo, Dhi = ranges
    xs = range(-1, len(F0.lev))          # p > p0, and h = 1 - lambda >= U - hi0[1]
    hmin = U - hi0[1]
    wp = min(F0.weight(x) for x in xs if ends.b[x] > H.p0)
    wh = min(F0.weight(x) for x in xs if ends.b[x] > H.p0 and
             (ends.b[x] > hmin or (ends.b[x] == hmin and not F0.right_open(x))))
    need(wp + wh > F0.K, 'the peak is too light for the first function')
    for cls in classes(F0, ends, ranges):
        B, S, m1, op, ns = cls
        lo, hi = lo0[:], hi0[:]
        for i, x in enumerate(B):
            a = ends.a[x] - (1 if F0.closed(x) else 0)
            lo.append(max(a, plo if i < m1 else H.D0))
            hi.append(min(ends.b[x], U if i < m1 else phi))
        for x in S:
            lo.append(ends.a[x] - (1 if F0.closed(x) else 0))
            hi.append(min(ends.b[x], Dhi))
        for i in range(ns):
            lo.append(0)
            hi.append(H.p1 if i == 3 else ends.b[-1])
        out[cls] = lo, hi
    return out


def volume(lo, hi):
    return math.prod(y - x for x, y in zip(lo, hi))


def check_cover(fams, boxes):
    for fam, (lo, hi) in fams.items():
        if any(x >= y for x, y in zip(lo, hi)):
            continue                     # the root box is empty
        mine = [b for b in boxes if b.fam == fam]
        for b in mine:
            need(all(x <= u < v <= y for u, v, x, y in zip(b.lo, b.hi, lo, hi)), 'box outside its root box')
        for b, c in combinations(mine, 2):
            need(any(y <= u or v <= x for x, y, u, v in zip(b.lo, b.hi, c.lo, c.hi)), 'two boxes overlap')
        need(sum(volume(b.lo, b.hi) for b in mine) == volume(lo, hi), 'root box not covered: %s' % (fam,))
    need(all(b.fam in fams for b in boxes), 'box of an unknown family')


# ------------------------------------------------------------- one file

def prepare(path):
    """reads a file, checks that its boxes cover everything, and returns the tasks"""
    opener = lzma.open if path.endswith('.xz') else open
    with opener(path, 'rt', encoding='ascii') as fh:
        lines = fh.read().splitlines()
    need(len(lines) > 2 and lines[-1] == 'END', 'no line END')
    need(lines[0].startswith('HEAD '), 'no line HEAD')
    head = [int(x) for x in lines[0].split()[1:]]
    H = Header(head)
    start, root, F0 = 1, None, None
    if H.kind == 5:
        need(lines[1].startswith('ROOT '), 'no line ROOT')
        root = [int(x) for x in lines[1].split()[1:]]
        F0 = read_step(H, root)
        start = 2
    at = [i for i in range(start, len(lines) - 1) if lines[i].startswith('BOX')]
    need(at and at[0] == start, 'no line BOX')
    boxes = [Box(H, lines[i]) for i in at]
    fams = families(H, F0)
    check_cover(fams, boxes)
    tasks, earlier = [], {}
    for k, (box, i, j) in enumerate(zip(boxes, at, at[1:] + [len(lines) - 1])):
        tasks.append((path, k, head, root, '\n'.join(lines[i:j]), {key: v[:] for key, v in earlier.items()}))
        if box.type == 'L' and box.key is not None:
            earlier.setdefault(box.key, []).append(box)
    return tuple(head), len(fams), tasks


WANTED = {                               # what the theorems need
    (1, 0, 204544, 327680, 327680, 389376): 'Theorem B2, busiest machine with two jobs',
    (1, 1, 204544, 327680, 327680, 389376): 'Theorem B2, busiest machine with three jobs',
    (5, 0, 204544, 327680, 496000, 512000): 'Theorem B3, first half',
    (5, 0, 204544, 327680, 512000, 532000): 'Theorem B3, second half',
    (5, 0, 209664, 327680, 409088, 440000): 'Theorem B4',
}


def main():
    args, jobs = sys.argv[1:], os.cpu_count() or 1
    if '-j' in args:
        k = args.index('-j')
        jobs = int(args[k + 1])
        del args[k:k + 2]
    if not args:
        here = os.path.dirname(os.path.abspath(__file__))
        args = sorted(os.path.join(here, x) for x in os.listdir(here) if x.startswith('c') and x.endswith('.txt.xz'))
    info, tasks, bad = {}, [], {}
    for path in args:
        try:
            head, nfam, mine = prepare(path)
            info[path] = [head, nfam, len(mine), 0]
            tasks += mine
        except Rejected as e:
            bad[path] = [str(e)]
        except (OSError, EOFError, lzma.LZMAError, ValueError, IndexError, TypeError) as e:
            bad[path] = ['unreadable: %r' % (e,)]
    tasks.sort(key=lambda t: -len(t[4]))
    if tasks:
        with Pool(max(1, min(jobs, 60, len(tasks)))) as pool:
            for path, index, count, error in pool.imap_unordered(work, tasks):
                info[path][3] += count
                if error:
                    bad.setdefault(path, []).append('box %d: %s' % (index, error))
    proved = set()
    for path in args:
        name = os.path.basename(path)
        if path in bad:
            print('%s: REJECTED. %s' % (name, '; '.join(bad[path][:3])))
            continue
        head, nfam, nbox, ncls = info[path]
        kind, three, D0, D1, p0, p1 = head
        proved.add(head)
        print('%s: ACCEPTED (%d families, %d boxes, %d classes).' % (name, nfam, nbox, ncls))
        print('    Busiest machine with %s jobs, %d/%d < p/C <= %d/%d:  X/C <= 1 + %d/%d = %.7f'
              % ('three' if three else 'two', p0, U, p1, U, D0, U, 1 + D0 / U))
    missing = [text for head, text in WANTED.items() if head not in proved]
    if bad:
        print('Some certificates were REJECTED.')
    for text in missing:
        print('Not verified: %s.' % text)
    if not bad and not missing:
        print('All five certificates accepted.')
    return 1 if bad or missing else 0


if __name__ == '__main__':
    freeze_support()
    sys.exit(main())
