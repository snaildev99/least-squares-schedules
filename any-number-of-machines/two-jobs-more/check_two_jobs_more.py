#!/usr/bin/env python3
"""Exact checker for the certificates of Theorems U1 and U2 in TWO_JOBS_MORE.md.

Run:  python -I check_two_jobs_more.py            (one process)
      python -I check_two_jobs_more.py 2          (two processes)

Python 3.8 or newer, standard library only. All arithmetic is exact (integers
and fractions). The meaning of every line of a certificate is explained in
section 5 of TWO_JOBS_MORE.md, and section 6 explains why the tests made here
are enough. Names in this file: p is the smaller job of the busiest machine,
d is the spread Delta, and the scale is X = 7.

Variables are numbered: 0 is p, 1 is d, and then come the jobs of the known
columns. A linear expression is a pair (coefficients, constant), where the
coefficients are a dictionary {variable: integer}. A condition is a triple
(coefficients, constant, strict) and means "expression <= 0", or "< 0" if strict.
"""
import lzma
import os
import sys
from fractions import Fraction
from functools import reduce
from math import gcd

UNIT = 1920                     # cell bounds are integers in units of 1/1920
FORM_P, FORM_D, FORM_H = (0, 24, 0), (0, 0, 24), (168, -24, 0)
FIRST_WEIGHT = (2, (FORM_D, FORM_P, FORM_H), (0, 1, 2))      # 1/2 on cores, 1 from h on


class Reject(Exception):
    """Raised when a certificate does not prove what it should."""


def need(condition, message):
    if not condition:
        raise Reject(message)


# ------------------------------------------------- linear expressions

def var(i, factor=1):
    return ({i: factor}, 0)


def const(c):
    return ({}, c)


def plus(x, y, factor=1):
    """x + factor * y"""
    coeffs = dict(x[0])
    for v, a in y[0].items():
        a = coeffs.get(v, 0) + factor * a
        if a:
            coeffs[v] = a
        else:
            coeffs.pop(v, None)
    return (coeffs, x[1] + factor * y[1])


def le(x, y):
    """the condition x <= y"""
    return plus(x, y, -1) + (False,)


def lt(x, y):
    """the condition x < y"""
    return plus(x, y, -1) + (True,)


def negation(cond):
    coeffs, c, strict = cond
    return ({v: -a for v, a in coeffs.items()}, -c, not strict)


P, D = var(0), var(1)
H = plus(const(7), P, -1)       # h = 7 - p
T = plus(const(7), D, -1)       # t = 7 - d, the least load
SEVEN = const(7)


def form24(form):
    """24 times the linear form (a + b p + c d)/24"""
    a, b, c = form
    return ({v: x for v, x in ((0, b), (1, c)) if x}, a)


# ------------------------------------------------- leaves

def contradiction(conds, tokens):
    """Node L. The listed conditions must have, up to a common factor, exactly one
    vector of multipliers for which all variables cancel. It must be nonnegative
    and give "positive number <= 0", or "0 < 0"."""
    used = []
    for tok in tokens:
        if tok[0] == 'v':
            used.append(({int(tok[1:]): -1}, 0, False))      # the variable is >= 0
        else:
            i = int(tok)
            need(0 <= i < len(conds), 'number of a condition')
            used.append(conds[i])
    k = len(used)
    need(k > 0, 'empty leaf')
    table = {}
    for j, (coeffs, _, _) in enumerate(used):
        for v, a in coeffs.items():
            if v not in table:
                table[v] = [0] * k
            table[v][j] = a
    rows = list(table.values())
    pivots, free, r = [], None, 0
    for col in range(k):
        i = next((i for i in range(r, len(rows)) if rows[i][col]), None)
        if i is None:
            need(free is None, 'multipliers are not unique')
            free = col
            continue
        rows[r], rows[i] = rows[i], rows[r]
        top = rows[r]
        a = top[col]
        for i in range(len(rows)):
            b = rows[i][col]
            if b and i != r:
                new = [a * x - b * y for x, y in zip(rows[i], top)]
                g = reduce(gcd, new)
                rows[i] = [x // g for x in new] if g > 1 else new
        pivots.append(col)
        r += 1
    need(free is not None, 'no multipliers')
    # multiplier of the free column: 1; of the others: -entry/pivot
    den = 1
    for i, col in enumerate(pivots):
        a = abs(rows[i][col])
        den = den // gcd(den, a) * a
    mult = [0] * k
    mult[free] = den
    for i, col in enumerate(pivots):
        mult[col] = -rows[i][free] * (den // rows[i][col])
    need(min(mult) >= 0, 'negative multiplier')
    total = sum(m * c for m, (_, c, _) in zip(mult, used))
    strict = any(m and s for m, (_, _, s) in zip(mult, used))
    need(total > 0 or (total == 0 and strict), 'no contradiction')


# ------------------------------------------------- cells

def clip(polygon, f):
    """The part of a convex polygon (list of corners in order) where
    f[0] + f[1] x + f[2] y >= 0."""
    value = [f[0] + f[1] * x + f[2] * y for x, y in polygon]
    out = []
    for i, (corner, v) in enumerate(zip(polygon, value)):
        w, last = value[i - 1], polygon[i - 1]
        if v * w < 0:
            s = w / (w - v)
            out.append((last[0] + s * (corner[0] - last[0]),
                        last[1] + s * (corner[1] - last[1])))
        if v >= 0:
            out.append(corner)
    return [c for i, c in enumerate(out) if len(out) == 1 or c != out[i - 1]]


def area(polygon):
    return abs(sum(a[0] * b[1] - b[0] * a[1]
                   for a, b in zip(polygon, polygon[1:] + polygon[:1]))) / 2


def half_planes(box, cuts):
    a, b, c, d = box
    F = Fraction
    return [(F(-a), F(UNIT), F(0)), (F(b), F(-UNIT), F(0)),
            (F(-c), F(0), F(UNIT)), (F(d), F(0), F(-UNIT)),
            (F(-1), F(0), F(1)), (F(0), F(1), F(-1)), (F(2), F(-1), F(0))
            ] + [tuple(map(F, cut)) for cut in cuts]


BIG = [(Fraction(x), Fraction(y)) for x, y in ((0, 0), (9, 0), (9, 9), (0, 9))]


# ------------------------------------------------- weights

class Weight:
    """Line F. Class i is the interval from threshold i to threshold i+1, and the
    last class is [h, infinity). Below the first threshold the weight is 0."""

    def __init__(self, text, corners):
        words = text.split()
        self.den = int(words[1])
        self.forms, self.value = [], []
        for word in words[2:]:
            form, value = word.split('=')
            form = tuple(map(int, form.split(',')))
            need(len(form) == 3, 'form')
            self.forms.append(form)
            self.value.append(int(value))
        need(FORM_D in self.forms and FORM_P in self.forms and self.forms[-1] == FORM_H,
             'a threshold is missing')
        self.med, self.core = self.forms.index(FORM_D), self.forms.index(FORM_P)
        need(self.med < self.core, 'order of the thresholds')
        need(self.den > 0 and self.value[-1] == self.den and self.value[0] >= 0
             and self.value[self.core] > 0, 'values')
        need(all(x <= y for x, y in zip(self.value, self.value[1:])), 'values must not decrease')
        # thresholds at the corners of the cell
        at = [[Fraction(a) + b * x + c * y for x, y in corners] for a, b, c in self.forms]
        need(min(at[0]) > 0, 'first threshold')
        for low, high in zip(at, at[1:]):
            need(all(x <= y for x, y in zip(low, high)), 'order of the thresholds')
        scale = 1
        for row in at:
            for x in row:
                scale = scale // gcd(scale, x.denominator) * x.denominator
        at = [[int(x * scale) for x in row] for row in at]
        full = 24 * 6 * scale
        self.bins(at, full, len(self.forms) - 1, 0, 0, [0] * len(corners))

    def bins(self, at, full, top, weight, cores, total):
        """Every list of classes with at most two cores and weight above den must have
        lower ends with sum >= 6 at every corner."""
        if all(x >= full for x in total):
            return
        need(weight <= self.den, 'a bin may be too heavy')
        for j in range(top, -1, -1):
            if j >= self.core and cores == 2:
                continue
            self.bins(at, full, j, weight + self.value[j], cores + (j >= self.core),
                      [x + y for x, y in zip(total, at[j])])

    def key(self):
        return (self.den, tuple(self.forms), tuple(self.value))


# ------------------------------------------------- columns

class Column:
    """A known column: numbers of its cores and medium jobs (largest first) and of its
    tail packets; nc is the number of cores."""

    def __init__(self, first, nc, big, tails):
        self.nc = nc
        self.big = list(range(first, first + big))
        self.tails = list(range(first + big, first + big + tails))
        self.jobs = self.big + self.tails
        self.load = ({v: 1 for v in self.jobs}, 0)

    def facts(self):
        """Section 5.3, in this order."""
        big, nc, n = self.big, self.nc, len(self.big)
        out = [le(var(big[i + 1]), var(big[i])) for i in range(n - 1)]
        medium = nc < n
        if nc:
            out.append(le(P, var(big[nc - 1])))
        if medium:
            out.append(lt(var(big[nc]), P))
            out.append(le(D, var(big[-1])))
        out.append(le(self.load, SEVEN))
        out.append(le(T, self.load))
        out.append(le(plus(self.load, var(self.jobs[-1]), -1), T))
        if medium:
            out.append(le(H, plus(self.load, var(big[nc]), -1)))
        else:
            out.append(le(H, ({v: 1 for v in big}, 0)))
        if len(self.tails) == 1:
            out.append(lt(var(self.tails[0]), D))
        if len(self.tails) == 2:
            out.append(le(var(self.tails[1]), var(self.tails[0])))
            out.append(le(var(self.tails[0]), plus(P, D, -1)))
        return out

    def extremal(self, e):
        """The quantity in the label e of a line R."""
        return {1: var(self.big[-1]), 2: var(self.big[self.nc]),
                3: self.load, 4: var(self.big[-2]), 5: var(self.big[0])}[(e + 1) // 2]


def light_patterns(w, known=None):
    """All ways in which a column without a job >= h can have weight below den:
    (classes of the cores and medium jobs, number of tail packets, class of a single
    tail). Class -1 means: below the first threshold. Two packets count as 0."""
    out = []

    def go(classes, top, weight):
        q = len(classes)
        nc = sum(c >= w.core for c in classes)
        if (q == len(known.big)) if known else (q >= 2):
            out_tails = [0] if nc < q else [0, 1, 2]
            for tails in out_tails:
                if known and tails != len(known.tails):
                    continue
                if tails == 1:
                    for c in range(-1, w.med):
                        if weight + (w.value[c] if c >= 0 else 0) < w.den:
                            out.append((classes, 1, c))
                else:
                    out.append((classes, tails, -1))
        if q == (len(known.big) if known else 6):
            return
        for j in range(top, w.med - 1, -1):
            if known and (q < known.nc) != (j >= w.core):
                continue
            if weight + w.value[j] < w.den:
                go(classes + (j,), j, weight + w.value[j])

    go((), len(w.forms) - 2, 0)
    return out


def class_conditions(w, column, pattern):
    classes, _, tail_class = pattern
    out = []
    for v, c in zip(column.big, classes):
        out.append(le(form24(w.forms[c]), var(v, 24)))
        out.append(lt(var(v, 24), form24(w.forms[c + 1])))
    if len(column.tails) == 1 and w.med > 0:
        v = column.tails[0]
        if tail_class >= 0:
            out.append(le(form24(w.forms[tail_class]), var(v, 24)))
        out.append(lt(var(v, 24), form24(w.forms[tail_class + 1])))
    return out


def improvement(known, words):
    """Node M. The list of conditions which together say that the re-deal makes the
    sum of squares smaller (section 5.5)."""
    version, rows, low, second, digits = words[1:6]
    need(version in ('A', 'B'), 'version')
    rows = rows.split(',')
    with_t0 = rows[-1] == 't'
    if with_t0:
        rows.pop()
    rows = [int(r) for r in rows]
    n = 1 + len(rows) + with_t0
    need(rows and len(set(rows)) == len(rows) and 2 <= n <= 4
         and all(0 <= r < len(known) for r in rows), 'columns of a re-deal')
    jobs = [0] + [v for r in rows for v in known[r].jobs]
    need(len(digits) == len(jobs) and all(c in '0123'[:n] for c in digits), 'digits')
    new = [[{}, 0] for _ in range(n)]
    new[0] = [dict(H[0]), H[1]]
    if with_t0:
        new[1] = [dict(T[0]), T[1]]
    for v, c in zip(jobs, digits):
        coeffs = new[int(c)][0]
        a = coeffs.get(v, 0) + 1
        if a:
            coeffs[v] = a
        else:
            del coeffs[v]
    new = [tuple(x) for x in new]
    out = []
    if with_t0:
        need(low == 't', 'low')
        low = T
        out += [lt(T, known[r].load) for r in rows]
    else:
        need(int(low) in rows, 'low')
        low = known[int(low)].load
    strict = version == 'A'
    need(strict or n > 2, 'version')
    out += [lt(low, x) if strict else le(low, x) for x in new]
    if n > 2:
        out += [le(x, SEVEN) if strict else lt(x, SEVEN) for x in new]
    if n == 4:
        need(int(second) in rows, 'second')
        bound = plus(SEVEN, known[int(second)].load)
        out += [le(plus(new[i], new[j]), bound) for i in range(4) for j in range(i + 1, 4)]
    else:
        need(second == '-', 'second')
    return out


# ------------------------------------------------- trees

class Cell:
    def __init__(self, lines):
        self.lines, self.at, self.leaves = lines, 0, 0
        words = self.next().split()
        need(words[0] == 'C' and len(words) >= 5, 'line C')
        box = tuple(map(int, words[1:5]))
        cuts = [tuple(map(int, c.split(','))) for c in words[5:]]
        need(all(len(c) == 3 for c in cuts), 'cut')
        self.planes = half_planes(box, cuts)
        corners = BIG
        for f in self.planes:
            corners = clip(corners, f)
        need(len(corners) > 2, 'the cell has no interior point')
        a, b, c, d = box
        base = [le(const(a), var(0, UNIT)), le(var(0, UNIT), const(b)),
                le(const(c), var(1, UNIT)), le(var(1, UNIT), const(d)),
                le(const(1), D), le(D, P), le(P, const(2))]
        base += [le(const(0), form24(cut)) for cut in cuts]
        self.weights = []
        while self.at < len(lines) and lines[self.at][0] == 'F':
            self.weights.append(Weight(self.next(), corners))
        need(self.weights and self.weights[0].key() == FIRST_WEIGHT, 'first weight')
        # the ten kinds of light columns are excluded one after the other
        todo = {(0, m) for m in range(2, 7)} | {(1, m) for m in range(1, 6)}
        self.gone = set()
        while todo:
            words = self.next().split()
            need(words[0] == 'R' and len(words) == 4, 'line R')
            self.kind, self.label = (int(words[1]), int(words[2])), int(words[3])
            need(self.kind in todo and 0 <= self.label <= 10, 'line R')
            nc, nm = self.kind
            self.new_column(self.weights[0], ((1,) * nc + (0,) * nm, 0, -1), base, [], 2)
            todo.discard(self.kind)
            self.gone.add(self.kind)
        need(self.at == len(lines), 'lines after the end')

    def next(self):
        need(self.at < len(self.lines), 'the certificate ends too early')
        self.at += 1
        return self.lines[self.at - 1]

    def new_column(self, w, pattern, conds, known, n):
        classes, tails, _ = pattern
        nc = sum(c >= w.core for c in classes)
        kind = (nc, len(classes) - nc)
        if kind in self.gone:
            return
        column = Column(n, nc, len(classes), tails)
        more = column.facts()
        if known and self.label and kind == self.kind:
            a, b = known[0].extremal(self.label), column.extremal(self.label)
            more.append(le(a, b) if self.label % 2 else le(b, a))
        self.node(conds + more + class_conditions(w, column, pattern), known + [column],
                  n + len(column.jobs))

    def node(self, conds, known, n):
        words = self.next().split()
        if words[0] == 'L':
            contradiction(conds, words[1:])
            self.leaves += 1
        elif words[0] == 'M':
            need(len(words) > 6, 'line M')
            goals = improvement(known, words)
            order = [int(x) for x in words[6:]]
            need(sorted(order) == list(range(len(goals))), 'order of the children')
            conds = list(conds)
            for i in order:
                self.node(conds + [negation(goals[i])], known, n)
                conds.append(goals[i])
        elif words[0] == 'W':
            i = int(words[1])
            need(0 <= i < len(self.weights), 'number of a weight')
            w = self.weights[i]
            for column in known:
                for pattern in light_patterns(w, column):
                    self.node(conds + class_conditions(w, column, pattern), known, n)
            for pattern in light_patterns(w):
                self.new_column(w, pattern, conds, known, n)
        else:
            raise Reject('unknown line')


def check_cell(lines):
    """(None, half planes, number of leaves) or (reason, None, 0)"""
    try:
        cell = Cell(lines)
        return None, cell.planes, cell.leaves
    except Reject as e:
        return str(e), None, 0
    except (ValueError, IndexError, KeyError, ZeroDivisionError) as e:
        return 'damaged line: %r' % e, None, 0


def read_cells(name):
    with lzma.open(name, 'rt') as f:
        cells = []
        for line in f:
            line = line.strip()
            if not line:
                continue
            if line[0] == 'C':
                cells.append([])
            need(cells, 'the file must begin with a line C')
            cells[-1].append(line)
    return cells


def uncovered(region, cells):
    """Exact area of the part of the region that lies in no cell."""
    rest = [region]
    for planes in cells:
        new = []
        for piece in rest:
            inside, outside = piece, []
            for f in planes:
                part = clip(inside, tuple(-x for x in f))
                if len(part) > 2 and area(part) > 0:
                    outside.append(part)
                inside = clip(inside, f)
                if len(inside) < 3 or area(inside) == 0:
                    inside = None
                    break
            new += outside if inside else [piece]
        rest = new
    return sum(map(area, rest), Fraction(0))


def region(d0, d1, p1):
    """d0 <= d <= d1 and d <= p <= p1"""
    return [(d0, d0), (p1, d0), (p1, d1), (d1, d1)]


TASKS = (
    ('cells_1.txt.xz', 'Proposition 1 (5/4 <= Delta <= 3/2, Delta <= p <= 2)',
     region(Fraction(5, 4), Fraction(3, 2), Fraction(2))),
    ('cells_2.txt.xz', 'Proposition 2 (6/5 <= Delta <= 5/4, Delta <= p <= 5/3)',
     region(Fraction(6, 5), Fraction(5, 4), Fraction(5, 3))),
)


def main():
    processes = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    here = os.path.dirname(os.path.abspath(__file__))
    good = True
    for name, title, target in TASKS:
        cells = read_cells(os.path.join(here, name))
        print('%s: %d cells' % (name, len(cells)), flush=True)
        if processes > 1:
            from multiprocessing import Pool
            pool = Pool(processes)
            results = pool.imap(check_cell, cells)
        else:
            pool, results = None, map(check_cell, cells)
        accepted, leaves, bad = [], 0, 0
        for i, (error, planes, n) in enumerate(results):
            if error is None:
                accepted.append(planes)
                leaves += n
            else:
                bad += 1
                print('  cell %d (%s) REJECTED: %s' % (i, cells[i][0], error), flush=True)
            if (i + 1) % 20 == 0:
                print('  %d cells done, %d leaves' % (i + 1, leaves), flush=True)
        if pool:
            pool.close()
            pool.join()
        rest = uncovered(target, accepted)
        ok = rest == 0
        good = good and ok
        print('  accepted %d, rejected %d, leaves %d, area not covered %s of %s'
              % (len(accepted), bad, leaves, rest, area(target)))
        print('  %s: %s' % (title, 'PROVED' if ok else 'NOT PROVED'), flush=True)
    print('All checks passed.' if good else 'FAILED.')
    return 0 if good else 1


if __name__ == '__main__':
    sys.exit(main())
