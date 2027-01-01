#!/usr/bin/env python3
"""Exact checker for MEDIUM_JOBS.md. Integers and fractions only, standard library only.

    python -I check_medium_jobs.py            all three parts
    python -I check_medium_jobs.py counts     only the weight functions (section 5)
    python -I check_medium_jobs.py cases      only print the list of needed cases (section 6)
    python -I check_medium_jobs.py -j 4       use 4 processes for the certificates
    python -I check_medium_jobs.py -d FOLDER  look for the certificate files in this folder

The certificate files mj_*.txt.xz are looked for next to this program. The format is described in section 8.
"""
import glob
import lzma
import multiprocessing
import os
import sys
import time
from fractions import Fraction as Fr

# ---------------------------------------------------------------- part 1: every bin weighs at most 1 (section 5)
# A class of sizes is (weight, a, b, open): its sizes are >= a + b*p, and > a + b*p if open.
MEDIUM, LARGE = ('1/5', 0, True), (0, 1, False)


def seven(k):
    return [(Fr(i, k - 1), Fr(i, k), 0, True) for i in range(1, k)]


TH = (Fr(241, 200) - Fr(3, 7)) / 2                       # theta = TH - p/2
W_LOW = [('2/9',) + MEDIUM, ('5/18', '2/5', '-1/3', False), ('1/3',) + LARGE, ('4/9', '2/5', 0, True),
         ('1/2', '4/5', -1, True)]
W_HIGH = [('2/3', '3/5', 0, False), ('13/18', 1, -1, True), ('7/9', '3/5', '1/3', True), (1, '4/5', 0, True)]
WEIGHTS = [  # name, classes, left end of the range of p, is it included, right end, is it included
    ('w1, p = 3/10', W_LOW + [('5/9', '1/2', 0, True)] + W_HIGH, '3/10', True, '3/10', True),
    ('w1, p > 3/10', W_LOW + [('5/9', '1/5', 1, False)] + W_HIGH, '3/10', False, '1/3', True),
    ('w2', seven(7), '2/7', True, '1/3', True),
    ('w3', [('1/6',) + MEDIUM, ('1/3',) + LARGE, ('2/3', '1/2', 0, True), ('5/6', 1, -1, True), (1, '4/5', 0, True)],
     '3/10', True, '1/3', True),
    ('w4', [('1/3',) + LARGE, ('1/2', 1, -2, True), ('2/3', 0, 2, False), (1, 1, -1, True)], '2/7', True, '1/3', True),
    ('w5', [('1/3', '1/4', 0, True), ('2/3', '1/2', 0, True), (1, '3/4', 0, False)], '3/10', True, '1/3', True),
    ('w6', [('1/6', '27/100', 0, True), ('1/3', '127/400', 0, True), ('1/2', '73/200', 0, True),
            ('2/3', '127/200', 0, False), ('5/6', '273/400', 0, False), (1, '73/100', 0, False)],
     '33/100', True, '1/3', True),
    ('w7', seven(5), '2/7', True, '3/10', True),
    ('w8', [('1/6',) + MEDIUM, ('1/4', TH, '-1/2', False), ('1/3',) + LARGE, ('5/12', 1, -2, True),
            ('1/2', 1 - TH, '-1/2', True), ('7/12', TH, '1/2', False), ('2/3', 0, 2, False), ('3/4', 1, -1, True),
            ('5/6', 1 - TH, '1/2', True), (1, '4/5', 0, True)], '2/7', False, '3/10', False),
    ('w9', [('1/6',) + MEDIUM, ('1/3',) + LARGE, ('1/2', '1/5', 1, True), ('2/3', '4/5', -1, False),
            ('5/6', 1, -1, True), (1, '4/5', 0, True)], '2/7', False, '3/10', False)]


def check_counts():
    good = True
    for name, classes, p0, in0, p1, in1 in WEIGHTS:
        p0, p1 = Fr(p0), Fr(p1)
        cl = [(Fr(w), Fr(a) + Fr(b) * p0, Fr(a) + Fr(b) * p1, o) for w, a, b, o in classes]
        assert all(s0 > 0 and s1 > 0 for _, s0, s1, _ in cl)
        found = []
        seen = 0

        # All lists of classes that fit into a bin for some p of the range. The smallest total size is linear in p.
        def extend(first, w, s0, s1, closed):
            nonlocal seen
            fits = s0 < 1 or s1 < 1 or closed and (s0 == 1 and in0 or s1 == 1 and in1 or s0 == s1 == 1)
            if not fits:
                return
            seen += 1
            if w > 1:
                found.append((w, s0, s1))
            for i in range(first, len(cl)):
                extend(i, w + cl[i][0], s0 + cl[i][1], s1 + cl[i][2], closed and not cl[i][3])
        extend(0, Fr(0), Fr(0), Fr(0), True)
        good = good and not found
        print('  %-13s %6d lists of classes fit into a bin, %s' % (name, seen, 'all weigh at most 1' if not found
                                                                 else 'NOT all weigh at most 1'))
    return good


# ---------------------------------------------------------------- row types (section 4)
N = 1075200                                              # the unit of size is 1/N


def unit(s):
    x = Fr(s) * N
    assert x.denominator == 1
    return int(x)


D0 = unit('41/200')
# pair rows: y <= first number, v <= second number, tail parts <= third number (None: p), extra inequalities
PAIR = {'a': ('2/5', '3/5', '1/5', ''), 'b': ('1/2', None, '1/5', 'b'), 'a1': ('2/5', '8/15', '1/5', ''),
        'A': ('3/7', '4/7', '1/7', ''), 'B': (1, 1, None, 'B'), 'AB': ('3/7', '4/7', '1/7', 'B'),
        'N': ('73/200', '127/200', '27/100', ''), 'AN': ('73/200', '4/7', '1/7', ''),
        'M': ('1/2', '1/2', None, ''), 'MA': ('3/7', '1/2', '1/7', ''), 'M4': ('1/2', '1/2', '1/4', ''),
        'L': ('1/2', '103/200', None, ''), 'LA': ('3/7', '103/200', '1/7', ''),
        'LB': ('1/2', '103/200', None, 'B'), 'LAB': ('3/7', '103/200', '1/7', 'B'),
        'V': ('12/25', '3/5', '1/5', '')}
TRIPLE = {'T0': 0, 'T1': 2}                              # number of tail parts
BAD = {'g2': (1, 2), 'g3': (1, 3), 'g3s': (1, 3), 'g3m': (1, 3), 'g4': (1, 4), 'yv2': (2, 2), 'yv3': (2, 3),
       'r4': (0, 4), 'r5': (0, 5)}                       # numbers of large and medium jobs
G_RANGE = {'g3s': (None, '3/7'), 'g3m': ('3/7', '1/2')}


# ---------------------------------------------------------------- part 2: the needed cases (section 6)
def with_h(rows):
    """All ways to let H be one of the pair rows. Equal rows are interchangeable: take the first of them."""
    return [rows[:i] + ['H=' + r] + rows[i + 1:] for i, r in enumerate(rows) if r in PAIR and r not in rows[:i]]


def needed_cases():
    out = []

    def need(step, p0, p1, rows, three):
        for r in [rows] + (with_h(rows) if three else []):
            out.append((step, ' '.join([p0, p1] + r)))
    lo, hi = '3/10', '1/3'
    for bad in ('g3s', 'g4', 'r4', 'r5'):
        need('I.1', lo, hi, [bad, 'a', 'b'], True)
        need('I.1', lo, hi, [bad, 'b', 'b'], True)
        need('I.1', lo, hi, [bad, 'a', 'a'], bad != 'g3s')
    need('I.1', lo, hi, ['g3s', 'H=a1', 'a1'], False)
    need('I.1', lo, hi, ['g3s', 'H=a', 'a', 'a'], False)
    need('I.2', lo, hi, ['g3', 'A', 'A'], True)
    for bad in ('g2', 'yv2'):
        need('I.3', lo, hi, [bad, 'MA', 'A'], True)
        need('I.3', lo, hi, [bad, 'M', 'A', 'A'], True)
    cuts = ['3/10', '8/25', '261/800', '21/64', '33/100', '199/600', '133/400', '1/3']
    for i, (p0, p1) in enumerate(zip(cuts, cuts[1:])):
        m = 'M' if i < 2 else 'M4'
        b, ab = ('B', 'AB') if i < 4 else ('N', 'AN')
        for rows in ([m, 'A', 'A', b, b], [m, 'A', ab, b], [m, ab, ab], ['MA', 'A', b, b], ['MA', ab, b]):
            need('I.4', p0, p1, rows, True)
    lo, hi = '2/7', '3/10'
    for bad in ('r5', 'g3s'):
        need('II.1', lo, hi, [bad, 'a'], False)
        for t in ('T0', 'T1'):
            need('II.1', lo, hi, [bad, t, 'V'], False)
            need('II.1', lo, hi, [bad, t, 'g3m', 'g3m'], False)
            if bad == 'r5':
                need('II.1', lo, hi, [bad, t, 'r5'], False)
    need('II.2', lo, hi, ['g3', 'A', 'A'], False)
    for bad in ('g2', 'g4', 'yv2', 'yv3'):
        need('II.3', lo, hi, [bad, 'LA', 'A'], False)
        need('II.3', lo, hi, [bad, 'L', 'A', 'A'], False)
    for rows in (['L', 'A', 'A', 'B', 'B'], ['L', 'A', 'AB', 'B'], ['L', 'AB', 'AB'], ['LA', 'A', 'B', 'B'],
                 ['LA', 'AB', 'B'], ['LB', 'A', 'A', 'B'], ['LB', 'AB', 'A'], ['LAB', 'A', 'B'], ['LAB', 'AB']):
        need('II.4', lo, hi, rows, False)
    assert len(set(c for _, c in out)) == len(out)
    return out


# ---------------------------------------------------------------- part 3: the certificates (sections 7 and 8)
# A linear form is a pair (constant, {variable: coefficient}). All sizes are in units of 1/N.
def lin(*terms):
    const, co = 0, {}
    for k, (c, d) in terms:
        const += k * c
        for v, q in d.items():
            co[v] = co.get(v, 0) + k * q
    return const, {v: q for v, q in co.items() if q}


def const(s):
    return unit(s), {}


ONE = (N, {})


class Case:
    """Variables with their ranges, inequalities `form <= 0`, jobs and machines of one case."""

    def __init__(self, header):
        words = header.split()
        self.p0, self.p1 = unit(words[0]), unit(words[1])
        self.low, self.high, self.ineq, self.jobs, self.home = [], [], [], [], []
        le = self.le
        p = self.p = self.var(self.p0, self.p1)
        d = self.var(D0, N // 3)
        h = self.h = lin((1, ONE), (1, d), (-1, p))
        le(d, p)
        rows = [(w.startswith('H='), w[2:] if w.startswith('H=') else w) for w in words[2:]]
        assert sum(is_h for is_h, _ in rows) <= 1
        sizes = []                                       # the parts of each row, in the order of the variables
        for is_h, t in rows:
            if t in PAIR:
                sizes.append(self.pair_variables(t, is_h))
            elif t in TRIPLE:
                sizes.append([self.var(self.p0, unit('2/5')) for _ in range(3)]
                             + [self.var(0, unit('1/5')) for _ in range(TRIPLE[t])])
            else:
                g0, g1 = G_RANGE.get(t, (None, '4/5'))
                large, medium = BAD[t]
                sizes.append([self.var(self.p0 if g0 is None else unit(g0), unit(g1)) for _ in range(large)]
                             + [self.var(unit('1/5'), self.p1) for _ in range(medium)])
        h_rows = [i for i, r in enumerate(rows) if r[0]]
        if h_rows:                                       # the peak is {x1, x2, p} with x1 + x2 = h
            t = rows[h_rows[0]][1]
            x2 = sizes[h_rows[0]][0]
            x1 = lin((1, h), (-1, x2))
            le(p, x2)
            le(x2, x1)
            le(x1, (self.v_max(t), {}))
            self.extra(t, x2, x1)
            peak = [x1, x2, p]
        else:
            peak = [h, p]
        self.jobs += peak
        self.home += [0] * len(peak)
        machine = 0
        for i, (is_h, t) in enumerate(rows):
            if is_h:
                continue
            machine += 1
            s = sizes[i]
            load = lin(*[(1, x) for x in s])
            if t in PAIR:
                y, v, r1, r2 = s
                le(p, y)
                le(y, v)
                le(h, lin((1, y), (1, v)))
                self.extra(t, y, v)
                le(lin((1, load), (-1, r1)), ONE)
                le(r2, r1)
                le(r1, p)
                le(r2, p)
                if i and rows[i - 1] == rows[i]:         # two neighbouring rows of the same type: order them by y
                    le(y, sizes[i - 1][0])
            elif t in TRIPLE:
                for k in range(3):
                    le(p, s[k])
                le(s[1], s[0])
                le(s[2], s[1])
                le(h, lin((1, s[0]), (1, s[1]), (1, s[2])))
                if TRIPLE[t]:
                    le(lin((1, load), (-1, s[3])), ONE)
                    le(s[4], s[3])
            else:
                large = BAD[t][0]
                for k, x in enumerate(s):
                    if k < large:
                        le(p, x)
                        le(x, h)
                    else:
                        le(x, p)
                        le(h, lin((1, load), (-1, x)))
                    le(lin((1, load), (-1, x)), ONE)
                    if k not in (0, large):
                        le(x, s[k - 1])
            self.jobs += s
            self.home += [machine] * len(s)
        self.machines = machine + 1                      # machine 0 is the peak
        self.old = [lin((-1, ONE), *[(1, x) for x, m in zip(self.jobs, self.home) if m == k])
                    for k in range(self.machines)]
        self.ineq = [scaled(N, f) for f in self.ineq]

    def var(self, low, high):
        assert low <= high
        self.low.append(low)
        self.high.append(high)
        return 0, {len(self.low) - 1: 1}

    def le(self, f, g):
        self.ineq.append(lin((1, f), (-1, g)))

    def v_max(self, t):
        if t == 'b':
            return unit('1/5') + self.p1
        v = unit(PAIR[t][1])
        return min(v, 2 * self.p1) if PAIR[t][3] == 'B' else v

    def pair_variables(self, t, is_h):
        y_max, tail = unit(PAIR[t][0]), PAIR[t][2]
        if PAIR[t][3] == 'B':
            y_max = min(y_max, N - 2 * self.p0)
        y = self.var(unit('2/5') if t == 'b' else self.p0, y_max)
        if is_h:
            return [y]
        tail = self.p1 if tail is None else unit(tail)
        return [y, self.var(unit('2/5'), self.v_max(t)), self.var(0, tail), self.var(0, tail)]

    def extra(self, t, y, v):
        if PAIR[t][3] == 'b':
            self.le(y, lin((1, const('4/5')), (-1, self.p)))
            self.le(v, lin((1, const('1/5')), (1, self.p)))
        if PAIR[t][3] == 'B':
            self.le(y, lin((1, ONE), (-2, self.p)))
            self.le(v, lin((2, self.p)))

    def minimum(self, c, co):
        """Smallest value of c + sum(co[v] * v) when every variable is in its range."""
        low, high = self.low, self.high
        for v, q in co.items():
            c += q * (low[v] if q > 0 else high[v])
        return c


def scaled(k, form):
    return k * form[0], {v: k * q for v, q in form[1].items()}


def add_to(acc, k, form):
    acc[0] += k * form[0]
    co = acc[1]
    for v, q in form[1].items():
        co[v] = co.get(v, 0) + k * q


class Reject(Exception):
    pass


def need_that(ok, what):
    if not ok:
        raise Reject(what)


class Certificate:
    PADS = 2

    def __init__(self, header):
        self.case = Case(header)
        self.dev, self.index, self.moves = [], {}, []    # new deviations, their numbers, moves
        self.bounds = []                                 # the current [low, high] of each new deviation
        self.facts = list(self.case.ineq)                # inequalities `form <= 0` that hold at the current node
        self.leaves = 0

    def combination(self, acc, numbers):
        """Add nonnegative multiples of inequalities to acc and return the smallest value of the sum."""
        need_that(len(numbers) % 2 == 0, 'odd list of multipliers')
        for i, k in zip(numbers[::2], numbers[1::2]):
            need_that(0 <= i < len(self.facts) and k >= 0, 'bad multiplier')
            add_to(acc, k, self.facts[i])
        return self.case.minimum(*acc)

    def prove_bound(self, f, upper, x, scale, numbers):
        need_that(upper in (0, 1) and scale > 0, 'bad line T or D')
        sign = -1 if upper else 1
        acc = [0, {}]
        add_to(acc, sign * scale * N, self.dev[f])
        need_that(self.combination(acc, numbers) >= sign * scale * N * x, 'bound not proved')

    def line_d(self, text):
        what, low, high = [[int(w) for w in part.split()] for part in text.split('|')]
        pad, jobs = what[0], what[1:]
        need_that(pad in (0, 1) and len(set(jobs)) == len(jobs) and all(0 <= j < len(self.case.jobs) for j in jobs)
                  and (pad, frozenset(jobs)) not in self.index, 'bad line D')
        f = len(self.dev)
        self.index[pad, frozenset(jobs)] = f
        self.dev.append(lin((pad - 1, ONE), *[(1, self.case.jobs[j]) for j in jobs]))
        self.prove_bound(f, 0, low[0], low[1], low[2:])
        self.prove_bound(f, 1, high[0], high[1], high[2:])
        self.bounds.append([low[0], high[0]])

    def line_m(self, place):
        case = self.case
        total = case.machines + self.PADS
        need_that(len(place) == len(case.jobs) and all(0 <= m < total for m in place), 'bad line M')
        new, old = [], []
        for m in range(total):
            jobs = frozenset(j for j, k in enumerate(place) if k == m)
            if jobs != frozenset(j for j, k in enumerate(case.home) if k == m):
                key = (int(m >= case.machines), jobs)
                need_that(key in self.index, 'move with an unknown load')
                new.append(self.index[key])
                if m < case.machines:
                    old.append(m)
        self.moves.append((new, old))

    def cut(self, k, tangents):
        """The inequality (old squares) - (new squares) <= 0, made linear."""
        need_that(0 <= k < len(self.moves), 'bad line C')
        new, old = self.moves[k]
        need_that(len(tangents) == len(old), 'bad line C')
        acc = [0, {}]
        for f in new:
            low, high = self.bounds[f]
            add_to(acc, -(low + high), self.dev[f])      # n^2 <= (low + high) n - low * high
            acc[0] += low * high
        for m, t in zip(old, tangents):
            add_to(acc, 2 * t, self.case.old[m])         # o^2 >= 2 t o - t^2
            acc[0] -= t * t
        return acc

    def check(self, lines):
        """`lines` yields the lines after CASE. Returns after the line END."""
        undo = []                                        # what to restore when the second branch of a node B starts
        open_nodes = []
        done = False
        for line in lines:
            kind, _, text = line.partition(' ')
            if kind == 'END':
                need_that(done, 'the tree is not complete')
                return
            need_that(not done, 'lines after the end of the tree')
            if kind == 'D' or kind == 'M':
                need_that(not undo and len(self.facts) == len(self.case.ineq) and not self.leaves,
                          'line D or M inside the tree')
                if kind == 'D':
                    self.line_d(text)
                else:
                    self.line_m([int(w) for w in text.split()])
                continue
            num = [int(w) for w in text.split()]
            if kind == 'T':
                f, upper, x = num[:3]
                need_that(0 <= f < len(self.dev), 'bad line T')
                self.prove_bound(f, upper, x, num[3], num[4:])
                undo.append((f, self.bounds[f]))
                self.bounds[f] = [self.bounds[f][0], x] if upper else [x, self.bounds[f][1]]
            elif kind == 'C':
                self.facts.append(self.cut(num[0], num[1:]))
            elif kind == 'B':
                f, x = num
                need_that(0 <= f < len(self.dev), 'bad line B')
                open_nodes.append((f, x, len(undo), len(self.facts)))
                undo.append((f, self.bounds[f]))
                self.facts.append(scaled(N, lin((1, self.dev[f]), (-x, (1, {})))))
                self.bounds[f] = [self.bounds[f][0], x]
            elif kind == 'L':
                need_that(self.combination([0, {}], num) > 0, 'leaf without a contradiction')
                self.leaves += 1
                if not open_nodes:
                    done = True
                    continue
                f, x, n_undo, n_facts = open_nodes.pop()
                while len(undo) > n_undo:
                    g, old = undo.pop()
                    self.bounds[g] = old
                del self.facts[n_facts:]
                undo.append((f, self.bounds[f]))
                self.facts.append(scaled(N, lin((-1, self.dev[f]), (x, (1, {})))))
                self.bounds[f] = [x, self.bounds[f][1]]
            else:
                raise Reject('unknown line')
        raise Reject('the file ends inside a certificate')


def check_file(path):
    """Returns (path, list of the accepted cases, number of leaves, error or None)."""
    accepted, leaves = [], 0
    header = None
    try:
        with lzma.open(path, 'rt', encoding='ascii') as f:
            lines = (line.rstrip('\n') for line in f)
            for line in lines:
                need_that(line.startswith('CASE '), 'CASE expected')
                header = line[5:]
                certificate = Certificate(header)
                certificate.check(lines)
                accepted.append(header)
                leaves += certificate.leaves
    except (Reject, AssertionError, ValueError, KeyError, IndexError, ZeroDivisionError, EOFError, lzma.LZMAError) as e:
        return path, accepted, leaves, 'case "%s": %s %s' % (header, type(e).__name__, e)
    return path, accepted, leaves, None


def check_certificates(processes, folder):
    files = sorted(glob.glob(os.path.join(glob.escape(folder), 'mj_*.txt.xz')), key=os.path.getsize, reverse=True)
    if not files:
        print('  no files mj_*.txt.xz found; see RELEASE_FILES.txt')
        return False
    accepted, good = set(), True
    with multiprocessing.Pool(processes) as pool:
        for path, cases, leaves, error in pool.imap_unordered(check_file, files):
            accepted.update(cases)
            good = good and error is None
            print('  %-20s %3d cases, %6d leaves, %s' % (os.path.basename(path), len(cases), leaves,
                                                       'ACCEPTED' if error is None else 'REJECTED: ' + error), flush=True)
    missing = [c for _, c in needed_cases() if c not in accepted]
    print('  needed cases: %d, without an accepted certificate: %d' % (len(needed_cases()), len(missing)))
    for c in missing[:10]:
        print('    missing:', c)
    return good and not missing


def main():
    args = sys.argv[1:]
    processes = None
    if '-j' in args:
        i = args.index('-j')
        processes = int(args[i + 1])
        del args[i:i + 2]
    folder = os.path.dirname(os.path.abspath(__file__))
    if '-d' in args:
        i = args.index('-d')
        folder = args[i + 1]
        del args[i:i + 2]
    parts = args or ['counts', 'certificates']
    good = True
    start = time.time()
    for part in parts:
        if part == 'counts':
            print('Weight functions:')
            good = check_counts() and good
        elif part == 'cases':
            for step, c in needed_cases():
                print('%-5s %s' % (step, c))
        elif part == 'certificates':
            print('Certificates:')
            good = check_certificates(processes, folder) and good
        else:
            sys.exit(__doc__)
    print('(%.0f seconds)' % (time.time() - start))
    if not good:
        sys.exit('REJECTED')
    if not args:
        print('All parts accepted: X < 1.205 C under the conditions of Theorem Y.')


if __name__ == '__main__':
    main()
