#!/usr/bin/env python3
"""Exact checker for the certificates of Theorem I in PEAKS.md (integer job sizes).

Standard library only. All decisions use integers.

    python -I check.py                  check every certificate in the folder "certificates"
    python -I check.py -j 8             the same with 8 processes (default: one per processor)
    python -I check.py 20 21            only C = 20 and C = 21
    python -I check.py 26:31            only C = 26, X = 31

The file c_C_X.txt.gz proves: if the sizes are positive integers and the jobs can be packed on the
m machines with all loads at most C, then no least-squares schedule has largest load X, for every m.
The format and the reason why these checks suffice are in section 7 of PEAKS.md.
"""
import argparse
import gzip
import os
import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import gcd
from multiprocessing import Pool

FOLDER = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificates")


class Rejected(Exception):
    pass


def need(condition, reason):
    if not condition:
        raise Rejected(reason)


def first_X(C):
    """The smallest largest load that Theorem I excludes."""
    return {24: 29, 25: 30, 26: 31}.get(C, (7 * C - 3) // 6 + 1)


def subset_sums(jobs):
    """Bit s of the result is 1 if some of the jobs have total size s."""
    bits = 1
    for a in jobs:
        bits |= bits << a
    return bits


def in_conflict(s1, load1, s2, load2):
    """Exchange condition: parts u, v of the machines with 0 < u - v < difference of the loads."""
    if load1 < load2:
        s1, load1, s2, load2 = s2, load2, s1, load1
    return any(s1 & (s2 << g) for g in range(1, load1 - load2))


def all_peaks(C, X):
    """All multisets of sizes in X-C+1..C with sum X."""
    def extend(rest, largest, jobs):
        if rest == 0:
            yield tuple(jobs)
        for a in range(min(rest, largest), X - C, -1):
            yield from extend(rest - a, a, jobs + [a])
    return list(extend(X, C, []))


def all_types(C, X, peak):
    """All machine types that can occur next to the peak."""
    peak_sums = subset_sums(peak)
    result = []
    for load in range(X + 1):
        smallest = max(1, load - C + 1)
        # A machine of this load is in conflict with the peak if it has a subset sum in `bad`.
        bad = 0
        for u in range(1, X + 1):
            if peak_sums >> u & 1:
                for g in range(1, min(u, X - load - 1) + 1):
                    bad |= 1 << (u - g)

        def extend(rest, largest, jobs, sums):
            if sums & bad:
                return
            if rest == 0:
                result.append(tuple(jobs))
                return
            for a in range(min(rest, largest), smallest - 1, -1):
                extend(rest - a, a, jobs + [a], sums | sums << a)
        extend(load, C, [], 1)
    return result


def parse_jobs(text, C):
    if text == "0":
        return ()
    jobs = tuple(sorted(map(int, text.split(",")), reverse=True))
    need(jobs[-1] >= 1 and jobs[0] <= C, "bad job size")
    return jobs


class PeakChecker:
    """Checks the case tree for one peak. Sets of types are bit masks."""

    def __init__(self, C, X, peak, types, sets, tree):
        self.C, self.peak, self.types, self.tree = C, peak, types, tree
        index = {t: i for i, t in enumerate(types)}
        need(len(index) == len(types), "a type is listed twice")
        need(peak in index, "the peak is not in the list")
        need(all(t in index for t in all_types(C, X, peak)), "a machine type is missing")
        self.p = index[peak]
        n = len(types)
        sums = [subset_sums(t) for t in types]
        loads = [sum(t) for t in types]
        self.conflicts = [0] * n
        for i in range(n):
            for j in range(i):
                if in_conflict(sums[i], loads[i], sums[j], loads[j]):
                    self.conflicts[i] |= 1 << j
                    self.conflicts[j] |= 1 << i
        self.sets_with = [[] for _ in range(n)]
        for members, new in sets:
            need(len(set(members)) == len(members), "a type is repeated in a line n")
            self.check_rearrangement(members, new)
            mask = sum(1 << i for i in members)
            for i in members:
                self.sets_with[i].append(mask)
        self.all_but_peak = ((1 << n) - 1) & ~(1 << self.p)
        self.leaves = 0
        self.pos = 0
        self.subtree(*self.use(0, 0, False, self.p), {}, {})
        need(self.pos == len(tree), "text after the end of the tree")

    def check_rearrangement(self, members, new):
        """The same jobs on the same number of machines with a smaller sum of squares."""
        need(all(0 <= i < len(self.types) for i in members), "bad type number")
        old = [self.types[i] for i in members]
        need(len(old) == len(new), "different numbers of machines")
        need(Counter(a for t in old for a in t) == Counter(a for t in new for a in t), "different jobs")
        need(sum(sum(t) ** 2 for t in new) < sum(sum(t) ** 2 for t in old), "no improvement")

    # A state is (used, excluded, contradiction).

    def use(self, used, excluded, contradiction, b):
        used |= 1 << b
        excluded |= self.conflicts[b]
        for mask in self.sets_with[b]:
            rest = mask & ~used
            if rest == 0:
                contradiction = True
            elif rest & (rest - 1) == 0:          # exactly one member is not known to be used
                excluded |= rest
        return used, excluded, contradiction or used & excluded != 0

    def exclude(self, used, excluded, contradiction, b):
        excluded |= 1 << b
        return used, excluded, contradiction or used & excluded != 0

    def token(self):
        kind = self.tree[self.pos:self.pos + 1]
        need(kind != "" and kind in "BACUM", "bad tree")
        self.pos += 1
        if kind == "C":
            return kind, ""
        end = self.tree.find(";", self.pos)
        need(end >= 0, "bad tree")
        text = self.tree[self.pos:end]
        self.pos = end + 1
        return kind, text

    def subtree(self, used, excluded, contradiction, copies, cap):
        """copies[b] = known number of copies of b (1 if absent), cap[b] = largest possible number."""
        cap = dict(cap)
        while True:
            kind, text = self.token()
            if kind == "C":
                need(contradiction, "leaf C without a contradiction")
                return
            if kind == "U":
                self.leaves += 1
                need(contradiction or self.weight_leaf(text, excluded, cap), "leaf U fails")
                return
            if kind == "M":
                members, new = text.split("|")
                members = list(map(int, members.split(",")))
                self.check_rearrangement(members, [parse_jobs(s, self.C) for s in new.split()])
                for b, q in Counter(members).items():
                    need(used >> b & 1 and q <= copies.get(b, 1), "leaf M uses too many copies")
                return
            b = int(text)
            need(0 <= b < len(self.types), "bad type number")
            if kind == "B":
                self.subtree(*self.use(used, excluded, contradiction, b), copies, cap)
                used, excluded, contradiction = self.exclude(used, excluded, contradiction, b)
            else:
                need(used >> b & 1 and b != self.p and b not in cap, "node A is not allowed here")
                known = copies.get(b, 1)
                self.subtree(used, excluded, contradiction, {**copies, b: known + 1}, cap)
                cap[b] = known

    def weight_leaf(self, text, excluded, cap):
        """Is some exact version of the printed weights a valid weight leaf?"""
        need(text.endswith(","), "bad weights")
        printed = tuple(text[:-1].split(","))
        need(len(printed) == self.C, "bad weights")
        for bound in (60, 1000, 20000, 10 ** 6):
            v, Q = exact_weights(printed, bound)
            if v is None:                                  # some bin has value above Q
                continue
            surplus = sum([v[a] for a in self.peak]) - Q
            rest = self.all_but_peak & ~excluded
            while rest and surplus > 0:
                b = rest.bit_length() - 1
                rest ^= 1 << b
                deficit = Q - sum([v[a] for a in self.types[b]])
                if deficit > 0:
                    surplus = surplus - cap[b] * deficit if b in cap else 0
            if surplus > 0:
                return True
        return False


@lru_cache(maxsize=10000)
def exact_weights(printed, bound):
    """Round the decimals to fractions v[a]/Q. Return (None, Q) if a set of load <= C has value above Q."""
    exact = [Fraction(w).limit_denominator(bound) for w in printed]
    Q = 1
    for w in exact:
        Q = Q * w.denominator // gcd(Q, w.denominator)
    v = [0] + [int(w * Q) for w in exact]
    best = [0] * len(v)                                    # best[s] = largest value of a set of jobs of load <= s
    for s in range(1, len(v)):
        best[s] = max(best[s - 1], max([best[s - a] + v[a] for a in range(1, s + 1)]))
    return (v if best[-1] <= Q else None), Q


def check_file(task):
    """Check the peaks number part, part + parts, ... of one file."""
    C, X, part, parts = task
    sys.setrecursionlimit(20000)
    peaks = all_peaks(C, X)
    mine = set(peaks[part::parts])
    todo = set(mine)
    leaves = 0
    peak = None
    try:
        with gzip.open(os.path.join(FOLDER, "c_%d_%d.txt.gz" % (C, X)), "rt", encoding="ascii") as f:
            for line in f:
                kind, rest = line[0], line[1:].strip()
                if kind == "P":
                    c, x, _, jobs = rest.split()
                    need((int(c), int(x)) == (C, X), "wrong C or X")
                    peak, types, sets = parse_jobs(jobs, C), [], []
                elif peak not in mine:
                    continue
                elif kind == "c":
                    types = [parse_jobs(s, C) for s in rest.split()]
                elif kind == "n":
                    old, new = rest.split("|")
                    sets.append((tuple(map(int, old.split())), [parse_jobs(s, C) for s in new.split()]))
                elif kind == "t":
                    leaves += PeakChecker(C, X, peak, types, sets, rest).leaves
                    todo.discard(peak)
                else:
                    need(False, "unknown line")
        need(not todo, "no certificate for the peaks %s" % sorted(todo))
    except (Rejected, ValueError, IndexError, OSError, EOFError) as e:
        return task, "%s: %s" % (type(e).__name__, e), 0, 0
    return task, None, leaves, len(mine)


def main():
    parser = argparse.ArgumentParser(description="Exact checker for the certificates of Theorem I.")
    parser.add_argument("cases", nargs="*", help="C or C:X (default: all C from 3 to 26)")
    parser.add_argument("-j", type=int, default=os.cpu_count() or 1, help="number of processes")
    args = parser.parse_args()
    wanted = []
    for case in args.cases or map(str, range(3, 27)):
        C, _, X = case.partition(":")
        C = int(C)
        if not 3 <= C <= 26:
            parser.error("C must be between 3 and 26")
        Xs = range(first_X(C), 2 * C - 1)
        if X and int(X) not in Xs:
            parser.error("for C = %d, X must be between %d and %d" % (C, Xs[0], Xs[-1]))
        wanted += [(C, x) for x in ([int(X)] if X else Xs)]
    tasks, absent = [], []
    for C, X in wanted:
        name = os.path.join(FOLDER, "c_%d_%d.txt.gz" % (C, X))
        if os.path.exists(name):
            size = os.path.getsize(name)
            parts = min(len(all_peaks(C, X)), 1 + size // 200000)
            tasks += [(size / parts, (C, X, part, parts)) for part in range(parts)]
        else:
            absent.append((C, X))
    tasks = [t for _, t in sorted(tasks, reverse=True)]
    failed, leaves, peaks = {}, Counter(), Counter()
    with Pool(max(1, args.j)) as pool:
        for (C, X, part, parts), error, n, p in pool.imap_unordered(check_file, tasks):
            leaves[C] += n
            peaks[C] += p
            if error:
                failed[C, X] = error
                print("C=%d X=%d part %d of %d: REJECTED, %s" % (C, X, part + 1, parts, error), flush=True)
    for C in sorted({C for C, _ in wanted}):
        Xs = [X for c, X in wanted if c == C]
        bad = [X for X in Xs if (C, X) in failed]
        gone = [X for X in Xs if (C, X) in absent]
        good = [X for X in Xs if X not in bad and X not in gone]
        text = "C=%d: " % C
        if good:
            text += "verified X = %s (%d peaks, %d leaves U)." % (", ".join(map(str, good)), peaks[C], leaves[C])
        if good == list(range(first_X(C), 2 * C - 1)):
            text += " So the largest load is at most %d." % (first_X(C) - 1)
        if gone:
            text += " No file for X = %s, see RELEASE_FILES.txt." % ", ".join(map(str, gone))
        if bad:
            text += " REJECTED: X = %s." % ", ".join(map(str, bad))
        print(text)
    print("Some certificates were REJECTED." if failed else
          "All files present were verified, but %d files are absent." % len(absent) if absent else
          "All certificates verified.")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
