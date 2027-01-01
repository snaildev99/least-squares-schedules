"""Exact numbers and the picture for section 9 of THREE_JOBS.md.

    python -I open_shapes.py

Reads the list of triangles from triangles.txt.gz, prints the areas and the open pieces, and writes
open_shapes.svg. It uses exact fractions and only the standard library. It does not check the certificates;
check_triangles.cpp does that.

A shape is a pair (a, b) in units of k, with c = 7 - a - b and 1 <= a <= b <= c. The sets below are open sets;
points on boundary lines do not matter for areas.
"""
import gzip
import os
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
N = 320                                    # all triangles are cut into triangles of side 1/320


def read_fine():
    """The accepted triangles, cut into fine triangles (i, j, u)."""
    fine, count = set(), 0
    with gzip.open(os.path.join(HERE, 'triangles.txt.gz'), 'rt') as f:
        for line in f:
            if not line.startswith('TRI'):
                continue
            n, i, j, u = map(int, line.split()[1:5])
            m = N // n
            assert m * n == N
            count += 1
            for x in range(m):
                for y in range(m):
                    for v in (0, 1):
                        inside = x + y + 1 - v < m if u else x + y + 1 - v >= m - (1 - v) and x + y + v >= m - (1 - v)
                        if inside:
                            fine.add((i * m + x, j * m + y, v))
    return fine, count


def corners(t):
    i, j, u = t
    p = [(i, j), (i + 1, j), (i, j + 1)] if u else [(i + 1, j + 1), (i, j + 1), (i + 1, j)]
    return [(F(N + x, N), F(N + y, N)) for x, y in p]


def clip(p, conditions):
    """The part of the convex polygon p with f >= 0 for all conditions f = (fa, fb, f0)."""
    for fa, fb, f0 in conditions:
        q = []
        for k in range(len(p)):
            s, t = p[k], p[(k + 1) % len(p)]
            x, y = fa * s[0] + fb * s[1] + f0, fa * t[0] + fb * t[1] + f0
            if x >= 0:
                q.append(s)
            if x * y < 0:
                r = F(x) / (x - y)
                q.append((s[0] + r * (t[0] - s[0]), s[1] + r * (t[1] - s[1])))
        p = q
    return p


def area(p):
    return abs(sum(p[k][0] * p[(k + 1) % len(p)][1] - p[(k + 1) % len(p)][0] * p[k][1] for k in range(len(p)))) / 2


def part(t, conditions):
    """The area of the part of the fine triangle t with f >= 0 for all conditions."""
    i, j, u = t
    p = [(i, j), (i + 1, j), (i, j + 1)] if u else [(i + 1, j + 1), (i, j + 1), (i + 1, j)]
    cut = False
    for fa, fb, f0 in conditions:
        v = [fa * (N + x) + fb * (N + y) + f0 * N for x, y in p]
        if max(v) <= 0:
            return 0
        cut = cut or min(v) < 0
    if not cut:
        return F(1, 2 * N * N)
    q = clip(corners(t), conditions)
    return area(q) if len(q) > 2 else 0


BIG = [(F(0), F(0)), (F(9), F(0)), (F(9), F(9)), (F(0), F(9))]
SHAPES = [(1, 0, -1), (-1, 1, 0), (-1, -2, 7)]             # a >= 1, b >= a, c >= b
LOW, HIGH = (-1, 0, 2), (1, 0, -2)                         # a <= 2, a >= 2
# What nikcron's step leaves open for a <= 2k:
#   H1:  b > a + k  and  3a < 5k
#   H2:  b <= a + k,  c > b + k,  (2a < 3k or 4b < 7k),  4a < 7k,  4c > 13k
H1 = [(-1, 1, -1), (-3, 0, 5)]
H2 = [(1, -1, 1), (-1, -2, 6), (-4, 0, 7), (-4, -4, 15)]
PARTS = [H1, H2 + [(-2, 0, 3)], H2 + [(2, 0, -3), (0, -4, 7)]]
# and for a > 2k:
H3 = [HIGH, (3, 3, -13)]                                   # 3c < 8k
H4 = [HIGH, (-3, -3, 13)]                                  # 3c >= 8k


def percent(x):
    return '%.3f%%' % (100 * float(x))


def outline(fine):
    """The boundary of a union of fine triangles, as closed paths with corners in units of 1/N."""
    edges = {}
    for i, j, u in fine:
        p = [(i, j), (i + 1, j), (i, j + 1)] if u else [(i + 1, j + 1), (i, j + 1), (i + 1, j)]
        for k in range(3):
            e = (p[k], p[(k + 1) % 3])
            if (e[1], e[0]) in edges:
                del edges[(e[1], e[0])]
            else:
                edges[e] = True
    after = {}
    for s, t in edges:
        after.setdefault(s, []).append(t)
    paths = []
    while after:
        start = min(after)
        path, here = [], start
        while True:
            path.append(here)
            t = after[here].pop()
            if not after[here]:
                del after[here]
            here = t
            if here == start:
                break
        m = len(path)
        paths.append([path[k] for k in range(m)
                      if (path[k][0] - path[k - 1][0]) * (path[(k + 1) % m][1] - path[k][1])
                      != (path[k][1] - path[k - 1][1]) * (path[(k + 1) % m][0] - path[k][0])])
    return paths


def main():
    fine, count = read_fine()
    everything = area(clip(BIG, SHAPES))
    low = area(clip(BIG, SHAPES + [LOW]))
    print('triangles in the file:', count)
    print('area of all shapes: %s, with a <= 2k: %s, with a > 2k: %s' % (everything, low, everything - low))

    covered = F(0)
    whole = 0
    for t in fine:
        s = part(t, SHAPES + [LOW])
        if s == F(1, 2 * N * N):
            whole += 1
        else:
            covered += s
    covered += F(whole, 2 * N * N)
    print('covered by Theorem T6: %s = %s of the shapes with a <= 2k' % (covered, percent(covered / low)))

    left = [area(clip(BIG, SHAPES + [LOW] + q)) for q in PARTS]
    print('left open by nikcron\'s step for a <= 2k: %s = %s of the shapes with a <= 2k' % (sum(left), percent(sum(left) / low)))
    print('   H1: %s, H2: %s' % (left[0], left[1] + left[2]))
    print('for a > 2k: H3: %s, H4: %s' % (area(clip(BIG, SHAPES + H3)), area(clip(BIG, SHAPES + H4))))

    # the fine triangles that are not covered, cut with the parts that nikcron's step leaves open
    open_area = {}
    for i in range(N):
        for j in range(i, 2 * N + 1):
            for u in (0, 1):
                t = (i, j, u)
                if t in fine:
                    continue
                s = sum(part(t, SHAPES + [LOW] + q) for q in PARTS)
                if s:
                    open_area[t] = s
    total = sum(open_area.values())
    print('left open by both for a <= 2k: %s = %s of the shapes with a <= 2k, %s of all shapes'
          % (total, percent(total / low), percent(total / everything)))

    # connected pieces
    pieces, todo = [], set(open_area)
    while todo:
        stack, piece = [todo.pop()], []
        while stack:
            i, j, u = t = stack.pop()
            piece.append(t)
            for s in ([(i, j, 0), (i - 1, j, 0), (i, j - 1, 0)] if u else [(i, j, 1), (i + 1, j, 1), (i, j + 1, 1)]):
                if s in todo:
                    todo.remove(s)
                    stack.append(s)
        pieces.append(piece)
    print('connected pieces (area, range of a, range of b, smallest b - a and c - b):')
    for piece in sorted(pieces, key=lambda p: -sum(open_area[t] for t in p)):
        points = [x for t in piece for q in PARTS for x in clip(corners(t), SHAPES + [LOW] + q)]
        a, b = [x for x, y in points], [y for x, y in points]
        print('  %.5f  a %.4f-%.4f  b %.4f-%.4f  b-a from %.4f to %.4f  c-b from %.4f to %.4f' % (
            sum(open_area[t] for t in piece), min(a), max(a), min(b), max(b),
            min(y - x for x, y in points), max(y - x for x, y in points),
            min(7 - x - 2 * y for x, y in points), max(7 - x - 2 * y for x, y in points)))
    write_picture(outline(fine), outline(set(open_area)))


def write_picture(ours, both):
    width, height, left, top, scale = 760, 860, 70, 92, 430
    def X(a): return left + (float(a) - 1) * scale
    def Y(b): return top + (3 - float(b)) * scale * 0.82
    def poly(p): return 'M' + 'L'.join('%.1f %.1f' % (X(x), Y(y)) for x, y in p) + 'Z'
    def grid(paths): return ''.join(poly([(1 + F(i, N), 1 + F(j, N)) for i, j in p]) for p in paths)
    shape, lowshape = clip(BIG, SHAPES), clip(BIG, SHAPES + [LOW])
    his = [clip(BIG, SHAPES + [LOW] + q) for q in PARTS]
    o = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" font-family="system-ui, sans-serif" font-size="14">' % (width, height),
         '<title>Shapes (a, b) of a busiest machine with three jobs that are excluded or open</title>',
         '<rect width="%d" height="%d" fill="#ffffff"/>' % (width, height),
         '<defs><clipPath id="low"><path d="%s"/></clipPath><clipPath id="his">%s</clipPath></defs>'
         % (poly(lowshape), ''.join('<path d="%s"/>' % poly(p) for p in his))]
    o.append('<path d="%s" fill="#f47230"/>' % poly(shape))
    o.append('<path d="%s" fill="#fbd0b5"/>' % poly(clip(BIG, SHAPES + H4)))
    o.append('<path d="%s" fill="#00b894"/>' % poly(lowshape))
    o.append('<g clip-path="url(#low)"><path d="%s" fill="#dcdcdc"/></g>' % grid(ours))
    o.append('<g clip-path="url(#his)"><path d="%s" fill="#f47230"/><path d="%s" fill="#257de0"/></g>' % (poly(lowshape), grid(ours)))
    o.append('<path d="%s" fill="none" stroke="#666666" stroke-width="1"/>' % poly(shape))
    o.append('<g stroke="#666666" stroke-width="1">')
    bottom = Y(1)
    for k in range(5):
        o.append('<path d="M%.1f %.1fv6"/>' % (X(1 + k / 4), bottom))
    for k in range(9):
        o.append('<path d="M%.1f %.1fh-6"/>' % (X(1), Y(1 + k / 4)))
    o.append('<path d="M%.1f %.1fV%.1f" stroke-dasharray="4 4"/></g>' % (X(2), bottom, Y(2.56)))
    o.append('<g fill="#666666">')
    for k in range(5):
        o.append('<text x="%.1f" y="%.1f" text-anchor="middle">%g</text>' % (X(1 + k / 4), bottom + 22, 1 + k / 4))
    for k in range(9):
        o.append('<text x="%.1f" y="%.1f" text-anchor="end">%g</text>' % (X(1) - 10, Y(1 + k / 4) + 5, 1 + k / 4))
    o.append('<text x="%.1f" y="%.1f" text-anchor="middle">a / k (smallest job)</text>' % (X(1.5), bottom + 46))
    o.append('<text x="%.1f" y="%.1f">b / k (middle job)</text>' % (14, top - 14))
    o.append('<text x="%.1f" y="%.1f">a = b</text><text x="%.1f" y="%.1f">b = c</text>' % (X(1.46), Y(1.38), X(1.55), Y(2.79)))
    o.append('<text x="%.1f" y="%.1f">a &gt; 2k, 3c &lt; 8k: open</text>' % (X(2.1), Y(2.52)))
    o.append('<text x="%.1f" y="%.1f">a &gt; 2k, 3c &#8805; 8k (H4):</text>' % (X(2.13), Y(1.98)))
    o.append('<text x="%.1f" y="%.1f">open only in a special case</text></g>' % (X(2.13), Y(1.98) + 18))
    for k, (colour, text) in enumerate((('#f47230', 'open'), ('#257de0', 'excluded by this note only'),
                                        ('#00b894', "excluded by nikcron's step only"), ('#dcdcdc', 'excluded by both'))):
        x = 14 + (0, 76, 290, 530)[k]
        o.append('<rect x="%d" y="22" width="14" height="14" fill="%s"/><text x="%d" y="34" fill="#191919">%s</text>' % (x, colour, x + 20, text))
    o.append('</svg>')
    with open(os.path.join(HERE, 'open_shapes.svg'), 'w', newline='\n') as f:
        f.write('\n'.join(o) + '\n')
    print('wrote open_shapes.svg')


if __name__ == '__main__':
    main()
