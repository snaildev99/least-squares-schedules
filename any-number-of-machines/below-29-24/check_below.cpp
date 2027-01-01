// check_below.cpp: checks the certificates behind the theorem of BELOW_29_24.md.
//
//   g++ -O2 -std=c++17 -o check_below check_below.cpp && xz -dc *.txt.xz | ./check_below
//
// With two numbers, ./check_below i n  checks only the statements number i, i+n, i+2n, ...
// (0 <= i < n), so that the work can be divided. All n parts must be run.
//
// Every decision is made with 64-bit integers. Floating-point numbers occur only in part 6,
// which GUESSES rearrangements and multipliers. A guess counts only after the exact test
// accept() in part 5. An error in part 6 can make the program reject a correct certificate,
// but it cannot make it accept a wrong one.
//
// The names (X1) to (X7), (F1) to (F8), (W1) to (W3) and Rules E, P, W, J are those of the note.
//
// The unit of size is 1/2400. So the bin size is 2400 and the busiest machine P has load 2899.

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>

using std::vector;
typedef long long I;

static const int BIN = 2400;        // bin size
static const int D = 499;           // excess of P
static const int TOP = BIN + D;     // load of P
static const int CELL = 20;         // weights are constant on the cells [20i, 20i+20)
static const int CELLS = 120;
static const int PADS = 2;          // number of extra machines with one job of size BIN
static const int MAXEND = 3000;     // no interval in a certificate may end above this
static const int MAXC = 40;         // largest number of coordinates
static const int MAXM = 16;         // more than the largest number of machines in a rearrangement (9)

// ---------------------------------------------------------------------------------------------
// 1. Types, statements, and how they are read
// ---------------------------------------------------------------------------------------------

struct Iv { int a, b; };            // the sizes s with a <= s < b (for jobs of P: a <= s <= b)

// A type: single jobs in nonincreasing order, and a rest. All jobs of the rest are <= D.
enum Kind {
  NONE,     // no rest
  SOME,     // at least one job in the rest; total size of the rest in rest[0]
  MAYBE,    // a rest that may be empty; total size in rest[0], which begins at 0
  TWO       // the rest is divided into two nonempty bundles, the larger in rest[0], the smaller
};          // in rest[1]; together they are >= theta
struct Type {
  vector<Iv> job;
  Kind kind = NONE;
  int theta = 0;                    // used only if kind == TWO
  vector<Iv> rest;
  int parts() const { return (int)(job.size() + rest.size()); }
  Iv& part(int i) { return i < (int)job.size() ? job[i] : rest[i - job.size()]; }
  Iv part(int i) const { return i < (int)job.size() ? job[i] : rest[i - job.size()]; }
  bool nonempty() const { return kind == SOME || kind == TWO; }
};

// The statement: there is no P with p in `p` and middle jobs in `mid` together with different
// other columns of the types T[0], T[1], ...
struct Statement {
  Iv p;
  vector<Iv> mid;
  vector<Type> T;
  bool split = false;               // line J: split part sj of type si at sm (sj = -1: rest empty or not)
  int si = 0, sj = 0, sm = 0;
  int B = 0;                        // line W: budget and weight of every cell
  vector<int> w;
};

static vector<Statement> S;         // the statements of the current file
static vector<Iv> mids;             // middle jobs of P in the statement that is being checked

struct BadInput { std::string what; };

struct Reader {                     // reads the numbers and letters of one line
  const std::string& s; size_t i = 0;
  explicit Reader(const std::string& line) : s(line) {}
  void skip() { while (i < s.size() && (s[i] == ' ' || s[i] == '\r' || s[i] == '\t')) i++; }
  bool end() { skip(); return i >= s.size(); }
  char letter() { skip(); if (i >= s.size()) throw BadInput{"line too short"}; return s[i++]; }
  int number(int lo, int hi) {
    skip();
    bool neg = i < s.size() && s[i] == '-'; if (neg) i++;
    if (i >= s.size() || s[i] < '0' || s[i] > '9') throw BadInput{"number expected"};
    I v = 0;
    while (i < s.size() && s[i] >= '0' && s[i] <= '9') { v = 10 * v + (s[i++] - '0'); if (v > 1000000000) throw BadInput{"number too large"}; }
    if (neg) v = -v;
    if (v < lo || v > hi) throw BadInput{"number out of range"};
    return (int)v;
  }
  Iv interval() { Iv v; v.a = number(0, MAXEND); v.b = number(0, MAXEND); if (v.a >= v.b) throw BadInput{"empty interval"}; return v; }
};

static Statement readStatement(const std::string& line, int peakJobs) {
  Reader in(line); Statement s;
  s.p = in.interval();
  for (int i = 0; i < peakJobs - 2; i++) s.mid.push_back(in.interval());
  int r = in.number(0, 5);
  while (r--) {
    Type t; int k = in.number(1, 5); char c = in.letter();
    if (c == 'N') t.kind = NONE; else if (c == 'S') t.kind = SOME; else if (c == 'M') t.kind = MAYBE; else if (c == 'T') t.kind = TWO; else throw BadInput{"unknown kind of rest"};
    if (t.kind == TWO) t.theta = in.number(1, D);
    for (int i = 0; i < k; i++) t.job.push_back(in.interval());
    for (int i = 0; i < (t.kind == NONE ? 0 : t.kind == TWO ? 2 : 1); i++) t.rest.push_back(in.interval());
    if (t.kind == MAYBE && t.rest[0].a != 0) throw BadInput{"a rest that may be empty must begin at 0"};
    s.T.push_back(t);
  }
  char c = in.letter();
  if (c == 'J') {
    s.split = true; s.si = in.number(0, 5); s.sj = in.number(-1, 10); s.sm = in.number(0, MAXEND);
  } else if (c == 'W') {
    s.B = in.number(1, 1000000); int n = in.number(0, CELLS), last = -1;
    s.w.assign(CELLS, 0);
    while (n--) { int cell = in.number(last + 1, CELLS - 1), v = in.number(0, 1000000); for (int i = cell; i < CELLS; i++) s.w[i] = v; last = cell; }
  } else throw BadInput{"W or J expected"};
  if (!in.end()) throw BadInput{"line too long"};
  return s;
}

// ---------------------------------------------------------------------------------------------
// 2. Inclusion of types, and earlier statements
// ---------------------------------------------------------------------------------------------

static bool inside(Iv x, Iv y) { return y.a <= x.a && x.b <= y.b; }

// Is every column of type t also of type e? Jobs of t that e does not list go into the rest of e.
static bool includes(const Type& e, const Type& t) {
  size_t k = e.job.size(), n = t.job.size();
  if (n < k) return false;
  for (size_t i = 0; i < k; i++) if (!inside(t.job[i], e.job[i])) return false;
  if (e.kind == NONE) return n == k && t.kind == NONE;
  if (e.kind == TWO) return n == k && t.kind == TWO && t.theta == e.theta && inside(t.rest[0], e.rest[0]) && inside(t.rest[1], e.rest[1]);
  for (size_t i = k; i < n; i++) if (t.job[i].b > D) return false;           // jobs of a rest are <= D
  if (n == k && t.kind == NONE) return e.kind == MAYBE;                      // the rest is empty
  if (e.kind == SOME && n == k && !t.nonempty()) return false;
  Iv sum = {0, 0};
  for (size_t i = k; i < n; i++) { sum.a += t.job[i].a; sum.b += t.job[i].b; }
  for (const Iv& v : t.rest) { sum.a += v.a; sum.b += v.b; }
  return inside(sum, e.rest[0]);
}

typedef vector<const Type*> Columns;  // different columns other than P, given by their types

// Can the types e.T[i], e.T[i+1], ... be matched with different unused columns of q?
static bool match(const Statement& e, const Columns& q, size_t i, unsigned used) {
  if (i == e.T.size()) return true;
  for (size_t j = 0; j < q.size(); j++)
    if (!(used >> j & 1) && includes(e.T[i], *q[j]) && match(e, q, i + 1, used | 1u << j)) return true;
  return false;
}

static const int BUCKETS = MAXEND / CELL + 1;
static vector<int> bucket[BUCKETS];   // statements, sorted by the first job of their first type
static void makeBuckets() {
  for (auto& b : bucket) b.clear();
  for (size_t i = 0; i < S.size(); i++) if (!S[i].T.empty()) { Iv v = S[i].T[0].job[0]; for (int q = v.a / CELL; q <= (v.b - 1) / CELL; q++) bucket[q].push_back((int)i); }
}

// Rule P. Does a statement with number < now exclude the columns q, for all p in the interval?
static bool excludedEarlier(size_t now, Iv p, const Columns& q) {
  for (size_t j = 0; j < q.size(); j++) for (int i : bucket[q[j]->job[0].a / CELL]) {
    if ((size_t)i >= now) break;                                             // never a later statement
    const Statement& e = S[i];
    if (!inside(p, e.p) || e.T.size() > q.size() || !includes(e.T[0], *q[j])) continue;
    bool ok = true;
    for (size_t t = 0; t < mids.size(); t++) ok = ok && inside(mids[t], e.mid[t]);
    if (ok && match(e, q, 1, 1u << j)) return true;
  }
  return false;
}

// ---------------------------------------------------------------------------------------------
// 3. Types that no column has: rules (X1) to (X7)
// ---------------------------------------------------------------------------------------------

static bool impossible(int p1, const Type& c) {
  int k = (int)c.job.size(), h = TOP - p1, lambda = p1 - D;                  // bounds for h and lambda
  I lo = 0, jobsHi = 0;
  for (const Iv& v : c.job) { lo += v.a; jobsHi += v.b; }
  for (const Iv& v : c.rest) lo += v.a;
  if (lo > TOP) return true;                                                 // (X1) load <= load of P
  if (jobsHi <= h) return true;                                              // (X2) the single jobs total >= h
  for (const Iv& v : c.job) if (lo - v.a >= BIN) return true;                // (X3) load without one part < 1
  if (c.nonempty()) for (const Iv& v : c.rest) if (lo - v.a >= BIN) return true;
  if (k > 1 && c.job[0].a + c.job[1].a >= BIN) return true;                  // (X4) two jobs total < 1
  for (int i = 0; i + 1 < k; i++) if (c.job[i].b <= c.job[i + 1].a) return true;  // (X5) order
  // (X6) A job >= lambda and <= D is the only job <= D. The lower end must be >= p1 - D.
  if (k > 1 && c.job[k - 2].b <= D && c.job[k - 2].a >= lambda) return true;
  if (c.nonempty() && c.job[k - 1].b <= D && c.job[k - 1].a >= lambda) return true;
  if (c.kind == TWO && (c.rest[0].b <= c.rest[1].a || c.rest[0].b + c.rest[1].b <= c.theta)) return true;  // (X7)
  return false;
}

// ---------------------------------------------------------------------------------------------
// 4. Coordinates and facts
// ---------------------------------------------------------------------------------------------

// The coordinates are p, the middle jobs of P, and all parts of the given columns. The items
// that can be moved are the largest job of P (item 0, size TOP minus the other jobs of P) and
// one item for each coordinate. Machine 0 is P, machines 1, 2, ... are the columns, and the
// last PADS machines each hold a fixed job of size BIN.
struct Lin { I c; I v[MAXC]; };       // c + sum of v[i] * (coordinate i)
struct Box {
  int n = 0, peak = 0;                // number of coordinates; the first `peak` belong to P
  int machines = 0;                   // P and the columns, without the pads
  I lo[MAXC], hi[MAXC];
  int home[MAXC + 1];                 // machine of each item; item i+1 is coordinate i
  vector<Lin> fact;                   // linear functions that are >= 0
  int items() const { return n + 1; }
};

static Lin constant(I c) { Lin a; a.c = c; std::fill(a.v, a.v + MAXC, (I)0); return a; }
static void add(Lin& a, I f, const Lin& b) { a.c += f * b.c; for (int i = 0; i < MAXC; i++) a.v[i] += f * b.v[i]; }
static void range(const Box& g, const Lin& a, I& mn, I& mx) {
  mn = mx = a.c;
  for (int i = 0; i < g.n; i++) { I u = a.v[i] * g.lo[i], w = a.v[i] * g.hi[i]; mn += std::min(u, w); mx += std::max(u, w); }
}
static void addFact(Box& g, const Lin& a) { I mn, mx; range(g, a, mn, mx); if (mn < 0) g.fact.push_back(a); }  // facts that are clear in the box are not needed

// Fills g with the closed box of the sizes and the facts (F1) to (F8). False if it is too large.
static bool build(Box& g, Iv p, const Columns& cs) {
  g.n = 0; g.fact.clear(); g.home[0] = 0;
  auto coordinate = [&](Iv v, int machine) { g.lo[g.n] = v.a; g.hi[g.n] = v.b; g.home[g.n + 1] = machine; return g.n++; };
  size_t total = 1 + mids.size();
  for (auto* c : cs) { total += c->job.size() + c->rest.size(); if (c->parts() > 7) return false; }
  if (total > MAXC || cs.size() > 6) return false;
  coordinate(p, 0); for (const Iv& v : mids) coordinate(v, 0);
  g.peak = g.n; g.machines = 1 + (int)cs.size();
  auto single = [&](int i) { Lin a = constant(0); a.v[i] = 1; return a; };
  // the jobs of P in nondecreasing order
  vector<Lin> P; Lin largest = constant(TOP);
  for (int i = 0; i < g.peak; i++) { P.push_back(single(i)); add(largest, -1, P[i]); }
  P.push_back(largest);
  if (g.peak > 1) for (int i = 0; i < g.peak; i++) { Lin a = P[i + 1]; add(a, -1, P[i]); addFact(g, a); }   // (F1)
  // all subsets Q of P except the empty one and P itself, with their smallest size in the box
  vector<Lin> Q; vector<I> Qlow;
  for (int s = 1; s + 1 < 1 << P.size(); s++) {
    Lin a = constant(0); for (size_t i = 0; i < P.size(); i++) if (s >> i & 1) add(a, 1, P[i]);
    I mn, mx; range(g, a, mn, mx); Q.push_back(a); Qlow.push_back(mn);
  }
  for (size_t t = 0; t < cs.size(); t++) {
    const Type& c = *cs[t]; vector<int> id; int k = (int)c.job.size();
    for (const Iv& v : c.job) id.push_back(coordinate(v, (int)t + 1));
    for (const Iv& v : c.rest) id.push_back(coordinate(v, (int)t + 1));
    int m = (int)id.size();
    Lin L = constant(0), R = constant(0);                                    // load, and size of the rest
    for (int i = 0; i < m; i++) { L.v[id[i]] = 1; if (i >= k) R.v[id[i]] = 1; }
    Lin a = constant(TOP); add(a, -1, L); addFact(g, a);                     // (F2) load <= TOP
    a = L; add(a, -1, R); add(a, 1, P[0]); a.c -= TOP; addFact(g, a);        // (F3) the single jobs total >= h
    for (int i = 0; i < m; i++) if (i < k || c.nonempty()) { a = constant(BIN); add(a, -1, L); a.v[id[i]] += 1; addFact(g, a); }  // (F4)
    for (int i = 0; i < k; i++) for (int j = 0; j < i; j++) { a = constant(BIN); a.v[id[i]] = a.v[id[j]] = -1; addFact(g, a); }   // (F5)
    for (int i = 0; i + 1 < k; i++) { a = single(id[i]); a.v[id[i + 1]] = -1; addFact(g, a); }                                    // (F6)
    if (c.kind == TWO) {                                                     // (F7)
      a = single(id[k]); a.v[id[k + 1]] = -1; addFact(g, a);
      a = R; a.c -= c.theta; addFact(g, a);
    }
    for (int s = 1; s < 1 << m; s++) {                                       // (F8) exchange of s and Q
      I most = 0; for (int i = 0; i < m; i++) if (s >> i & 1) most += g.hi[id[i]];
      for (size_t q = 0; q < Q.size(); q++) if (most <= Qlow[q]) {           // then s is smaller than Q
        a = Q[q]; add(a, 1, L); a.c -= TOP; for (int i = 0; i < m; i++) if (s >> i & 1) a.v[id[i]] -= 1;
        addFact(g, a);
      }
    }
  }
  return true;
}

// ---------------------------------------------------------------------------------------------
// 5. The exact test
// ---------------------------------------------------------------------------------------------

typedef vector<int> Deal;             // a rearrangement: the new machine of every item

// A linear function that is at most (old cost) - (new cost) in the whole box. The cost is the
// sum of (load - BIN)^2 over the machines. Old squares: a^2 >= 2ca - c^2. New squares:
// b^2 <= (u+v)b - uv for u <= b <= v.
static Lin gainBound(const Box& g, const Deal& to) {
  const int M = g.machines + PADS;
  static vector<Lin> before, after;
  before.assign(M, constant(0)); after.assign(M, constant(0));
  vector<char> changed(M, 0);
  for (int k = 0; k < g.machines; k++) before[k].c = after[k].c = -BIN;      // a pad has load BIN, deviation 0
  for (int j = 0; j < g.items(); j++) {
    if (g.home[j] != to[j]) changed[g.home[j]] = changed[to[j]] = 1;
    for (Lin* d : {&before[g.home[j]], &after[to[j]]}) {
      if (j == 0) { d->c += TOP; for (int i = 0; i < g.peak; i++) d->v[i] -= 1; } else d->v[j - 1] += 1;
    }
  }
  Lin r = constant(0);
  for (int k = 0; k < M; k++) if (changed[k]) {
    I u, v; range(g, before[k], u, v); I c = (u + v) / 2;
    add(r, 2 * c, before[k]); r.c -= c * c;
    range(g, after[k], u, v);
    add(r, -(u + v), after[k]); r.c += u * v;
  }
  return r;
}

// Rule E. Is  sum l[k] * gain[k]  -  sum m[j] * fact[j]  positive in the whole box? Here gain[k] is a
// gainBound. All l, m must be >= 0. Then no columns with sizes in this box exist.
// The size limits make sure that no 64-bit number overflows: the sum below is at most
// 2^23 * 2^35 + 2^40 * 2^14 + 40 * (2^23 * 2^21 + 2^40 * 2^2) * 2^12 < 2^63.
static bool accept(const Box& g, const vector<Lin>& gain, const vector<I>& l, const vector<I>& m) {
  I sumL = 0, sumM = 0;
  for (size_t k = 0; k < gain.size(); k++) {
    if (l[k] < 0 || l[k] > (I)1 << 23) return false;
    sumL += l[k]; if (std::llabs(gain[k].c) > (I)1 << 35) return false;
    for (int i = 0; i < g.n; i++) if (std::llabs(gain[k].v[i]) > (I)1 << 21) return false;
  }
  for (size_t j = 0; j < g.fact.size(); j++) {
    if (m[j] < 0 || m[j] > (I)1 << 40) return false;
    sumM += m[j]; if (std::llabs(g.fact[j].c) > 1 << 14) return false;
    for (int i = 0; i < g.n; i++) if (std::llabs(g.fact[j].v[i]) > 4) return false;
  }
  if (sumL > (I)1 << 23 || sumM > (I)1 << 40) return false;
  Lin sum = constant(0);
  for (size_t k = 0; k < gain.size(); k++) if (l[k]) add(sum, l[k], gain[k]);
  for (size_t j = 0; j < g.fact.size(); j++) if (m[j]) add(sum, -m[j], g.fact[j]);
  I mn, mx; range(g, sum, mn, mx);
  return mn > 0;
}

// ---------------------------------------------------------------------------------------------
// 6. The search for rearrangements and multipliers (floating point, not trusted)
// ---------------------------------------------------------------------------------------------
// Here sizes are divided by BIN, so that the bin size is 1.

static long effort = 400;             // limit for the depth-first search; raised if a statement fails

// 6a. Good rearrangements at one point of the box. The cost that is made small is the linear
// bound of part 5: a machine with a new set of items pays the value of the chord, a machine
// that keeps its items pays what it paid before.
struct DealSearch {
  int n, real, M;                     // items, machines without pads, all machines
  double size[MAXC + 1], low[MAXC + 1], high[MAXC + 1];
  unsigned long long oldSet[MAXM]; double paid[MAXM];

  double cost(int k, unsigned long long set, double load, double lo, double hi) const {
    if (k >= real && !set) return 0;
    if (k < real) for (int o = 0; o < real; o++) if (set == oldSet[o]) return paid[o];
    return (load - 1) * (load - 1) + (load - lo) * (hi - load);
  }

  // hill climbing: move one item or exchange two items while this helps
  double climb(Deal& t) const {
    double L[MAXM], A[MAXM], H[MAXM], C[MAXM]; unsigned long long W[MAXM];
    for (int k = 0; k < M; k++) { L[k] = A[k] = H[k] = k < real ? 0 : 1; W[k] = 0; }
    for (int j = 0; j < n; j++) { int k = t[j]; L[k] += size[j]; A[k] += low[j]; H[k] += high[j]; W[k] |= 1ull << j; }
    for (int k = 0; k < M; k++) C[k] = cost(k, W[k], L[k], A[k], H[k]);
    auto move = [&](int i, int k) {
      int f = t[i]; L[f] -= size[i]; A[f] -= low[i]; H[f] -= high[i]; W[f] &= ~(1ull << i);
      L[k] += size[i]; A[k] += low[i]; H[k] += high[i]; W[k] |= 1ull << i; t[i] = k;
    };
    for (int round = 0; round < 60; round++) {
      double best = 1e-9; int bi = -1, bj = -1, bk = -1;
      for (int i = 0; i < n; i++) {
        int f = t[i]; unsigned long long ib = 1ull << i;
        for (int k = 0; k < M; k++) if (k != f) {
          double gain = C[f] + C[k] - cost(f, W[f] & ~ib, L[f] - size[i], A[f] - low[i], H[f] - high[i]) - cost(k, W[k] | ib, L[k] + size[i], A[k] + low[i], H[k] + high[i]);
          if (gain > best) { best = gain; bi = i; bj = -1; bk = k; }
        }
        for (int j = i + 1; j < n; j++) if (t[j] != f) {
          int k = t[j]; unsigned long long jb = 1ull << j; double s = size[j] - size[i], a = low[j] - low[i], h = high[j] - high[i];
          double gain = C[f] + C[k] - cost(f, (W[f] & ~ib) | jb, L[f] + s, A[f] + a, H[f] + h) - cost(k, (W[k] & ~jb) | ib, L[k] - s, A[k] - a, H[k] - h);
          if (gain > best) { best = gain; bi = i; bj = j; }
        }
      }
      if (bi < 0) break;
      if (bj < 0) move(bi, bk); else { int a = t[bi], b = t[bj]; move(bi, b); move(bj, a); }
      for (int k = 0; k < M; k++) C[k] = cost(k, W[k], L[k], A[k], H[k]);
    }
    double sum = 0; for (int k = 0; k < M; k++) sum += C[k];
    return sum;
  }

  // depth-first search for a small sum of squares; largest items first
  int order[MAXC + 1], now[MAXC + 1]; double s[MAXC + 1], left[MAXC + 2], load[MAXM], bestCost, oldCost;
  long nodes; vector<Deal> found;     // the last three improvements, the best one first
  double fill(double rest) const {    // smallest cost if the rest could be poured like water
    double t[MAXM]; std::copy(load, load + M, t); std::sort(t, t + M);
    double sum = 0, c = 0; int k = 0;
    while (k < M && (k == 0 || t[k] * k - sum < rest)) sum += t[k++];
    double level = (sum + rest) / k; c = k * (level - 1) * (level - 1);
    for (; k < M; k++) c += (t[k] - 1) * (t[k] - 1);
    return c;
  }
  void descend(int i) {
    if (nodes-- <= 0 || fill(left[i]) > bestCost - 1e-7) return;
    if (i == n) {
      bestCost = 0; for (int k = 0; k < M; k++) bestCost += (load[k] - 1) * (load[k] - 1);
      Deal t(n); for (int j = 0; j < n; j++) t[order[j]] = now[j];
      found.insert(found.begin(), t); if (found.size() > 3) found.pop_back();
      if (bestCost < oldCost - .003) nodes = 0;
      return;
    }
    int o[MAXM]; for (int k = 0; k < M; k++) o[k] = k;
    std::sort(o, o + M, [&](int a, int b) { return load[a] != load[b] ? load[a] < load[b] : a < b; });
    for (int q = 0; q < M; q++) {
      if (q && std::fabs(load[o[q]] - load[o[q - 1]]) < 1e-11) continue;
      int k = o[q]; now[i] = k; load[k] += s[i]; descend(i + 1); load[k] -= s[i];
    }
  }
  bool depthFirst(double old) {
    for (int i = 0; i < n; i++) order[i] = i;
    std::sort(order, order + n, [&](int a, int b) { return size[a] != size[b] ? size[a] > size[b] : a < b; });
    left[n] = 0; for (int i = n - 1; i >= 0; i--) { s[i] = size[order[i]]; left[i] = left[i + 1] + s[i]; }
    for (int k = 0; k < M; k++) load[k] = k < real ? 0 : 1;
    found.clear(); nodes = effort; bestCost = oldCost = old; descend(0);
    return !found.empty();
  }
};

// 6b. A linear program: maximise cost*y subject to (columns)*y <= rhs, y >= 0, rhs >= 0.
// Revised simplex method; columns can be added at any time.
struct Simplex {
  int m = 0; vector<vector<double>> col, inv; vector<double> cost, x, dual; vector<int> basis;
  void start(const vector<double>& rhs) {
    m = (int)rhs.size(); col.clear(); cost.clear(); basis.resize(m); x = rhs; inv.assign(m, vector<double>(m, 0));
    for (int i = 0; i < m; i++) { basis[i] = -1 - i; inv[i][i] = 1; x[i] += 1e-9 * (i + 1); }   // -1-i: slack of row i
  }
  void addColumn(const vector<double>& a, double c) { col.push_back(a); cost.push_back(c); }
  double basisCost(int i) const { return basis[i] >= 0 ? cost[basis[i]] : 0; }
  void optimise(int limit) {
    while (limit--) {
      dual.assign(m, 0);
      for (int i = 0; i < m; i++) { double c = basisCost(i); if (c != 0) for (int j = 0; j < m; j++) dual[j] += c * inv[i][j]; }
      const int nothing = -1000000; int e = nothing; double best = 1e-9;
      for (size_t q = 0; q < col.size(); q++) { double r = cost[q]; for (int j = 0; j < m; j++) r -= dual[j] * col[q][j]; if (r > best) { best = r; e = (int)q; } }
      for (int j = 0; j < m; j++) if (-dual[j] > best) { best = -dual[j]; e = -1 - j; }
      if (e == nothing) return;
      vector<double> d(m, 0);
      for (int i = 0; i < m; i++) if (e >= 0) for (int j = 0; j < m; j++) d[i] += inv[i][j] * col[e][j]; else d[i] = inv[i][-1 - e];
      int r = -1; double t = 1e300;
      for (int i = 0; i < m; i++) if (d[i] > 1e-9 && x[i] / d[i] < t) { t = x[i] / d[i]; r = i; }
      if (r < 0) return;
      double pivot = d[r]; for (double& z : inv[r]) z /= pivot; x[r] /= pivot;
      for (int i = 0; i < m; i++) if (i != r && d[i] != 0) { for (int j = 0; j < m; j++) inv[i][j] -= d[i] * inv[r][j]; x[i] -= d[i] * x[r]; }
      basis[r] = e;
    }
  }
  double value() const { double v = 0; for (int i = 0; i < m; i++) v += basisCost(i) * x[i]; return v; }
  vector<double> solution() const { vector<double> y(col.size(), 0); for (int i = 0; i < m; i++) if (basis[i] >= 0) y[basis[i]] = x[i]; return y; }
};

static std::map<std::string, vector<Deal>> pool;   // rearrangements that were useful before, by shape
static I countAccepted = 0;

// 6c. Tries to show that no columns of the types cs exist together with P. It returns true only
// if accept() has accepted.
static bool certificate(Iv p, const Columns& cs) {
  static Box g; if (!build(g, p, cs)) return false;
  const int n = g.n, nf = (int)g.fact.size(), M = g.machines + PADS;
  vector<Lin> gain; vector<Deal> used; vector<I> l, m(nf, 0);
  auto done = [&]() { if (!accept(g, gain, l, m)) return false; countAccepted++; return true; };

  // one fact alone
  for (int j = 0; j < nf; j++) { I mn, mx; range(g, g.fact[j], mn, mx); if (mx < 0) { m[j] = 1; if (done()) return true; m[j] = 0; } }
  // one remembered rearrangement alone
  std::string shape = std::to_string(mids.size()); for (auto* c : cs) { shape += char('0' + c->job.size()); shape += char('a' + c->kind); }
  vector<Deal>& old = pool[shape];
  static vector<Lin> oldGain; oldGain.clear(); vector<std::pair<I, int>> rank;
  for (size_t i = 0; i < old.size(); i++) {
    oldGain.push_back(gainBound(g, old[i])); I mn, mx; range(g, oldGain[i], mn, mx);
    if (mn > 0) { gain.assign(1, oldGain[i]); l.assign(1, 1); if (done()) return true; gain.clear(); }
    rank.push_back({-mn, (int)i});
  }
  std::sort(rank.begin(), rank.end());

  // Several rearrangements and facts: the best multipliers are a linear program. Its variables are
  // t_i >= |coefficient i| * (half the length of interval i), then the multipliers of the facts,
  // then those of the rearrangements (sum <= 1). New rearrangements are added where needed.
  const double U = BIN, SCALE = 50, SHIFT = 5;
  vector<double> mid(n), half(n);
  for (int i = 0; i < n; i++) { mid[i] = (g.lo[i] + g.hi[i]) / 2.0 / U; half[i] = (g.hi[i] - g.lo[i]) / 2.0 / U; }
  Simplex lp; { vector<double> rhs(2 * n + 2, 0.0); rhs[2 * n] = 1; rhs[2 * n + 1] = 500; lp.start(rhs); }
  for (int i = 0; i < n; i++) { vector<double> a(2 * n + 2, 0.0); a[i] = a[n + i] = -1; lp.addColumn(a, -1); }
  auto put = [&](const Lin& f, double factor, int row, double shift) {
    vector<double> a(2 * n + 2, 0.0); double v = (double)f.c;
    for (int i = 0; i < n; i++) { v += f.v[i] * mid[i] * U; a[i] = factor * f.v[i] * half[i] * U; a[n + i] = -a[i]; }
    a[row] = 1; lp.addColumn(a, factor * v + shift);
  };
  for (const Lin& f : g.fact) put(f, -1 / U, 2 * n + 1, 0);
  auto use = [&](const Deal& t) { used.push_back(t); gain.push_back(gainBound(g, t)); put(gain.back(), SCALE / U / U, 2 * n, SHIFT); };
  auto isUsed = [&](const Deal& t) { return std::find(used.begin(), used.end(), t) != used.end(); };
  for (size_t i = 0; i < rank.size() && i < 6; i++) use(old[rank[i].second]);

  static DealSearch ds; static unsigned random = 12345;
  for (int round = 0; round < 40; round++) {
    lp.optimise(600);
    if (lp.value() > SHIFT + 5e-5) {                                         // round the multipliers and test exactly
      vector<double> y = lp.solution(); const double Z = 1 << 22;
      l.assign(gain.size(), 0);
      for (int j = 0; j < nf; j++) m[j] = (I)std::floor(std::max(0.0, y[n + j]) * Z * U / SCALE + .5);
      for (size_t k = 0; k < gain.size(); k++) l[k] = (I)std::floor(std::max(0.0, y[n + nf + k]) * Z + .5);
      if (done()) return true;
    }
    // the point of the box where the present rearrangements are worst
    vector<double> x(n); for (int i = 0; i < n; i++) x[i] = mid[i] + half[i] * std::max(-1.0, std::min(1.0, lp.dual[n + i] - lp.dual[i]));
    auto at = [&](const Lin& a) { double v = (double)a.c; for (int i = 0; i < n; i++) v += a.v[i] * x[i] * U; return v / U / U; };
    const double now = (lp.value() - SHIFT) / SCALE; double need = std::max(0.0, now);
    { double best = need + 1e-6; int bi = -1;                                // a remembered one that helps there?
      for (size_t i = 0; i < old.size(); i++) { double v = at(oldGain[i]); if (v > best && !isUsed(old[i])) { best = v; bi = (int)i; } }
      if (bi >= 0) { Deal t = old[bi]; use(t); continue; } }
    // otherwise search for a new one
    ds.n = g.items(); ds.real = g.machines; ds.M = M;
    ds.size[0] = ds.low[0] = ds.high[0] = TOP / U;
    for (int i = 0; i < n; i++) { ds.size[i + 1] = x[i]; ds.low[i + 1] = g.lo[i] / U; ds.high[i + 1] = g.hi[i] / U; }
    for (int i = 0; i < g.peak; i++) { ds.size[0] -= x[i]; ds.low[0] -= g.hi[i] / U; ds.high[0] -= g.lo[i] / U; }
    double oldSquares = 0, oldPaid = 0;
    for (int k = 0; k < g.machines; k++) {
      double z = -1, lo = -1, hi = -1; unsigned long long set = 0;
      for (int j = 0; j < ds.n; j++) if (g.home[j] == k) { z += ds.size[j]; lo += ds.low[j]; hi += ds.high[j]; set |= 1ull << j; }
      double c = (lo + hi) / 2; ds.oldSet[k] = set; ds.paid[k] = z * z - (z - c) * (z - c); oldSquares += z * z; oldPaid += ds.paid[k];
    }
    bool fresh = false;
    auto take = [&](const Deal& t) {
      // give the machines names such that as much as possible stays where it is
      vector<int> name(M, -1); vector<char> taken(g.machines, 0);
      for (int rep = 0; rep < g.machines; rep++) {
        double best = -1; int bw = -1, bo = -1;
        for (int w = 0; w < g.machines; w++) if (name[w] < 0) for (int o = 0; o < g.machines; o++) if (!taken[o]) {
          double same = 0; for (int j = 0; j < ds.n; j++) if (t[j] == w && g.home[j] == o) same += ds.size[j];
          if (same > best) { best = same; bw = w; bo = o; }
        }
        name[bw] = bo; taken[bo] = 1;
      }
      for (int k = g.machines; k < M; k++) name[k] = k;
      Deal q = t; for (int& k : q) k = name[k];
      if (isUsed(q)) return;
      Lin b = gainBound(g, q); if (at(b) <= need + 1e-6) return;
      if (std::find(old.begin(), old.end(), q) == old.end() && old.size() < 400) { old.push_back(q); oldGain.push_back(b); }
      use(q); fresh = true;
    };
    auto climbFrom = [&](vector<Deal> starts) { for (Deal& t : starts) { if (ds.climb(t) < oldPaid - need - 2e-6) take(t); if (fresh) break; } };
    { vector<std::pair<double, int>> o; for (size_t i = 0; i < old.size(); i++) o.push_back({-at(oldGain[i]), (int)i});
      std::sort(o.begin(), o.end()); vector<Deal> starts;
      for (size_t i = 0; i < o.size() && i < 5; i++) starts.push_back(old[o[i].second]);
      for (int i = 0; i < 3; i++) {
        Deal t(ds.n); for (int j = 0; j < ds.n; j++) { random = random * 1103515245u + 12345u; t[j] = (random >> 16 & 7) < 3 ? (int)((random >> 19) % M) : g.home[j]; }
        starts.push_back(t);
      }
      climbFrom(starts); }
    if (fresh) continue;
    if (!ds.depthFirst(oldSquares) && ds.nodes > 0) return false;            // no rearrangement helps at this point
    { vector<Deal> f = ds.found; climbFrom(f); for (const Deal& t : f) take(t); }
    if (fresh) continue;
    if (now < -2e-6) {                                                       // accept a smaller step forward
      need = now; for (const Deal& t : vector<Deal>(ds.found)) take(t);
      int bi = -1; double best = need + 1e-6;
      for (size_t i = 0; i < old.size(); i++) { double v = at(oldGain[i]); if (v > best && !isUsed(old[i])) { best = v; bi = (int)i; } }
      if (bi >= 0) { Deal t = old[bi]; use(t); fresh = true; }
    }
    if (!fresh) return false;
  }
  return false;
}

// The same with a memory, for questions that come back often. The key contains all numbers.
static std::unordered_map<std::string, char> memory;
static bool certificateAgain(Iv p, const Columns& cs) {
  std::string key; auto put = [&](int v) { key += (char)(v & 255); key += (char)(v >> 8 & 255); };
  auto putIv = [&](Iv v) { put(v.a); put(v.b); };
  putIv(p); for (const Iv& v : mids) putIv(v);
  for (auto* c : cs) { put((int)c->job.size()); put(c->kind); put(c->theta); for (const Iv& v : c->job) putIv(v); for (const Iv& v : c->rest) putIv(v); }
  auto it = memory.find(key); if (it != memory.end()) return it->second;
  if (memory.size() > 1500000) memory.clear();
  bool r = certificate(p, cs); memory[key] = r; return r;
}

// ---------------------------------------------------------------------------------------------
// 7. Checking one statement
// ---------------------------------------------------------------------------------------------
// Every function here returns true only if the types in question are excluded. Where an interval
// is cut, both halves must be excluded.

static Columns pointers(const vector<Type>& v) { Columns q; for (const Type& t : v) q.push_back(&t); return q; }

// Excludes P together with columns of the types L: by an earlier statement, by a certificate,
// or by cutting the longest interval (or the interval of p) in half.
static bool excludeList(size_t now, Iv p, const vector<Type>& L, int depth) {
  Columns q = pointers(L);
  if (excludedEarlier(now, p, q) || certificate(p, q)) return true;
  if (depth == 0) return false;
  int longest = (p.b - p.a) * 5 / 4, wi = -1, wj = 0;
  for (size_t i = 0; i < L.size(); i++) for (int j = 0; j < L[i].parts(); j++) {
    Iv v = L[i].part(j); if (v.b - v.a > longest) { longest = v.b - v.a; wi = (int)i; wj = j; }
  }
  if (longest < 4) return false;
  if (wi < 0) { int m = (p.a + p.b) / 2; return excludeList(now, {p.a, m}, L, depth - 1) && excludeList(now, {m, p.b}, L, depth - 1); }
  vector<Type> A = L, B = L; Iv v = A[wi].part(wj); int m = (v.a + v.b) / 2;
  A[wi].part(wj).b = m; B[wi].part(wj).a = m; if (B[wi].kind == MAYBE && wj == (int)B[wi].job.size()) B[wi].kind = SOME;
  return excludeList(now, p, A, depth - 1) && excludeList(now, p, B, depth - 1);
}

static int weight(const Statement& s, int size) { return s.w[std::min(size / CELL, CELLS - 1)]; }

static int roundCut(Iv v) {           // a number inside v that is a multiple of a large 5 * 2^i, near the middle
  int st = 5; while ((v.a / (2 * st) + 1) * 2 * st < v.b) st *= 2;
  int best = (v.a / st + 1) * st, middle = (v.a + v.b) / 2;
  for (int m = best; m < v.b; m += st) if (std::abs(m - middle) < std::abs(best - middle)) best = m;
  return best < v.b ? best : middle;
}

static size_t shown = 0;

// Let c be a type for a column of weight less than B, different from P and the columns of s.T.
// Returns true if no such column exists together with P and columns of the types s.T.
static bool excludeLight(size_t now, const Statement& s, const Type& c, int theta, int depth) {
  if (impossible(s.p.b, c)) return true;
  I w = 0; for (const Iv& v : c.job) w += weight(s, v.a);
  if (w >= s.B) return true;                                                 // not a light column
  const int k = (int)c.job.size(), r = (int)s.T.size();
  int wide = 0; for (const Iv& v : c.job) wide = std::max(wide, v.b - v.a);
  if (wide <= (r ? 80 : 160)) {                                              // small enough to try
    Columns q = pointers(s.T); q.push_back(&c);
    if (r == 0 && excludedEarlier(now, s.p, q)) return true;
    if (certificateAgain(s.p, {&c})) return true;
    if (r > 1) for (const Type& t : s.T) if (certificateAgain(s.p, {&t, &c})) return true;
    if (r > 0 && (r == 1 ? certificateAgain(s.p, q) : certificate(s.p, q))) return true;
    if (r > 0 && excludedEarlier(now, s.p, q)) return true;
  }
  if (depth > 90) return false;
  auto both = [&](const Type& a, const Type& b) { return excludeLight(now, s, a, theta, depth + 1) && excludeLight(now, s, b, theta, depth + 1); };
  auto cut = [&](int i, int m) {
    Type a = c, b = c; a.part(i).b = m; b.part(i).a = m;
    if (b.kind == MAYBE && i == k) b.kind = SOME;                            // total >= m > 0
    return both(a, b);
  };
  auto emptyOrNot = [&]() { Type a = c, b = c; a.kind = NONE; a.rest.clear(); b.kind = SOME; return both(a, b); };

  // first cut long intervals, and decide whether the rest is empty
  int bi = -1; double longest = 0;
  for (int i = 0; i < c.parts(); i++) {
    Iv v = c.part(i); double q = (v.b - v.a) * (i < k ? 1.0 : 0.4);
    if ((v.b - v.a > (i < k ? 20 : 40) || (i == k && c.kind == MAYBE)) && q > longest) { longest = q; bi = i; }
  }
  if (bi == k && c.kind == MAYBE) return emptyOrNot();
  if (bi >= 0) return cut(bi, roundCut(c.part(bi)));
  // then cut the intervals of the known columns too
  if (r > 0) { vector<Type> L = s.T; L.push_back(c); if (excludeList(now, s.p, L, effort > 400 ? 13 : 9)) return true; }
  if (c.kind == MAYBE) return emptyOrNot();
  // a rest of total R >= theta consists of two bundles, each < theta (Lemma V6)
  if (c.kind == SOME && c.rest[0].b > theta) {
    Iv v = c.rest[0]; if (v.a < theta) return cut(k, theta);
    Type b = c; b.kind = TWO; b.theta = theta;
    b.rest = {Iv{v.a / 2, theta}, Iv{v.a - theta, std::min(theta, (v.b + 1) / 2)}};
    return b.rest[0].a >= b.rest[0].b || b.rest[1].a >= b.rest[1].b || excludeLight(now, s, b, theta, depth + 1);
  }
  // at last cut short intervals
  int limit = c.kind == TWO || effort > 400 ? 10 : MAXEND; bi = -1;
  for (int i = k; i < c.parts(); i++) if (c.part(i).b - c.part(i).a >= limit) { limit = c.part(i).b - c.part(i).a + 1; bi = i; }
  if (bi < 0) { limit = 6; for (int i = 0; i < k; i++) if (c.part(i).b - c.part(i).a >= limit) { limit = c.part(i).b - c.part(i).a + 1; bi = i; } }
  if (bi >= 0) return cut(bi, roundCut(c.part(bi)));
  if (shown++ < 3) { printf("  statement %zu, not excluded:", now); for (int i = 0; i < c.parts(); i++) printf(" %s%d-%d", i == k ? "| " : "", c.part(i).a, c.part(i).b); printf("\n"); }
  return false;
}

// The largest weight of a bin: of a list of cells whose numbers total at most CELLS-1.
static I largestBin(const vector<int>& w) {
  vector<I> f(CELLS, 0);
  for (int L = 1; L < CELLS; L++) { f[L] = f[L - 1]; for (int i = 1; i <= L; i++) f[L] = std::max(f[L], w[i] + f[L - i]); }
  return f[CELLS - 1];
}

static bool checkStatement(size_t now) {
  const Statement& s = S[now]; mids = s.mid;
  if (s.p.a < D) return false;
  if (s.split) {                                                             // line J: Rule J
    if (s.si >= (int)s.T.size()) return false;
    vector<Type> A = s.T, B = s.T; Type &a = A[s.si], &b = B[s.si];
    if (s.sj == -1) { if (a.kind != MAYBE) return false; a.kind = NONE; a.rest.clear(); b.kind = SOME; }
    else {
      if (s.sj >= a.parts() || s.sm <= a.part(s.sj).a || s.sm >= a.part(s.sj).b) return false;
      a.part(s.sj).b = s.sm; b.part(s.sj).a = s.sm; if (b.kind == MAYBE && s.sj == (int)b.job.size()) b.kind = SOME;
    }
    return (impossible(s.p.b, a) || excludeList(now, s.p, A, 9)) && (impossible(s.p.b, b) || excludeList(now, s.p, B, 9));
  }
  // line W: Rule W. First (W1): weights nondecreasing, 0 in the first cell, and no bin above B.
  if (s.w[0] != 0) return false;
  for (int i = 1; i < CELLS; i++) if (s.w[i] < s.w[i - 1]) return false;
  if (largestBin(s.w) > s.B) return false;
  // (W2) P and the known columns weigh more than (r+1) B
  I sum = weight(s, s.p.a); int largest = TOP - s.p.b;
  for (const Iv& v : s.mid) { sum += weight(s, v.a); largest -= v.b; }
  if (!s.mid.empty()) largest = std::max(largest, s.mid.back().a);
  if (largest < 0) return false;
  sum += weight(s, largest);
  for (const Type& t : s.T) for (const Iv& v : t.job) sum += weight(s, v.a);
  if (sum <= (I)(s.T.size() + 1) * s.B) return false;
  // (W3) theta: at most the first size of positive weight, at most D, more than lambda
  int first = 0; while (first < CELLS && s.w[first] == 0) first++;
  int theta = std::min(first * CELL, D / CELL * CELL);
  if (theta <= s.p.b - D) return false;
  // jobs of weight >= B do not occur in a light column
  int full = CELLS; while (full > 0 && s.w[full - 1] >= s.B) full--;
  if (full * CELL <= theta) return true;
  // every light column has 1 to 5 jobs >= theta, and a rest of total < max(theta, 2 lambda)
  for (int k = 1; k <= 5; k++) {
    Type c; c.kind = MAYBE; c.job.assign(k, Iv{theta, full * CELL}); c.rest.assign(1, Iv{0, std::max(theta, 2 * (s.p.b - D))});
    if (!excludeLight(now, s, c, theta, 0)) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------------------------
// 8. Coverage: every possible P lies in the box of a statement without columns
// ---------------------------------------------------------------------------------------------

typedef vector<Iv> Shape;             // closed intervals for p and the middle jobs

// Is every P with k jobs p = x_1 <= ... <= x_k, x_1 > D, x_1 + ... + x_k = TOP with (x_1, ..., x_{k-1})
// strictly inside b covered by the boxes F? If a box of F meets the inside of b but does not
// contain b, then b is cut at an end of it. So the recursion ends.
static bool covered(const vector<Shape>& F, Shape b) {
  int low = 0, sum = 0;               // the smallest possible choice: x_i slightly above `low`
  for (const Iv& v : b) { low = std::max(low, v.a); if (low >= v.b) return true; sum += low; }
  if (TOP - sum <= low) return true;  // no such P inside b
  for (const Shape& f : F) {
    bool meets = true; for (size_t i = 0; i < b.size(); i++) meets = meets && f[i].a < b[i].b && b[i].a < f[i].b;
    if (!meets) continue;
    for (size_t i = 0; i < b.size(); i++) for (int end : {f[i].a, f[i].b}) if (b[i].a < end && end < b[i].b) {
      Shape c = b; c[i].b = end; if (!covered(F, c)) return false;
      c = b; c[i].a = end; return covered(F, c);
    }
    return true;                      // f contains b
  }
  printf("  not covered:"); for (const Iv& v : b) printf(" %d-%d", v.a, v.b); printf("\n");
  return false;
}

// ---------------------------------------------------------------------------------------------

int main(int argc, char** argv) {
  size_t part = 0, parts = 1;
  if (argc == 3) { part = (size_t)atoi(argv[1]); parts = (size_t)atoi(argv[2]); }
  if ((argc != 1 && argc != 3) || parts < 1 || part >= parts) { printf("usage: check_below [i n] with 0 <= i < n\n"); return 1; }
  auto start = std::chrono::steady_clock::now();
  auto seconds = [&]() { return std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count(); };
  vector<Shape> finals[6]; size_t total = 0, checked = 0, bad = 0;
  std::string line;
  try {
    while (std::getline(std::cin, line)) {
      Reader head(line); if (head.end()) continue;
      if (head.letter() != 'P') throw BadInput{"P expected"};                // first line of a file: P k n
      int k = head.number(2, 5), n = head.number(1, 10000000);
      if (!head.end()) throw BadInput{"first line too long"};
      S.clear(); pool.clear(); memory.clear();
      for (int i = 0; i < n; i++) { if (!std::getline(std::cin, line)) throw BadInput{"file too short"}; S.push_back(readStatement(line, k)); }
      makeBuckets();
      size_t rejected = 0, c0 = checked; int a = MAXEND, b = 0;
      for (const Statement& s : S) { a = std::min(a, s.p.a); b = std::max(b, s.p.b); if (s.T.empty()) { Shape f = {s.p}; f.insert(f.end(), s.mid.begin(), s.mid.end()); finals[k].push_back(f); } }
      for (size_t i = 0; i < S.size(); i++) if ((total + i) % parts == part) {
        effort = 400; checked++; bool ok = checkStatement(i);
        if (!ok) { effort = 20000; memory.clear(); ok = checkStatement(i); memory.clear(); }     // once more, with more effort
        if (!ok) { rejected++; if (rejected <= 20) printf("  statement %zu REJECTED\n", i); }
      }
      total += S.size(); bad += rejected;
      printf("%d jobs on P, p from %d to %d: %zu statements, %zu checked, %zu rejected (%.0f s)\n", k, a, b, S.size(), checked - c0, rejected, seconds()); fflush(stdout);
    }
  } catch (const BadInput& e) { printf("BAD INPUT: %s\nline: %.200s\nREJECTED\n", e.what.c_str(), line.c_str()); return 1; }
  bool all = true;
  for (int k = 2; k <= 5; k++) {
    Shape b(k - 1, Iv{D, TOP / 2 + 1}); if (k == 2) b[0].b = BIN / 3;        // two jobs: p <= 800
    bool ok = covered(finals[k], b); all = all && ok;
    printf("%d jobs on P: %zu boxes, %s\n", k, finals[k].size(), ok ? "every case covered" : "NOT EVERY CASE COVERED");
  }
  printf("%zu statements, %zu checked, %zu rejected, %lld exact tests passed, %.0f s\n", total, checked, bad, countAccepted, seconds());
  if (bad || !all) { printf("REJECTED\n"); return 1; }
  if (parts == 1) printf("PROVED: X <= 2899/2400 C if P has three or more jobs, or two jobs and the smaller one is at most C/3.\n");
  else printf("PART %zu OF %zu ACCEPTED\n", part, parts);
  return 0;
}
