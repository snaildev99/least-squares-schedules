// Exact checker for the certificates of Theorems T4, T5 and T6 in THREE_JOBS.md.
// The format and the reason why these checks suffice are in sections 6 to 8 of THREE_JOBS.md.
//
//   g++ -O2 -std=c++17 -ffp-contract=off -o check_triangles check_triangles.cpp && gzip -dc triangles.txt.gz | ./check_triangles
//
// Without -ffp-contract=off the search can take another path on some processors and reject a correct triangle.
//
// Options: ./check_triangles i n     checks only every n-th triangle, starting with number i (0 <= i < n).
//          ./check_triangles i n v   does the same and prints every triangle.
//
// What is trusted: every case is closed by a sum of inequalities with positive integer multipliers that is
// contradictory, and this is tested with 128-bit integers in System::contradiction. A floating-point linear
// program (struct FloatLP) only proposes these multipliers and the order of the case distinctions.
//
// Certificate (whitespace separated), one block per triangle:
//   TRI n i j u mode t   followed by t trees
// A tree is a node, written before its children:
//   E                                 an empty node
//   letter r {kind q}*r  h {form}*h   then, depending on the letter:
//     I                               nothing
//     S 2 node node
//     C L {form}*L {value}*L Q  s {index}*s
//     R L {form}*L {value}*L Q  c {node}*c
// A form is  e {index coefficient}*e  with index 0 = a, 1 = b, 2, 3, ... = jobs of the known machines, and
// index 10 = constant. Constants are in units of k/40320.
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>

typedef long long Int;
typedef __int128 Big;
const Int U = 40320;                       // the unit k: bins are below 6U, the busiest machine P has load 7U
const int PARAMETERS = 10;                 // a, b and at most 8 jobs of known machines

// A linear form: the coefficients of the n variables, then the constant.
typedef std::vector<Int> Form;
Form constant(int n, Int c) { Form f(n + 1, 0); f[n] = c; return f; }
Form variable(int n, int i) { Form f(n + 1, 0); f[i] = 1; return f; }
Form operator+(Form f, const Form& g) { for (size_t i = 0; i < f.size(); i++) f[i] += g[i]; return f; }
Form operator-(Form f, const Form& g) { for (size_t i = 0; i < f.size(); i++) f[i] -= g[i]; return f; }
Form operator*(Int c, Form f) { for (Int& x : f) x *= c; return f; }

struct Inequality { Form f; bool strict; };                     // f >= 0, or f > 0 if strict
typedef std::vector<std::pair<int, Int>> Multipliers;           // (number of an inequality, multiplier)

// ------------------------------------------------------------------------------------ not trusted: FloatLP
// Looks for a point that satisfies all inequalities with the largest margin (dual simplex method), and turns
// the final basis into proposals of integer multipliers.
struct FloatLP {
  static const int MAXVAR = 20;
  struct Line { double a[MAXVAR], b, length, w, fullw; Int ia[MAXVAR]; bool strict; };
  struct Basis {
    int m, id[MAXVAR + 2];
    double inverse[(MAXVAR + 1) * (MAXVAR + 1)], lambda[MAXVAR + 2], z[MAXVAR + 1];
    bool ray = false;                                           // the lines contradict each other without a margin
  };
  int n = 0;
  bool strictOnly = false;                                      // only strict inequalities get a margin
  std::vector<Line> line;

  // Repeatable random factors between 1 and 1 + noise. They lead the search along other paths.
  double noise = 0;
  unsigned long long random = 1;
  double randomFactor() {
    if (noise == 0) return 1;
    random = (random * 1103515245 + 12345) % 2147483648ULL;
    return 1 + noise * (double)(random >> 8) / 8388608.0;
  }
  void setNoise(double level) {                                 // new weights for all lines
    noise = level;
    for (Line& r : line) r.w = r.fullw = r.length * randomFactor();
  }

  void start(int variables) {
    n = variables; line.clear(); strictOnly = false;
    if (n > MAXVAR) { std::puts("REJECTED: too many variables"); std::exit(1); }
  }
  void push(const Form& f, bool strict) {
    Line r;
    r.strict = strict;
    double w = 0;
    for (int i = 0; i < n; i++) { r.a[i] = -(double)f[i]; r.ia[i] = f[i]; w += r.a[i] * r.a[i]; }
    r.b = (double)f[n] / (double)U;
    r.length = w > 0 ? std::sqrt(w) : 1;
    r.w = r.fullw = r.length * randomFactor();
    if (strictOnly && !strict && (int)line.size() > n) r.w = 0;
    line.push_back(r);
  }
  void pop() { line.pop_back(); }
  void setStrictOnly(bool on) {
    strictOnly = on;
    for (size_t i = 0; i < line.size(); i++) line[i].w = on && (int)i > n && !line[i].strict ? 0 : line[i].fullw;
  }
  double entry(const Line& r, int j) const { return j < n ? r.a[j] : r.w; }
  void init(Basis& B) const { B.m = n + 1; for (int i = 0; i <= n; i++) B.id[i] = i; refactor(B); }

  void refactor(Basis& B) const {
    const int m = B.m, W = 2 * m;
    static double A[(MAXVAR + 1) * 2 * (MAXVAR + 1)];
    for (int i = 0; i < m; i++)
      for (int j = 0; j < m; j++) { A[i * W + j] = entry(line[B.id[j]], i); A[i * W + m + j] = i == j; }
    for (int k = 0; k < m; k++) {
      int p = k;
      for (int i = k; i < m; i++) if (std::fabs(A[i * W + k]) > std::fabs(A[p * W + k])) p = i;
      if (p != k) for (int j = 0; j < W; j++) std::swap(A[p * W + j], A[k * W + j]);
      const double q = 1 / A[k * W + k];
      for (int j = k; j < W; j++) A[k * W + j] *= q;
      for (int i = 0; i < m; i++) {
        const double f = A[i * W + k];
        if (i == k || f == 0) continue;
        for (int j = k; j < W; j++) A[i * W + j] -= f * A[k * W + j];
      }
    }
    for (int i = 0; i < m; i++) for (int j = 0; j < m; j++) B.inverse[i * m + j] = A[i * W + m + j];
    for (int i = 0; i < m; i++) B.lambda[i] = std::max(0., B.inverse[i * m + m - 1]);
    point(B);
  }
  void point(Basis& B) const {
    for (int j = 0; j < B.m; j++) {
      double s = 0;
      for (int i = 0; i < B.m; i++) s += line[B.id[i]].b * B.inverse[i * B.m + j];
      B.z[j] = s;
    }
  }

  // Returns the largest margin; negative means: no solution.
  double solve(Basis& B) const {
    const int m = B.m;
    int iterations = 0, stall = 0;
    double alpha[MAXVAR + 1], last = 1e9;
    B.ray = false;
    while (true) {
      if (B.z[n] < -1e-8) return B.z[n];
      if (++iterations % 40 == 0) refactor(B);
      const bool careful = stall > 30;
      int enter = -1;
      double best = -1e-10;
      for (size_t i = 0; i < line.size(); i++) {
        const Line& r = line[i];
        double v = r.b - r.w * B.z[n];
        for (int j = 0; j < n; j++) v -= r.a[j] * B.z[j];
        if (careful) { if (v < -1e-9) { enter = (int)i; break; } }
        else if (v < best) { best = v; enter = (int)i; }
      }
      if (enter < 0 || iterations > 800) return B.z[n];
      for (int i = 0; i < m; i++) {
        double s = 0;
        for (int j = 0; j < m; j++) s += B.inverse[i * m + j] * entry(line[enter], j);
        alpha[i] = s;
      }
      int leave = -1;
      double theta = 1e300;
      for (int i = 0; i < m; i++) {
        if (alpha[i] <= 1e-7) continue;
        const double q = B.lambda[i] / alpha[i];
        if (q < theta - 1e-13 || (q < theta + 1e-13 && (careful ? B.id[i] < B.id[leave] : alpha[i] > alpha[leave]))) {
          theta = std::min(theta, q);
          leave = i;
        }
      }
      if (leave < 0) {
        if (!strictOnly) return B.z[n];
        for (int i = 0; i < m; i++) B.lambda[i] = std::max(0., -alpha[i]);
        B.lambda[m] = 1; B.id[m] = enter; B.ray = true;
        return -1;
      }
      const double ip = 1 / alpha[leave];
      for (int j = 0; j < m; j++) B.inverse[leave * m + j] *= ip;
      for (int i = 0; i < m; i++) {
        if (i == leave || alpha[i] == 0) continue;
        for (int j = 0; j < m; j++) B.inverse[i * m + j] -= alpha[i] * B.inverse[leave * m + j];
        B.lambda[i] = std::max(0., B.lambda[i] - theta * alpha[i]);
      }
      B.lambda[leave] = theta; B.id[leave] = enter;
      point(B);
      if (B.z[n] > last - 1e-11) stall++; else stall = 0;
      last = B.z[n];
    }
  }

  // Proposal number 0 solves for the multipliers exactly, the others are rounded.
  bool propose(const Basis& B, int number, Multipliers& out) const {
    out.clear();
    const int m = B.m + (B.ray ? 1 : 0);
    double largest = 0;
    for (int i = 0; i < m; i++) largest = std::max(largest, B.lambda[i]);
    if (largest <= 0 || number > 24) return false;
    if (number == 0) { if (!exactMultipliers(B, m, largest, out)) out.clear(); return true; }
    const double scale = std::ldexp(1.0, number + (number > 12 ? number - 12 : 0));
    for (int i = 0; i < m; i++) {
      const Int q = std::llround(B.lambda[i] / largest * scale);
      if (q > 0) out.push_back({B.id[i], q});
    }
    return true;
  }
  static Big gcd(Big a, Big b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) { const Big t = a % b; a = b; b = t; }
    return a;
  }
  bool exactMultipliers(const Basis& B, int m, double largest, Multipliers& out) const {
    std::vector<int> support;
    for (int i = 0; i < m; i++) if (B.lambda[i] > 1e-8 * largest) support.push_back(B.id[i]);
    const int k = (int)support.size();
    if (!k) return false;
    std::vector<std::vector<Big>> M(n, std::vector<Big>(k));
    for (int j = 0; j < n; j++) for (int i = 0; i < k; i++) M[j][i] = line[support[i]].ia[j];
    std::vector<int> pivot;
    int r = 0;
    for (int c = 0; c < k && r < n; c++) {
      int p = -1;
      for (int i = r; i < n; i++) if (M[i][c] != 0) { p = i; break; }
      if (p < 0) continue;
      std::swap(M[p], M[r]);
      for (int i = 0; i < n; i++) {
        if (i == r || M[i][c] == 0) continue;
        Big x = M[r][c], y = M[i][c];
        const Big d = gcd(x, y);
        x /= d; y /= d;
        Big q = 0;
        for (int j = 0; j < k; j++) {
          M[i][j] = M[i][j] * x - M[r][j] * y;
          q = gcd(q, M[i][j]);
          if (M[i][j] > (Big)1e17 || M[i][j] < -(Big)1e17) return false;
        }
        if (q > 1) for (int j = 0; j < k; j++) M[i][j] /= q;
      }
      pivot.push_back(c);
      r++;
    }
    if (k - r != 1) return false;
    int free = 0;
    while (free < r && pivot[free] == free) free++;
    Big L = 1;
    for (int i = 0; i < r; i++) {
      Big d = M[i][pivot[i]];
      if (d < 0) d = -d;
      L = L / gcd(L, d) * d;
      if (L > (Big)1e15) return false;
    }
    for (int i = 0; i < k; i++) {
      Big v = L;
      if (i != free) {
        int row = -1;
        for (int q = 0; q < r; q++) if (pivot[q] == i) row = q;
        v = -M[row][free] * (L / M[row][i]);
      }
      if (v < 0) return false;
      if (v > 0) out.push_back({support[i], (Int)v});
    }
    return true;
  }
};

// ------------------------------------------------------------------------------------------- the polygons
// Used in the cuts from the energy test for three machines. A vector (x, y, z) with sum 0 is measured against
// the normals below and all their images under permutations and the change of sign. Neighbouring images are
// neighbours in one of these lists, or mirror images of such neighbours. If every normal f satisfies
// f.v <= t |f| with t^2 < kappa * rho^2, then |v| < rho, provided the angle A between neighbours satisfies
// cos(A/2)^2 > kappa. As cos(A/2)^2 = (1 + cos A)/2, this follows from cos(A)^2 >= (2 kappa - 1)^2 (A acute).
struct Polygon { Int kappa; std::vector<std::array<Int, 3>> normal; };       // kappa in units of 1/1000
const Polygon POLYGON[3] = {
  {933, {{1, -1, 0}, {2, -1, -1}}},
  {980, {{1, -1, 0}, {15, -11, -4}, {2, -1, -1}}},
  {995, {{1, -1, 0}, {7, -6, -1}, {15, -11, -4}, {13, -8, -5}, {2, -1, -1}}}};
Int square(const std::array<Int, 3>& f) { return f[0] * f[0] + f[1] * f[1] + f[2] * f[2]; }
bool polygonsAreFine() {
  for (const Polygon& P : POLYGON)
    for (size_t i = 0; i + 1 < P.normal.size(); i++) {
      const auto &f = P.normal[i], &g = P.normal[i + 1];
      const Int dot = f[0] * g[0] + f[1] * g[1] + f[2] * g[2], c = 2 * P.kappa - 1000;
      if (dot <= 0 || dot * dot * 1000000 < c * c * square(f) * square(g)) return false;
    }
  return true;
}

// -------------------------------------------------------------------------------------------- the systems
// A machine of the system. lo and hi are proved bounds for its core load.
struct Machine {
  enum Kind { PEAK = 0, LIGHT = 1, OTHER = 2 } kind;
  std::vector<int> jobs;                                        // the variables of its core jobs
  Form load;
  Int lo, hi;
};

// The system: linear inequalities for the variables, and different machines to which the gap law, the cross law
// and the energy test are applied.
struct System {
  int n;
  std::vector<Inequality> facts;
  std::vector<Machine> machines;                                // machines[0] is P
  Form peak[3];                                                 // a, b, c
  Int amax;                                                     // proved: a <= amax
  FloatLP lp;

  // settings of the search, without influence on correctness
  double goodCut, splitScore, fineLoad;
  bool sharpGoal;
  int enumerationSteps, lawsPerMachine;
  Int nodes, nodeLimit;

  void add(const Form& f, bool strict) { facts.push_back({f, strict}); lp.push(f, strict); }
  void pop() { facts.pop_back(); lp.pop(); }

  // THE EXACT TEST. The sum of the inequalities with these multipliers is a form s >= 0. All variables are
  // between 0 and 7U. If the largest value of s on this box is negative, or 0 although a strict inequality was
  // used, then the inequalities contradict each other.
  bool contradiction(const Multipliers& m) const {
    std::vector<Big> s(n + 1, 0);
    bool strict = false;
    for (const auto& q : m) {
      if (q.second <= 0) return false;
      const Inequality& c = facts[q.first];
      for (int i = 0; i <= n; i++) s[i] += (Big)q.second * c.f[i];
      if (c.strict) strict = true;
    }
    Big largest = s[n];
    for (int i = 0; i < n; i++) if (s[i] > 0) largest += s[i] * 7 * U;
    return largest < 0 || (largest == 0 && strict);
  }

  enum Answer { MAYBE = 0, EMPTY = 1, UNDECIDED = 2, FLAT = 3 };  // only EMPTY is a proved statement
  bool proveEmpty(FloatLP::Basis& B) const {
    Multipliers m;
    for (int attempt = 0; attempt < 2; attempt++) {
      for (int number = 0; lp.propose(B, number, m); number++) if (contradiction(m)) return true;
      if (B.ray) return false;
      lp.refactor(B);
    }
    return false;
  }
  Answer empty(FloatLP::Basis& B, double& margin) {
    margin = lp.solve(B);
    if (margin != margin) {
      lp.init(B);
      margin = lp.solve(B);
      if (margin != margin) return UNDECIDED;
    }
    if (margin > 1e-9) return MAYBE;
    if (proveEmpty(B)) return EMPTY;
    if (B.ray) { lp.init(B); margin = lp.solve(B); return UNDECIDED; }
    if (lp.strictOnly || margin < -1e-7) return UNDECIDED;
    Answer answer = UNDECIDED;
    lp.setStrictOnly(true);
    FloatLP::Basis B2;
    lp.init(B2);
    const double margin2 = lp.solve(B2);
    if (margin2 == margin2) {
      if (margin2 <= 1e-9) { if (proveEmpty(B2)) answer = EMPTY; }
      else { answer = FLAT; B = B2; margin = margin2; }
    }
    lp.setStrictOnly(false);
    return answer;
  }
  bool isEmpty() { FloatLP::Basis B; lp.init(B); double t; return empty(B, t) == EMPTY; }
  bool isEmptyWith(const Form& f, bool strict) { add(f, strict); const bool e = isEmpty(); pop(); return e; }
  bool provesAtMost(const Form& f, Int v) { return isEmptyWith(f - constant(n, v), true); }

  // Proves a <= bound and bounds for the core loads.
  bool findRanges(Int bound) {
    amax = bound;
    if (amax > 2 * U || !provesAtMost(peak[0], amax)) return false;
    const Int step = U / 40;
    for (size_t r = 1; r < machines.size(); r++) {
      Machine& T = machines[r];
      T.lo = std::max(T.lo, 7 * U - amax);                      // the core load is at least 7k - a
      while (T.hi - step > T.lo && provesAtMost(T.load, T.hi - step)) T.hi -= step;
      const Form minus = -1 * T.load;
      while (T.lo + step < T.hi && provesAtMost(minus, -(T.lo + step))) T.lo += step;
    }
    return true;
  }

  // ---- case distinctions. In every configuration at least one of the cases holds.
  struct Cases {
    std::vector<Inequality> cases;
    double gain = 0;
    int splitLoad = -1;                                         // split the load of this machine at the value at
    bool splitA = false;                                        // split a at the value at
    Int at = 0;
  };
  double value(const Form& f, const double* z) const {
    double s = (double)f[n] / U;
    for (int i = 0; i < n; i++) if (f[i]) s += f[i] * z[i];
    return s;
  }
  Form sumOf(const std::vector<int>& jobs, int set) const {
    Form f = constant(n, 0);
    for (size_t i = 0; i < jobs.size(); i++) if (set >> i & 1) f = f + variable(n, jobs[i]);
    return f;
  }
  static double sumAt(const std::vector<int>& jobs, int set, const double* z) {
    double s = 0;
    for (size_t i = 0; i < jobs.size(); i++) if (set >> i & 1) s += z[jobs[i]];
    return s;
  }

  // Gap law (Lemma J1): |S| >= |V|  or  |S| + 7k - R <= |V|,  for S in the core of T and V in P.
  // For every machine T the laws that exclude the point z by the largest amount are taken.
  void gapLaws(const double* z, std::vector<Cases>& out) const {
    struct Law { double gain; int S, V; };
    for (size_t r = 1; r < machines.size(); r++) {
      const Machine& T = machines[r];
      const double R = value(T.load, z);
      std::vector<Law> laws;
      for (int S = 0; S < 1 << T.jobs.size(); S++) {
        const double x = sumAt(T.jobs, S, z);
        for (int V = 1; V < 7; V++) {
          double p = 0;
          for (int i = 0; i < 3; i++) if (V >> i & 1) p += value(peak[i], z);
          const double gain = std::min(p - x, x + 7 - R - p);
          if (gain > 1e-7) laws.push_back({gain, S, V});
        }
      }
      std::stable_sort(laws.begin(), laws.end(), [](const Law& a, const Law& b) { return a.gain > b.gain; });
      if ((int)laws.size() > lawsPerMachine) laws.resize(lawsPerMachine);
      for (const Law& law : laws) {
        const Form x = sumOf(T.jobs, law.S);
        Form p = constant(n, 0);
        for (int i = 0; i < 3; i++) if (law.V >> i & 1) p = p + peak[i];
        Cases c;
        c.gain = law.gain;
        c.cases = {{x - p, false}, {p - x - constant(n, 7 * U) + T.load, false}};
        out.push_back(c);
      }
    }
  }

  // Cross law (Lemma J4): R < 5k + a,  or  |S| >= |Z|,  or  R + |S| <= W + |Z|,
  // for S in the core of the light machine Y (core load W) and Z in the core of another machine (core load R).
  void crossLaws(const double* z, std::vector<Cases>& out) const {
    for (const Machine& T : machines)
      for (const Machine& Y : machines) {
        if (Y.kind != Machine::LIGHT || T.kind != Machine::OTHER) continue;
        const double R = value(T.load, z), W = value(Y.load, z), room = R - 5 - z[0];
        if (room < 1e-7) continue;
        double best = 1e-7;
        int bestZ = -1, bestS = 0;
        for (int Z = 0; Z < 1 << T.jobs.size(); Z++)
          for (int S = 0; S < 1 << Y.jobs.size(); S++) {
            const double x = sumAt(T.jobs, Z, z), w = sumAt(Y.jobs, S, z);
            const double gain = std::min(room, std::min(x - w, R + w - W - x));
            if (gain > best) { best = gain; bestZ = Z; bestS = S; }
          }
        if (bestZ < 0) continue;
        const Form x = sumOf(T.jobs, bestZ), w = sumOf(Y.jobs, bestS);
        Cases c;
        c.gain = best;
        c.cases = {{w - x, false}, {Y.load + x - T.load - w, false}, {constant(n, 5 * U) + variable(n, 0) - T.load, true}};
        out.push_back(c);
      }
  }

  // Search for a balanced redistribution of the jobs (not trusted, any redistribution is allowed).
  struct Enumeration {
    int r, m, limit, steps = 0;
    std::vector<double> size, rest;
    std::vector<int> to, best;
    double load[3] = {0, 0, 0}, cost;
    bool found = false;
    void go(int i, double current) {
      if (++steps > (found ? limit : 10 * limit)) return;
      if (i == m) { if (current < cost - 1e-12) { cost = current; best = to; found = true; } return; }
      double t[3] = {load[0], load[1], load[2]}, sum = 0, bound = 0;
      for (int a = 1; a < r; a++) for (int b = a; b > 0 && t[b] < t[b - 1]; b--) std::swap(t[b], t[b - 1]);
      for (int j = 0; j < r; j++) {
        sum += t[j];
        const double level = (sum + rest[i]) / (j + 1);
        if (j + 1 == r || level <= t[j + 1]) {
          bound = (j + 1) * level * level;
          for (int q = j + 1; q < r; q++) bound += t[q] * t[q];
          break;
        }
      }
      if (bound >= cost - 1e-9) return;
      for (int j = 0; j < r; j++) {
        bool same = false;
        for (int q = 0; q < j; q++) same |= load[q] == load[j];
        if (same) continue;
        const double o = load[j], w = o + size[i];
        load[j] = w; to[i] = j;
        go(i + 1, current - o * o + w * w);
        load[j] = o;
      }
    }
  };

  // An exact lower bound, times 4r, of  rho^2 = sum L^2 - (sum L)^2/r - sum F  for all loads in the proved ranges
  // (Lemma J5), for the r machines in I. Without F the function is convex, so it lies above its tangent at the
  // centre of the ranges, and F is replaced by a linear upper bound. If a range contains 6k in its interior, it
  // must be split first (mustSplit). widest is the machine whose range should be split next.
  Big radiusSquared(const std::vector<int>& I, int& widest, bool& mustSplit) const {
    const int r = (int)I.size();
    std::vector<Int> centre(r), width(r);                       // twice the centre, twice the half width
    Int sum = 0;
    mustSplit = false;
    for (int k = 0; k < r; k++) {
      const Machine& T = machines[I[k]];
      centre[k] = T.lo + T.hi; width[k] = T.hi - T.lo; sum += centre[k];
    }
    Big v = -(Big)sum * sum, largestLoss = -1;
    widest = -1;
    for (int k = 0; k < r; k++) {
      const Machine& T = machines[I[k]];
      Big slope = 4 * ((Big)r * centre[k] - sum);               // derivative of 4r (sum L^2 - (sum L)^2/r)
      Big cost = 0;                                             // 4r F at the centre
      if (T.kind == Machine::LIGHT) {                           // F <= 2 (amax - k)(6k - L)
        cost = (Big)4 * r * (amax - U) * (12 * U - centre[k]);
        slope += (Big)8 * r * (amax - U);
      } else if (T.kind == Machine::OTHER && T.lo < 6 * U) {
        if (T.hi > 6 * U) { mustSplit = true; widest = I[k]; return 0; }
        cost = (Big)4 * r * U * (12 * U - centre[k]);           // F = 2k (6k - L)
        slope += (Big)8 * r * U;
      }
      const Big loss = ((slope < 0 ? -slope : slope) * width[k] + 1) / 2;
      v += (Big)r * centre[k] * centre[k] - cost - loss;
      const Big total = loss + (Big)(r - 1) * width[k] * width[k];
      if (total > largestLoss && T.hi - T.lo >= U / 4000) { largestLoss = total; widest = I[k]; }
    }
    return v;
  }

  // The largest integer d that is found with  d^2 * denominator < numerator.
  static Int rootBelow(Big numerator, Big denominator) {
    Int d = (Int)std::floor(std::sqrt((double)numerator / (double)denominator));
    while ((Big)d * d * denominator >= numerator) d--;
    return d;
  }

  // Energy test (Lemma J5) for two or three machines and one redistribution of their core jobs with new loads M.
  // The deviation of M from its mean has length at least rho. So it is not inside the polygon.
  void energy(const std::vector<int>& I, const double* z, std::vector<Cases>& out) const {
    const int r = (int)I.size();
    std::vector<Form> job;
    double old = 0, sum = 0, cost = 0;
    for (int k : I) {
      const Machine& T = machines[k];
      const double L = value(T.load, z);
      old += L * L; sum += L;
      if (T.kind == Machine::PEAK) for (const Form& p : peak) job.push_back(p);
      for (int v : T.jobs) job.push_back(variable(n, v));
      if (T.kind == Machine::LIGHT) cost += 2 * (z[0] - 1) * (6 - L);
      if (T.kind == Machine::OTHER) cost += std::max(0., 2 * (6 - L));
    }
    const int m = (int)job.size();
    std::vector<std::pair<double, int>> order;
    for (int i = 0; i < m; i++) order.push_back({-value(job[i], z), i});
    std::sort(order.begin(), order.end());
    Enumeration e;
    e.r = r; e.m = m; e.limit = enumerationSteps;
    e.size.resize(m); e.rest.assign(m + 1, 0); e.to.assign(m, 0);
    for (int i = 0; i < m; i++) e.size[i] = -order[i].first;
    for (int i = m - 1; i >= 0; i--) e.rest[i] = e.rest[i + 1] + e.size[i];
    e.cost = old - cost;
    e.go(0, 0);
    if (!e.found) return;
    const double rho = std::sqrt(std::max(0., old - cost - sum * sum / r)), delta = std::sqrt(std::max(0., e.cost - sum * sum / r));
    if (rho - delta < 1e-6) return;
    int widest;
    bool mustSplit;
    const Big v = radiusSquared(I, widest, mustSplit);          // v <= 4r rho^2

    double lossFromA = 0;
    for (int k : I)
      if (machines[k].kind == Machine::LIGHT) lossFromA += 2 * ((double)amax / U - z[0]) * (6 - value(machines[k].load, z));
    auto split = [&](double gain) {
      Cases c;
      c.gain = gain;
      if (lossFromA > 0.25 * gain && (double)amax / U - z[0] > 1e-3) {
        c.splitA = true;
        c.at = (Int)std::floor((z[0] * U + amax) / 2);
        out.push_back(c);
        c.splitA = false;
      }
      if (widest < 0) return;
      const Machine& T = machines[widest];
      if (T.hi - T.lo < U / 4000) return;
      c.splitLoad = widest;
      c.at = T.kind == Machine::OTHER && T.lo < 6 * U && T.hi > 6 * U ? 6 * U : (T.lo + T.hi) / 2;
      out.push_back(c);
    };
    if (mustSplit || v <= 0) { split(0.25 * (rho - delta)); return; }

    std::vector<Form> M(r, constant(n, 0));
    for (int i = 0; i < m; i++) M[e.best[i]] = M[e.best[i]] + job[order[i].second];
    double reached = -1;
    if (r == 2) {                                               // (M0 - M1)^2 / 2 >= rho^2
      const Int d = rootBelow(2 * v, 4 * r);
      if (d > 0) {
        Cases c;
        reached = 1e9;
        for (int s = 0; s < 2; s++) {
          c.cases.push_back({M[s] - M[1 - s] - constant(n, d), true});
          reached = std::min(reached, -value(c.cases.back().f, z) / 2);
        }
        c.gain = reached;
        if (reached > 1e-6) out.push_back(c);
      }
    } else {
      for (const Polygon& P : POLYGON) {
        if (&P != POLYGON && reached >= 0.3 * (rho - delta)) break;
        Cases c;
        double gain = 1e9;
        bool usable = true;
        for (const auto& f : P.normal) {
          // f.M <= d for an integer d with d^2 < kappa |f|^2 rho^2
          const Int d = rootBelow((Big)P.kappa * square(f) * v, (Big)1000 * 4 * r);
          if (d <= 0) usable = false;
          std::set<std::array<Int, 3>> images;
          for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++)
              for (Int sign : {1, -1}) {
                if (i == j) continue;
                std::array<Int, 3> g{};
                g[i] = sign * f[0]; g[j] = sign * f[1]; g[3 - i - j] = sign * f[2];
                images.insert(g);
              }
          for (const auto& g : images) {
            const Form h = g[0] * M[0] + g[1] * M[1] + g[2] * M[2] - constant(n, d);
            c.cases.push_back({h, true});
            gain = std::min(gain, -value(h, z) / std::sqrt((double)square(f)));
          }
        }
        if (!usable) continue;
        c.gain = gain;
        if (gain > 1e-6 && (reached < 0 || gain > 1.05 * reached)) out.push_back(c);
        reached = std::max(reached, gain);
      }
    }
    const double possible = (r == 3 ? 0.9974 : 1) * rho - delta;
    if (possible > 1e-6 && reached < goodCut * (sharpGoal ? possible : rho - delta)) split(0.25 * (rho - delta));
  }

  // ---- the case distinctions are followed until every case is contradictory
  void writeSplit(Cases& c) const {
    if (c.splitLoad < 0 && !c.splitA) return;
    const Form f = c.splitA ? peak[0] : machines[c.splitLoad].load;
    c.cases = {{constant(n, c.at) - f, false}, {f - constant(n, c.at), false}};
  }
  bool refuteFrom(const FloatLP::Basis& B, double margin, int depth) {
    if (++nodes > nodeLimit || depth > 400) return false;
    const std::vector<double> z(B.z, B.z + n);
    std::vector<Cases> all;
    gapLaws(z.data(), all);
    crossLaws(z.data(), all);
    const int m = (int)machines.size();
    for (int i = 0; i < m; i++)
      for (int j = i + 1; j < m; j++) {
        energy({i, j}, z.data(), all);
        for (int k = j + 1; k < m; k++) energy({i, j, k}, z.data(), all);
      }

    // Choose the case distinction that looks best. open: the cases that are not contradictory at once.
    struct Open { int number; FloatLP::Basis basis; double margin; Answer answer; };
    int chosen = -1;
    double lowest = 1e18;
    std::vector<Open> open;
    for (size_t q = 0; q < all.size(); q++) {
      Cases& c = all[q];
      writeSplit(c);
      double score = 0;
      if (c.splitA) score = 0.35;
      else if (c.splitLoad >= 0) score = machines[c.splitLoad].hi - machines[c.splitLoad].lo > U / fineLoad ? 0.35 : splitScore;
      const double factor = lp.randomFactor();
      std::vector<Open> now;
      size_t i = 0;
      for (; i < c.cases.size() && score * factor < lowest; i++) {
        add(c.cases[i].f, c.cases[i].strict);
        Open o{(int)i, B, 0, MAYBE};
        o.answer = empty(o.basis, o.margin);
        pop();
        if (o.answer == EMPTY) continue;
        const double f = std::min(1., std::max(0., o.margin) / std::max(margin, 1e-12));
        score += o.answer == UNDECIDED ? 1000 : o.answer == FLAT ? 0.3 : 0.15 + f * f;
        now.push_back(o);
      }
      if (score * factor < lowest && i == c.cases.size()) { lowest = score * factor; chosen = (int)q; open = now; }
      if (lowest == 0) break;
    }
    if (chosen < 0) return false;

    const Cases c = all[chosen];
    for (const Open& o : open) {
      if (o.answer == UNDECIDED) return false;
      const Int oldA = amax;
      Machine saved;
      if (c.splitLoad >= 0) {
        saved = machines[c.splitLoad];
        (o.number == 0 ? machines[c.splitLoad].hi : machines[c.splitLoad].lo) = c.at;
      }
      if (c.splitA && o.number == 0) amax = c.at;
      add(c.cases[o.number].f, c.cases[o.number].strict);
      if (o.answer == FLAT) lp.setStrictOnly(true);
      const bool ok = refuteFrom(o.basis, o.margin, depth + 1);
      if (o.answer == FLAT) lp.setStrictOnly(false);
      pop();
      if (c.splitLoad >= 0) machines[c.splitLoad] = saved;
      amax = oldA;
      if (!ok) return false;
    }
    return true;
  }

  // True only if no configuration satisfies the system. findRanges must have been called.
  bool refute() {
    struct Setting { double goodCut, splitScore, fineLoad; bool sharpGoal; int steps, laws; double noise; Int nodeLimit; };
    std::vector<Setting> settings = {
      {.3, 1.5, 100, false, 3000, 1, 0, 800}, {.3, .35, 100, false, 3000, 1, 0, 1500}, {.5, .35, 100, true, 3000, 1, 0, 1500}};
    for (int i = 0; i < 20; i++) settings.push_back({.3, i % 2 ? 1.5 : .7, 100, false, 3000, 1 + i % 4, .5, 800});
    settings.insert(settings.end(), {
      {.8, .8, 300, false, 3000, 1, 0, 3000}, {.3, 1.5, 20, false, 3000, 1, 0, 6000}, {.1, 3, 50, false, 3000, 1, 0, 6000},
      {.3, 1.5, 100, false, 400000, 1, 0, 1500}, {.3, .35, 100, false, 400000, 1, 0, 3000}});
    for (int i = 0; i < 20; i++) settings.push_back({.3, i % 2 ? 1.5 : .5, 100, i % 3 == 0, 3000, 1 + i % 4, .7, 4000});
    settings.push_back({.3, .35, 1000, false, 3000, 1, 0, 40000});
    lp.random = 1;
    const std::vector<Machine> before = machines;
    for (const Setting& s : settings) {
      goodCut = s.goodCut; splitScore = s.splitScore; fineLoad = s.fineLoad; sharpGoal = s.sharpGoal;
      enumerationSteps = s.steps; lawsPerMachine = s.laws; nodeLimit = s.nodeLimit; nodes = 0;
      machines = before;
      lp.setNoise(s.noise);
      FloatLP::Basis B;
      lp.init(B);
      double margin;
      const Answer answer = empty(B, margin);
      if (answer == EMPTY) return true;
      if (answer == UNDECIDED) return false;
      if (answer == FLAT) lp.setStrictOnly(true);
      const bool ok = refuteFrom(B, margin, 0);
      if (answer == FLAT) lp.setStrictOnly(false);
      if (ok) return true;
    }
    return false;
  }
};

// ---------------------------------------------------------------------------------- nodes of a certificate
// A region: known machines (kind, number of core jobs) and inequalities h >= 0 for the parameters
// (a, b and the jobs of the known machines). Its forms have PARAMETERS + 1 entries.
struct Region {
  std::vector<std::pair<int, int>> known;
  std::vector<Form> h;
  int parameters() const { int n = 2; for (const auto& k : known) n += k.second; return n; }
};
// A price: value[i]/Q on the sizes from cut[i] up to cut[i+1]; the last cell ends at 6k; 0 on sizes up to k.
struct Price { std::vector<Form> cut; std::vector<Int> value; Int Q = 0; };
struct Node {
  char letter = 'E';
  Region region;
  Price price;
  std::vector<int> counted;
  std::vector<Node> child;
};

const char* reason = "";
bool no(const char* why) { reason = why; return false; }

Form parameter(int i) { return variable(PARAMETERS, i); }
Form number(Int c) { return constant(PARAMETERS, c); }
Form lift(const Form& g, int n) {                               // the same form for a system with n variables
  Form f = constant(n, g[PARAMETERS]);
  for (int i = 0; i < PARAMETERS; i++) {
    if (i < n) f[i] = g[i];
    else if (g[i]) { std::puts("REJECTED: a form uses a job that does not exist"); std::exit(1); }
  }
  return f;
}

// The system for a region, with the facts about P and the known machines. If extra > 0, one more machine X with
// this number of core jobs is added; its jobs are the last variables.
void build(System& S, const Region& R, int extra) {
  const int n = R.parameters() + extra;
  S.n = n;
  S.facts.clear(); S.machines.clear(); S.lp.start(n);
  Form sum = constant(n, 7 * U * n);
  for (int i = 0; i < n; i++) { S.add(variable(n, i), false); sum = sum - variable(n, i); }
  S.add(sum, false);                                            // trivial, needed as a start for FloatLP
  const Form a = variable(n, 0), b = variable(n, 1), c = constant(n, 7 * U) - a - b;
  S.peak[0] = a; S.peak[1] = b; S.peak[2] = c;
  S.add(b - a, false); S.add(c - b, false); S.add(a - constant(n, U), true);
  S.add(constant(n, 2 * U) - a, false);                         // only triangles with a <= 2k are accepted
  S.machines.push_back({Machine::PEAK, {}, constant(n, 7 * U), 7 * U, 7 * U});
  int next = 2;
  auto addMachine = [&](Machine::Kind kind, int jobs) {
    Machine T{kind, {}, constant(n, 0), 0, kind == Machine::LIGHT ? 6 * U : 7 * U};
    const int first = next;
    for (int j = 0; j < jobs; j++, next++) {
      T.jobs.push_back(next);
      T.load = T.load + variable(n, next);
      S.add(variable(n, next) - constant(n, U), true);          // core jobs are larger than k
      if (j) S.add(variable(n, next - 1) - variable(n, next), false);
    }
    Form pair = constant(n, 6 * U) - variable(n, first);
    if (jobs > 1) pair = pair - variable(n, first + 1);
    S.add(pair, true);                                          // two jobs total less than 6k
    S.add(constant(n, 7 * U) - T.load, false);
    S.add(T.load + a - constant(n, 7 * U), false);              // Lemma J1 for the empty set
    if (kind == Machine::LIGHT) {                               // Lemma J3
      S.add(constant(n, 6 * U) - T.load, true);
      S.add(constant(n, 7 * U) - a - variable(n, first), true);
      S.add(variable(n, next - 1) - a, false);
    }
    S.machines.push_back(T);
  };
  for (const auto& k : R.known) addMachine((Machine::Kind)k.first, k.second);
  if (extra) addMachine(Machine::OTHER, extra);
  for (const Form& h : R.h) S.add(lift(h, n), false);
}

// g >= 0 on the region (linear facts only)
bool nonnegative(const Region& R, const Form& g) {
  System S;
  build(S, R, 0);
  return S.isEmptyWith(-1 * lift(g, S.n), true);
}
// a proved upper bound for a on the region
Int largestA(const Region& R) {
  System S;
  build(S, R, 0);
  Int g = 2 * U;
  for (Int step : {U / 40, U / 400, U / 4000}) while (g - step > U && S.provesAtMost(S.peak[0], g - step)) g -= step;
  return g;
}
// h >= 0 for all configurations in the region that satisfy the other inequalities
bool implied(const Region& R, Int amax, const std::vector<Inequality>& others, const Form& h, int extra) {
  System S;
  build(S, R, extra);
  for (const Inequality& q : others) S.add(q.f, q.strict);
  S.add(-1 * h, true);
  return S.isEmpty() || (S.findRanges(amax) && S.refute());
}
// a lower bound for the price of a job whose size is the form g
Int lowestValue(const Region& R, const Price& p, const Form& g) {
  Int v = 0;
  for (size_t i = 0; i < p.cut.size() && nonnegative(R, g - p.cut[i]); i++) v = p.value[i];
  return v;
}

// (P1) The price is well defined and every bin has price at most Q.
bool validPrice(const Region& R, const Price& p) {
  const int L = (int)p.cut.size();
  if (p.Q <= 0) return no("Q is not positive");
  if (!L || p.cut[0] != number(U)) return no("the first cut is not k");
  for (int i = 0; i < L; i++) {
    if (p.value[i] < 0 || (i && p.value[i] < p.value[i - 1])) return no("the price is not monotone");
    if (!nonnegative(R, (i + 1 < L ? p.cut[i + 1] : number(6 * U)) - p.cut[i])) return no("the cuts are not in order");
  }
  // For each list of cells of value above Q the lower ends must add up to at least 6k everywhere in the region.
  System S;
  build(S, R, 0);
  std::function<bool(int, Int, const Form&)> fits = [&](int from, Int v, const Form& sum) {
    for (int l = from; l >= 0; l--) {
      if (!p.value[l]) continue;
      const Form t = sum + lift(p.cut[l], S.n);
      if (S.isEmptyWith(constant(S.n, 6 * U) - t, true)) continue;      // no bin contains these cells
      if (v + p.value[l] > p.Q || !fits(l, v + p.value[l], t)) return false;
    }
    return true;
  };
  return fits(L - 1, 0, constant(S.n, 0)) || no("a bin has price above Q");
}

// Calls f for every class: a list of cells of total value below Q that can contain the core of a machine.
// Returns false as soon as f returns false.
bool forEachClass(const Region& R, const Price& p, const std::function<bool(const std::vector<int>&)>& f) {
  System S;
  build(S, R, 0);
  const int n = S.n;
  std::vector<int> cells;
  auto possible = [&](const Form& g) { return !S.isEmptyWith(g, false); };
  std::function<bool(int, Int, const Form&, const Form&)> go = [&](int from, Int v, const Form& lo, const Form& hi) {
    if (!cells.empty() && possible(hi + variable(n, 0) - constant(n, 7 * U)) && !f(cells)) return false;
    if (cells.size() == 6) return true;                         // 7 core jobs total more than 7k
    for (int l = from; l >= 0; l--) {
      if (v + p.value[l] >= p.Q) continue;
      const Form t = lo + lift(p.cut[l], n);
      if (!possible(constant(n, 7 * U) - t)) continue;
      const Form end = l + 1 < (int)p.cut.size() ? lift(p.cut[l + 1], n) : constant(n, 6 * U);
      cells.push_back(l);
      const bool ok = go(l, v + p.value[l], t, hi + end);
      cells.pop_back();
      if (!ok) return false;
    }
    return true;
  };
  return go((int)p.cut.size() - 1, 0, constant(n, 0), constant(n, 0));
}
// The jobs first, first+1, ... lie in these cells.
std::vector<Inequality> inCells(const Price& p, const std::vector<int>& cells, int n, int first) {
  std::vector<Inequality> q;
  for (size_t i = 0; i < cells.size(); i++) {
    const size_t l = cells[i];
    const Form x = variable(n, first + (int)i);
    q.push_back({x - lift(p.cut[l], n), false});
    q.push_back({(l + 1 < p.cut.size() ? lift(p.cut[l + 1], n) : constant(n, 6 * U)) - x, true});
  }
  return q;
}
// No configuration in the region has jobs in these cells. The jobs are those of a new machine with extra jobs
// (first = number of parameters), or those of a known machine (extra = 0).
bool refuteClass(const Region& R, Int amax, const Price& p, const std::vector<int>& cells, int first, int extra) {
  System S;
  build(S, R, extra);
  for (const Inequality& q : inCells(p, cells, S.n, first)) S.add(q.f, q.strict);
  return S.isEmpty() || (S.findRanges(amax) && S.refute());
}

bool checkNode(const Node& N);

bool checkSplit(const Node& N, Int amax) {
  const Region& R = N.region;
  if (N.child.size() != 2) return no("a node S needs two children");
  const Node &x = N.child[0], &y = N.child[1];
  if (x.letter == 'E' && y.letter == 'E') return no("both children are empty");
  const int n = R.parameters();
  std::vector<Form> need[2];                                    // conditions of the children that can fail in R
  for (int s = 0; s < 2; s++) {
    const Node& c = N.child[s];
    if (c.letter == 'E') continue;
    if (c.region.known != R.known) return no("a child of S has other known machines");
    for (const Form& h : c.region.h) if (!implied(R, amax, {}, lift(h, n), 0)) need[s].push_back(lift(h, n));
  }
  if ((x.letter == 'E' && !need[1].empty()) || (y.letter == 'E' && !need[0].empty())) return no("the children do not cover the region");
  if (x.letter != 'E' && y.letter != 'E')
    for (const Form& f : need[0]) for (const Form& g : need[1])
      if (!implied(R, amax, {{-1 * f, true}}, g, 0)) return no("the children do not cover the region");
  for (const Node& c : N.child) if (c.letter != 'E' && !checkNode(c)) return false;
  return true;
}

bool checkPriceNode(const Node& N, Int amax) {
  const Region& R = N.region;
  const Price& p = N.price;
  const int n = R.parameters();
  if (!validPrice(R, p)) return false;
  // (P2) P and the counted machines have total price above Q per machine, the other known machines at least Q.
  std::vector<bool> counted(R.known.size(), N.letter == 'R');
  for (int r : N.counted) {
    if (r < 0 || r >= (int)counted.size()) return no("bad number of a machine");
    counted[r] = true;
  }
  const Form a = parameter(0), b = parameter(1);
  Int surplus = lowestValue(R, p, a) + lowestValue(R, p, b) + lowestValue(R, p, number(7 * U) - a - b) - p.Q;
  int first = 2;
  for (size_t r = 0; r < R.known.size(); first += R.known[r].second, r++) {
    const int jobs = R.known[r].second;
    if (counted[r]) {
      surplus -= p.Q;
      for (int j = 0; j < jobs; j++) surplus += lowestValue(R, p, parameter(first + j));
    } else if (!forEachClass(R, p, [&](const std::vector<int>& cells) {
                 return (int)cells.size() != jobs || refuteClass(R, amax, p, cells, first, 0);
               })) return no("a known machine that is not counted can have price below Q");
  }
  if (surplus <= 0) return no("the total price is not large enough");
  // The form of the children: the known machines of R in the same order, and one new machine.
  for (const Node& c : N.child) {
    if (c.letter == 'E') continue;
    std::vector<std::pair<int, int>> known = c.region.known;
    if (known.size() != R.known.size() + 1 || known.back().first != Machine::OTHER) return no("bad child of R");
    known.pop_back();
    if (known != R.known) return no("a child of R does not keep the known machines");
  }
  // (P3) Every class is contradictory, or (only for R) it lies in the region of a child.
  const bool ok = forEachClass(R, p, [&](const std::vector<int>& cells) {
    const int q = (int)cells.size();
    const std::vector<Inequality> in = inCells(p, cells, n + q, n);
    for (const Node& c : N.child) {
      if (c.letter == 'E' || c.region.known.back().second != q) continue;
      bool inside = true;
      for (const Form& h : c.region.h) if (!implied(R, amax, in, lift(h, n + q), q)) { inside = false; break; }
      if (inside) return true;
    }
    return refuteClass(R, amax, p, cells, n, q);
  });
  if (!ok) return no("a class is not refuted");
  for (const Node& c : N.child) if (c.letter != 'E' && !checkNode(c)) return false;
  return true;
}

// True only if no configuration lies in the region of the node.
bool checkNode(const Node& N) {
  const Int amax = largestA(N.region);
  switch (N.letter) {
    case 'I': {
      System S;
      build(S, N.region, 0);
      return (S.findRanges(amax) && S.refute()) || no("a region I is not contradictory");
    }
    case 'S': return checkSplit(N, amax);
    case 'C': case 'R': return checkPriceNode(N, amax);
    default: return no("unexpected node");
  }
}

// ---------------------------------------------------------------------------------------------- triangles
// n, i, j, u: with s = 1/n the triangle with the corners (in units of k)
//   u = 1:  (1+is, 1+js), (1+(i+1)s, 1+js), (1+is, 1+(j+1)s)
//   u = 0:  (1+(i+1)s, 1+(j+1)s), (1+(i+1)s, 1+js), (1+is, 1+(j+1)s)
typedef std::array<Int, 4> Triangle;

bool checkTriangle(const Triangle& t, const std::string& mode, const std::vector<Node>& trees) {
  const Int w = U / t[0], A = U + t[1] * w, B = U + t[2] * w;
  const Form a = parameter(0), b = parameter(1);
  Region R;
  if (t[3]) R.h = {a - number(A), b - number(B), number(A + B + w) - a - b};
  else R.h = {number(A + w) - a, number(B + w) - b, a + b - number(A + B + w)};
  if (A + w > 2 * U) return no("a can be larger than 2k");
  auto fromRoot = [&](const Region& Y, const Node& root) {
    const Int amax = largestA(Y);
    for (const Form& h : root.region.h)
      if (!implied(Y, amax, {}, lift(h, Y.parameters()), 0)) return no("the root does not contain the triangle");
    return checkNode(root);
  };
  if (mode == "N") {
    if (trees.size() != 1 || trees[0].letter == 'E' || !trees[0].region.known.empty()) return no("bad root");
    return fromRoot(R, trees[0]);
  }
  if (mode != "Y") return no("bad mode");
  for (int m = 2; m <= 5; m++) {                                // the light machine has 2 to 5 core jobs
    Region Y = R;
    Y.known = {{Machine::LIGHT, m}};
    System S;
    build(S, Y, 0);
    if (S.isEmpty()) continue;
    const Node* root = nullptr;
    for (const Node& c : trees) if (c.letter != 'E' && c.region.known == Y.known) root = &c;
    if (root) { if (!fromRoot(Y, *root)) return false; }
    else if (!S.findRanges(largestA(Y)) || !S.refute()) return no("no tree for this number of core jobs");
  }
  return true;
}

// (C) Coverage. The domain is given by a <= amax, b - a >= g1 and c - b >= g2, in units of k/M.
struct Coverage {
  static const Int M = 19200;
  typedef std::vector<std::pair<Int, Int>> Points;              // (a, b) in units of k/M
  const std::set<Triangle>& accepted;
  Int amax, g1, g2;
  // Is there an interior point of the triangle in the interior of the domain? Exact: all corners are integers.
  bool meets(const Triangle& t) const {
    const Int w = M / t[0], A = M + t[1] * w, B = M + t[2] * w;
    Points P = t[3] ? Points{{A, B}, {A + w, B}, {A, B + w}} : Points{{A + w, B + w}, {A, B + w}, {A + w, B}};
    for (int side = 0; side < 3; side++) {
      auto f = [&](const std::pair<Int, Int>& p) {
        return side == 0 ? amax - p.first : side == 1 ? p.second - p.first - g1 : 7 * M - p.first - 2 * p.second - g2;
      };
      Points Q;
      for (size_t i = 0; i < P.size(); i++) {
        const auto p = P[i], q = P[(i + 1) % P.size()];
        const Int x = f(p), y = f(q);
        if (x >= 0) Q.push_back(p);
        if ((x > 0 && y < 0) || (x < 0 && y > 0)) {
          const Int da = x * (q.first - p.first), db = x * (q.second - p.second);
          if (da % (x - y) || db % (x - y)) { std::puts("REJECTED: the coverage test is not exact"); std::exit(1); }
          Q.push_back({p.first + da / (x - y), p.second + db / (x - y)});
        }
      }
      P = Q;
    }
    Int area = 0;
    for (size_t i = 0; i < P.size(); i++) {
      const auto p = P[i], q = P[(i + 1) % P.size()];
      area += p.first * q.second - q.first * p.second;
    }
    return area != 0;
  }
  bool covered(const Triangle& t) const {
    if (!meets(t) || accepted.count(t)) return true;
    const Int n = 2 * t[0], i = 2 * t[1], j = 2 * t[2], u = t[3];
    if (n > 320) return false;
    return covered({n, i + 1 - u, j + 1 - u, u}) && covered({n, i + 1, j, u}) && covered({n, i, j + 1, u}) &&
           covered({n, i + 1 - u, j + 1 - u, 1 - u});
  }
  bool complete() const {
    for (Int i = 0; i < 20; i++) for (Int j = 0; j < 60; j++) for (Int u = 0; u < 2; u++)
      if (!covered({20, i, j, u})) return false;
    return true;
  }
};

// ------------------------------------------------------------------------------------------------- input
[[noreturn]] void badInput(const char* why) { std::printf("REJECTED: %s\n", why); std::exit(1); }
Int readInt(Int lo, Int hi) {
  Int x;
  if (!(std::cin >> x)) badInput("cannot read the certificate");
  if (x < lo || x > hi) badInput("a number is out of range");
  return x;
}
const Int LARGE = 1000000000;
Form readForm() {
  Form f = number(0);
  for (Int e = readInt(0, PARAMETERS + 1); e > 0; e--) {
    const Int i = readInt(0, PARAMETERS);
    if (f[i]) badInput("an index occurs twice in a form");
    f[i] = readInt(-LARGE, LARGE);
  }
  return f;
}
Node readNode(int depth) {
  Node N;
  std::string s;
  if (!(std::cin >> s) || s.size() != 1 || std::string("EISCR").find(s) == std::string::npos) badInput("bad node");
  if (depth > 100) badInput("the tree is too deep");
  N.letter = s[0];
  if (N.letter == 'E') return N;
  for (Int r = readInt(0, 4); r > 0; r--) {
    const int kind = (int)readInt(1, 2), jobs = (int)readInt(1, 6);
    // Only the first known machine may be the light one. It was chosen at the root.
    if (kind == Machine::LIGHT && !N.region.known.empty()) badInput("a light machine in the wrong place");
    N.region.known.push_back({kind, jobs});
  }
  if (N.region.parameters() > PARAMETERS) badInput("too many parameters");
  for (Int h = readInt(0, 1000); h > 0; h--) N.region.h.push_back(readForm());
  if (N.letter == 'C' || N.letter == 'R') {
    const Int L = readInt(1, 1000);
    for (Int i = 0; i < L; i++) N.price.cut.push_back(readForm());
    for (Int i = 0; i < L; i++) N.price.value.push_back(readInt(0, LARGE));
    N.price.Q = readInt(-LARGE, LARGE);
  }
  if (N.letter == 'C') for (Int s2 = readInt(0, 10); s2 > 0; s2--) N.counted.push_back((int)readInt(0, 10));
  if (N.letter == 'S' || N.letter == 'R') for (Int c = readInt(0, 100000); c > 0; c--) N.child.push_back(readNode(depth + 1));
  return N;
}

int main(int argc, char** argv) {
  const int part = argc > 2 ? std::atoi(argv[1]) : 0, parts = argc > 2 ? std::atoi(argv[2]) : 1;
  if (parts < 1 || part < 0 || part >= parts) { std::puts("usage: check_triangles [i n [v]]  with 0 <= i < n"); return 2; }
  if (!polygonsAreFine()) { std::puts("error in the list of polygons"); return 2; }
  std::set<Triangle> triangles;
  int accepted = 0, rejected = 0, count = 0;
  for (std::string word; std::cin >> word; count++) {
    if (word != "TRI") badInput("TRI expected");
    Triangle t;
    t[0] = readInt(20, 320); t[1] = readInt(0, 1000); t[2] = readInt(0, 1000); t[3] = readInt(0, 1);
    if (t[0] % 20 || (t[0] / 20 & (t[0] / 20 - 1))) badInput("n must be 20, 40, 80, 160 or 320");
    std::string mode;
    std::cin >> mode;
    std::vector<Node> trees;
    for (Int k = readInt(0, 10); k > 0; k--) trees.push_back(readNode(0));
    triangles.insert(t);
    if (count % parts != part) continue;
    const auto start = std::chrono::steady_clock::now();
    const bool ok = checkTriangle(t, mode, trees);
    const double s = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    (ok ? accepted : rejected)++;
    if (!ok || s > 60 || argc > 3) std::printf("triangle %lld %lld %lld %lld: %s%s, %.0f s\n", t[0], t[1], t[2], t[3], ok ? "accepted" : "REJECTED, ", ok ? "" : reason, s);
    if ((accepted + rejected) % 100 == 0) std::printf("... %d triangles accepted so far\n", accepted);
    std::fflush(stdout);
  }
  std::printf("Triangles checked: %d accepted, %d rejected, out of %d (%zu different ones).\n", accepted, rejected, count, triangles.size());
  if (rejected) return 1;
  const Int M = Coverage::M;
  const bool t4 = Coverage{triangles, 2 * M, M * 3 / 10, M * 3 / 10}.complete();
  const bool t5 = Coverage{triangles, 2 * M - M / 100, M / 4, M * 3 / 10}.complete();
  if (parts > 1) std::printf("This was part %d of the parts 0 to %d. A theorem is proved only if all parts are accepted.\n", part, parts - 1);
  const char* yes = parts > 1 ? "the triangles cover all cases" : "the triangles cover all cases, PROVED";
  const char* not_ = "the triangles do NOT cover all cases";
  std::printf("Theorem T4 (a <= 2k, b-a >= 3k/10, c-b >= 3k/10 is impossible): %s\n", t4 ? yes : not_);
  std::printf("Theorem T5 (a <= 199k/100, b-a >= k/4, c-b >= 3k/10 is impossible): %s\n", t5 ? yes : not_);
  return t4 && t5 ? 0 : 1;
}
