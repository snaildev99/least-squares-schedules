// check_near_third.cpp - exact proof of the finite statements (M1), (M2), (M3) of section 6.6 and (O1), (O2), (O3) of sections 7.3, 7.4 of NEAR_THIRD.md.
//
//   g++ -O2 -std=c++17 -o check_near_third check_near_third.cpp && ./check_near_third
//
// One thread, integers only, no input files, about one minute.  The last line must be ALL INEQUALITIES PROVED.
//   ./check_near_third control 1      all bounds in (M1), (M2), (M3) raised by 6/100: must end with NOT PROVED
//   ./check_near_third control 2      the number delta lowered by 1/8, nothing else changed: must end with NOT PROVED
//   ./check_near_third control 3      bundles up to 2+eps allowed in (M1), (M2), (M3): must end with NOT PROVED
//   ./check_near_third selftest       compares the corner bound below with the values at random inner points of the boxes
//
// PARAMETERS.  e = eps and k = zeta/14.  Two families:   (I) k = 0, 0 <= e <= 1/4;   (II) e = 1/4, 0 <= k <= 5/88 (that is 0 <= zeta <= 35/44).
//   d = delta = (1+e)/2 - 11k,   A1 = 1 - zeta = 1 - 14k,   ga = gamma = 28k(2+e),   sg = sigma = 2e - 8e^2,   c = (7/16)(1-4e),
//   rb = 2 - 2e - 2c = 9/8 + 3e/2,   phi(y) = 2y^2 + 6ey,   q(y) = y^2 + 6ey,   Q(y) = q(y) - sigma.
// Names of the functions:  PHI = Phi, JT = J, PSI = Psi, OM = Omega, OS = Omega' (for z = m/32), W2 = the function w2 of the note.
//
// METHOD.  Every coordinate is an integer multiple of 1/N, N = 2^14, at the corners of every box, and all arithmetic is exact in 64-bit integers.
// Every function below is, in each single variable (the others fixed), a polynomial of degree at most 2, or a maximum of two such polynomials.
// If its square term in a variable u can have a negative coefficient -n, we add n'(u-m)^2 >= 0 with n' >= n, where m is a fixed number.  The new
// function is not smaller, and it is convex in each variable separately.  So on a box it is largest at a corner, and the largest corner value is an
// upper bound for the old function on the box.  An upper bound of sup min(f1,f2,..) on a box is the smallest of the upper bounds of f1,f2,..
// We split boxes until the bounds are good enough.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <queue>
#include <algorithm>
typedef int64_t Z;
const Z N = 1 << 14;          // grid: a coordinate u is stored as the integer u N
const Z F = 4;                // a function value f is stored as the integer f F N^2
const Z NONE = INT64_MIN / 4; // "no admissible point"
int CONTROL = 0;              // 0: the proof; 1, 2, 3: the controls
bool SELF = false;            // selftest
struct I { Z l, h; };         // closed interval of a coordinate
inline Z width(I a) { return a.h - a.l; }
inline Z sq(Z a) { return a * a; }
inline Z ceildiv(Z a, Z b) { Z q = a / b; return (a % b != 0 && (a > 0) == (b > 0)) ? q + 1 : q; }  // b > 0

// Parameters at a corner (e, k).  e2 = (e-me)^2 and k2 = (k-mk)^2 repair concavity in e and k.
struct Par { Z e, k, d, A1, sg, ga, c, rb, e2, k2; };   // sg, ga, e2, k2 in units 1/N^2, the others in 1/N
I Ecell, Kcell;                                        // the present parameter cell; one of the two is a point
Par par(Z e, Z k) {
  Par p; p.e = e; p.k = k; p.d = (N + e) / 2 - 11 * k - (CONTROL == 2 ? N / 8 : 0); p.A1 = N - 14 * k; p.sg = 2 * e * N - 8 * e * e; p.ga = 28 * k * (2 * N + e);
  p.c = 7 * (N - 4 * e) / 16; p.rb = CONTROL == 3 ? 2 * N + e : 9 * N / 8 + 3 * e / 2; p.e2 = sq(e - (Ecell.l + Ecell.h) / 2); p.k2 = sq(k - (Kcell.l + Kcell.h) / 2); return p; }
Par PC[2]; int NPC;           // the corner(s) of the parameter cell
I Id, IA1, Ic;                // ranges of d, A1, c on the cell
// As a polynomial in e alone, and in k alone, every function below has a square term with coefficient >= -8.  So we add 16(e-me)^2 + 16(k-mk)^2.
// Concave terms in other variables are repaired where they occur: -u^2 <= m^2 - 2mu.
const Z KE = 16;

long long TESTED = 0, ABOVE = 0;
inline uint64_t rnd() { static uint64_t r = 88172645463325252ull; r ^= r << 13; r ^= r >> 7; r ^= r << 17; return r; }

// largest corner value over the n coordinates x[0..n-1] and the parameter corners; f(p, u) in units 1/(F N^2)
template <int n, class Fn> Z corner(const I *x, const Fn &f) {
  Z best = NONE, u[n > 0 ? n : 1];
  for (int ip = 0; ip < NPC; ip++) for (int s = 0; s < (1 << n); s++) {
    bool skip = false;
    for (int i = 0; i < n; i++) { if ((s >> i) & 1) { if (x[i].l == x[i].h) { skip = true; break; } u[i] = x[i].h; } else u[i] = x[i].l; }
    if (skip) continue;
    Z v = f(PC[ip], u) + F * (KE * PC[ip].e2 + KE * PC[ip].k2); if (v > best) best = v; }
  if (SELF) for (int rep = 0; rep < 2; rep++) {      // a random inner point (e a multiple of 4/N, so that all parameters are integers)
    for (int i = 0; i < n; i++) u[i] = x[i].l + (Z)(rnd() % (uint64_t)(x[i].h - x[i].l + 1));
    Par p = par(Ecell.l + 4 * (Z)(rnd() % (uint64_t)((Ecell.h - Ecell.l) / 4 + 1)), Kcell.l + (Z)(rnd() % (uint64_t)(Kcell.h - Kcell.l + 1)));
    TESTED++; if (f(p, u) > best) ABOVE++; }
  return best; }

// Upper bound of the supremum of bnd over a box: always split the box with the largest bound, until it is small (all free widths <= dl) or its bound is <= good.
template <int n> struct Node { Z u; I x[n]; bool operator<(const Node &o) const { return u < o.u; } };
long long BOXES = 0;
template <int n, class B> Z sup(const I *x0, int nfix, const B &bnd, Z dl, Z good = NONE) {
  std::priority_queue<Node<n>> q; Node<n> t; for (int i = 0; i < n; i++) t.x[i] = x0[i];
  t.u = bnd(t.x); q.push(t);
  while (true) {
    t = q.top(); if (t.u <= good || t.u == NONE) return t.u;
    int k = nfix; for (int i = nfix; i < n; i++) if (width(t.x[i]) > width(t.x[k])) k = i;
    if (width(t.x[k]) <= dl) return t.u;
    q.pop(); BOXES++; Z m = (t.x[k].l + t.x[k].h) / 2;
    Node<n> y = t; y.x[k].h = m; y.u = std::min(t.u, bnd(y.x)); q.push(y); y = t; y.x[k].l = m; y.u = std::min(t.u, bnd(y.x)); q.push(y); } }

inline Z ph_(const Par &p, Z y) { return 2 * y * y + 6 * p.e * y; }      // phi and q of the note, in units 1/N^2
inline Z q_(const Par &p, Z y) { return y * y + 6 * p.e * y; }

// ---------------------------------------------------------------- tables
const Z HZ = N / 256;                       // width of the z cells; cell number i is [i HZ - N/4, (i+1) HZ - N/4]
const int NZ = 320;
const Z HV = N / 64; const int NV = 145;    // width of the v cells, v in [0, 145/64]
inline I zc(int i) { return I{i * HZ - N / 4, (i + 1) * HZ - N / 4}; }
Z PHI[3][NZ], JT[NZ], GT[NZ], QP[NZ], PSI[5][NZ], OM[NV], OS[33][NV];
const Z DL = N / 64;                        // boxes inside the suprema are split down to this width

Z maxg(I z) { return corner<1>(&z, [](const Par &p, const Z *u) { return F * ph_(p, u[0]); }); }
Z maxq(I z) { return corner<1>(&z, [](const Par &p, const Z *u) { return F * q_(p, u[0]); }); }
Z phi(int w2, I z) {                        // w = w2/2
  Z gz = maxg(z); if (z.h <= Ic.l) return gz;
  Z gc = corner<0>(nullptr, [](const Par &p, const Z *) { return F * ph_(p, p.c); });
  Z best = std::min(gz, gc); if (z.l < Ic.h) best = std::max(best, gz);
  for (int piece = 0; piece < 2; piece++) {          // piece 0: b <= c, y = b;  piece 1: b >= c, y = c
    I x[3] = {z, {-3 * Ecell.h, z.h}, {std::max<Z>(0, Id.l), IA1.h}};   // z, b, A
    auto bnd = [&](const I *x) -> Z {
      if (piece == 0 ? (x[1].l > Ic.h || x[2].h < Ic.l - x[1].h) : x[1].h < Ic.l) return NONE;
      Z u = INT64_MAX;
      for (int i = 0; i < 2; i++) for (int j = 0; j < 3; j++) {
        if ((w2 == 2 && j) || (w2 == 0 && i)) continue;
        u = std::min(u, corner<3>(x, [&](const Par &p, const Z *t) {
          Z S = t[0] - t[1], G = S * S - 2 * S * t[2] + ph_(p, piece == 0 ? t[1] : p.c), n = ph_(p, t[0]), K = G + 2 * S * p.rb, M = G + 2 * p.rb * (t[2] - p.d);
          return 2 * (w2 * (i == 0 ? n : K) + (2 - w2) * (j == 0 ? n : j == 1 ? K : M)); })); }
      return u; };
    best = std::max(best, sup<3>(x, 1, bnd, DL, best)); }
  return best; }
Z jump(I z) {
  Z gz = maxg(z); if (z.l < Ic.h) return gz;
  Z best = NONE;
  for (int piece = 0; piece < 2; piece++) {
    I x[2] = {z, {-3 * Ecell.h, z.h}};
    auto bnd = [&](const I *x) -> Z {
      if (piece == 0 ? x[1].l > Ic.h : x[1].h < Ic.l) return NONE;
      return corner<2>(x, [&](const Par &p, const Z *t) { Z S = t[0] - t[1]; return F * (S * S - 2 * S * p.d + ph_(p, piece == 0 ? t[1] : p.c)); }); };
    best = std::max(best, sup<2>(x, 1, bnd, DL)); }
  return std::min(gz, best); }
Z psi(int w4, I z) {                        // w = w4/4
  if (z.h <= 0) return 0;
  Z best = 0;
  for (int piece = 0; piece < 2; piece++) {          // piece 0: b <= 0;  piece 1: b >= 0 (then E is dropped)
    I x[4] = {z, piece == 0 ? I{-3 * Ecell.h, 0} : I{0, z.h}, {std::max<Z>(0, Id.l), IA1.h}, {0, CONTROL == 3 ? 2 * N + Ecell.h : 2 * N - 2 * Ecell.l}};   // z, b, A, r
    auto bnd = [&](const I *x) -> Z {
      if (x[2].h < -x[1].h || (CONTROL != 3 && x[3].l > std::max(N + 2 * Ecell.h, 2 * N - 2 * Ecell.l - 2 * std::max<Z>(0, x[1].l)))) return NONE;
      Z u = INT64_MAX;
      for (int j = 0; j < 3; j++) { if (w4 == 4 && j) continue;
        u = std::min(u, corner<4>(x, [&](const Par &p, const Z *t) {
          Z S = t[0] - t[1], GE = S * S - 2 * S * t[2] + (piece == 0 ? t[1] * (6 * p.e + 2 * t[1]) : 0);
          Z h = GE - 2 * t[3] * (p.A1 - t[2]), m = j == 0 ? q_(p, t[0]) : j == 1 ? GE + 2 * S * t[3] : GE + 2 * t[2] * t[3];
          return w4 * h + (4 - w4) * m; })); }
      return u; };
    best = std::max(best, sup<4>(x, 1, bnd, DL, best)); }
  return best; }
// -w2(t) for t >= 0 is max(t^2-6et, -8e^2), a maximum of two functions, each convex in every variable after the repair in e
inline Z mW2(const Par &p, Z t) { return std::max(t * t - 6 * p.e * t, -8 * p.e * p.e); }
Z omega(bool D, I v, Z top) {                 // OM(v) (D = false, top = 0: bound 1-e for z), OS(top,v) (D = true)
  Z best = NONE;
  for (int piece = 0; piece < 2; piece++) {          // piece 0: S <= top;  piece 1: S >= top, beta >= S-top
    I x[3] = {v, {0, (D ? top + 3 * Ecell.h : N + 2 * Ecell.h)}, {std::max<Z>(0, Id.l), IA1.h}};    // v, S, A
    auto bnd = [&](const I *x) -> Z {
      if (piece == 0 ? x[1].l > (D ? top : N - Ecell.l) : x[1].h < (D ? top : N - Ecell.h)) return NONE;
      Z mB = (x[2].l + x[2].h) / 2 + 14 * ((Kcell.l + Kcell.h) / 2);
      auto base = [&](const Par &p, const Z *t) { return t[1] * t[1] - 2 * t[1] * t[2] + (piece == 0 ? 0 : mW2(p, t[1] - (D ? top : N - p.e))); };
      Z u = corner<3>(x, [&](const Par &p, const Z *t) { return F * (base(p, t) + 2 * t[0] * t[1]); });
      return std::min(u, corner<3>(x, [&](const Par &p, const Z *t) {
        if (!D) return F * (base(p, t) + 2 * t[0] * (t[2] - p.d));
        Z B = t[2] + 14 * p.k;                         // B(1+S-B) + (B-mB)^2 = B(1+S-2mB) + mB^2, in units 1/N^2
        return F * base(p, t) + ceildiv(2 * F * t[0] * (B * (N + t[1] - 2 * mB) + mB * mB), N); })); };
    best = std::max(best, sup<3>(x, 1, bnd, DL)); }
  return best; }
Z look(const Z *t, I v) { Z m = NONE; for (Z i = v.l / HV; i * HV < v.h; i++) m = std::max(m, t[i]); return m; }

// ---------------------------------------------------------------- final inequalities on z1 cell, z2 cell, v interval
long long CELLS = 0;
inline Z RAISE() { return CONTROL == 1 ? F * N * N * 6 / 100 : 0; }
Z maxfH(const I *x) {   // fH - sigma; x = z1, z2, v
  Z ma = 2 * N - (Ecell.l + Ecell.h) - (x[0].l + x[0].h) / 2 - (x[1].l + x[1].h) / 2;
  return RAISE() + corner<3>(x, [&](const Par &p, const Z *t) { Z a = 2 * N - 2 * p.e - t[0] - t[1]; return F * (ma * ma - 2 * ma * a - 2 * t[2] * (p.A1 - a) - p.ga - p.sg); }); }
Z maxfL(const I *x, int kind) {   // kind 0: fL - sigma;  kind 1: -a^2+2va-ga-sigma
  Z ma = 2 * N - (Ecell.l + Ecell.h) - (x[0].l + x[0].h) / 2 - (x[1].l + x[1].h) / 2;
  return RAISE() + corner<3>(x, [&](const Par &p, const Z *t) { Z a = 2 * N - 2 * p.e - t[0] - t[1]; return F * (ma * ma - 2 * ma * a + 2 * t[2] * (kind ? a : a - p.d) - p.ga - p.sg); }); }
bool PQ(int zi, int zj, I v) {   // sup_b min(PP,QQ) < 0
  for (int piece = 0; piece < 2; piece++) {
    I x[4] = {zc(zi), zc(zj), v, piece == 0 ? I{-3 * Ecell.h, 0} : I{0, std::max<Z>(0, zc(zi).h)}};
    Z ma = 2 * N - (Ecell.l + Ecell.h) - (x[0].l + x[0].h) / 2 - (x[1].l + x[1].h) / 2;
    auto bnd = [&](const I *x) -> Z {
      Z P = RAISE() + QP[zj] + corner<4>(x, [&](const Par &p, const Z *t) { Z a = 2 * N - 2 * p.e - t[0] - t[1], S = t[0] - t[3];
        return F * (ma * ma - 2 * ma * a - 2 * t[2] * (p.A1 - a) - p.ga - p.sg + S * S - 2 * S * p.d + (piece == 0 ? mW2(p, -t[3]) : 0)); });
      if (P < 0) return P;
      return std::min(P, RAISE() + PSI[4][zj] + corner<4>(x, [&](const Par &p, const Z *t) { Z a = 2 * N - 2 * p.e - t[0] - t[1], S = t[0] - t[3];
        return F * (ma * ma - 2 * ma * a - p.ga - p.sg + 2 * t[2] * (S + a - p.d) + S * S - 2 * S * p.d + (piece == 0 ? t[3] * (6 * p.e + 2 * t[3]) : 0)); })); };
    if (sup<4>(x, 3, bnd, DL, -1) >= 0) return false; }
  return true; }
bool finalv(int i, int j, I v) {   // z1 in cell i, z2 in cell j <= i: (M1) and (M2) for v in the interval
  CELLS++; I x[3] = {zc(i), zc(j), v}; Z fH = maxfH(x), fL = maxfL(x, 0);
  Z A = std::min(PHI[1][i] + PHI[1][j], std::min(PHI[0][i] + PHI[2][j], PHI[2][i] + PHI[0][j]));
  Z a1 = std::min(JT[i] + PHI[2][j], GT[i] + PHI[0][j]), a2 = std::min(JT[j] + PHI[2][i], GT[j] + PHI[0][i]);
  if (fH + std::max(A, std::max(a1, a2)) < 0) return true;                    // V settles (M1) and (M2)
  Z B = PSI[2][i] + PSI[2][j]; for (int w = 0; w < 5; w++) B = std::min(B, PSI[w][i] + PSI[4 - w][j]);
  Z C = look(OM, v); bool C1 = fH + QP[i] + C < 0, C2 = fH + QP[j] + C < 0;
  bool ok = fL + B < 0 || C1 || C2;
  if (ok) ok = C1 || fL + QP[i] + PSI[4][j] < 0 || PQ(i, j, v);                // (M2), i = 1: light row in the end part of branch 1
  if (ok) ok = zc(j).h <= 0 || C2 || fL + QP[j] + PSI[4][i] < 0 || PQ(j, i, v); // (M2), i = 2
  if (ok) return true;
  if (width(v) <= N / 128) return false;
  Z m = (v.l + v.h) / 2; return finalv(i, j, I{v.l, m}) && finalv(i, j, I{m, v.h}); }
inline int dt(int i) { return (int)std::max<Z>(0, ceildiv(32 * zc(i).h, N)); }   // smallest m >= 0 with z <= m/32 on cell i
bool finalT(int i, int j, I v, Z amax) {
  if (v.l > amax - Id.l) return true;
  CELLS++; I x[3] = {zc(i), zc(j), v}; Z B = PSI[2][i] + PSI[2][j]; for (int w = 0; w < 5; w++) B = std::min(B, PSI[w][i] + PSI[4 - w][j]);
  if (maxfL(x, 1) + B < 0) return true;
  if (maxfH(x) + std::min(QP[j] + look(OS[dt(i)], v), QP[i] + look(OS[dt(j)], v)) < 0) return true;
  if (width(v) <= N / 128) return false;
  Z m = (v.l + v.h) / 2; return finalT(i, j, I{v.l, m}, amax) && finalT(i, j, I{m, v.h}, amax); }

// ---------------------------------------------------------------- overshoot rows: (O1), (O2), (O3)
template <int n, class C> bool split(I *x, const C &claim) {   // plain subdivision: claim(box) is true if it holds on the box or the box has no admissible point
  BOXES++; if (claim(x)) return true;
  int k = 0; for (int i = 0; i < n; i++) if (width(x[i]) > width(x[k])) k = i;
  if (width(x[k]) <= 16) return false;
  I s = x[k]; Z m = (s.l + s.h) / 2; x[k] = I{s.l, m}; bool r = split<n>(x, claim); x[k] = I{m, s.h}; r = r && split<n>(x, claim); x[k] = s; return r; }
// admissible overshoot row: 2e <= beta <= 3e, max(d,beta) <= A <= min((1-e+beta)/2, A1)
bool none(I b, I A) { return b.h < 2 * Ecell.l || b.l > 3 * Ecell.h || A.h < Id.l || A.h < b.l || 2 * A.l > N - Ecell.l + b.h || A.l > IA1.h; }
inline Z Sb(const Par &p, Z b) { return N - p.e + b; }
inline Z EE2(const Par &p, Z b, Z A, Z r) { Z S = Sb(p, b); return 2 * S * (S - 2 * A) + 2 * r * (2 * A - p.A1 - p.d) - p.ga; }   // 2 EE
inline Z K2(Z b, Z A, Z r, Z mA) { return 2 * std::max(2 * A * r + mA * mA - 2 * mA * A, b * b - 2 * b * (A - r)); }                 // 2 KK, with -A^2 repaired
bool over1() {
  const Z XX = 9 * (F * N * N / 64); I x[3] = {{2 * Ecell.l, 3 * Ecell.h}, {std::max<Z>(0, Id.l), IA1.h}, {0, 2 * N - 2 * Ecell.l}};   // beta, A, r
  return split<3>(x, [&](const I *x) {
    if (none(x[0], x[1])) return true;
    Z mA = (x[1].l + x[1].h) / 2;
    Z E = corner<3>(x, [&](const Par &p, const Z *t) { return 2 * EE2(p, t[0], t[1], t[2]); }), K = corner<3>(x, [&](const Par &, const Z *t) { return 2 * K2(t[0], t[1], t[2], mA); });
    if (std::min(E, K) >= XX) return false;
    auto with = [&](int s2) {   // largest of min(EE,KK) - s(beta) - (s2/2) sigma < 0 ?
      auto sh = [&](const Par &p, const Z *t) { return F * (2 * t[0] * t[0] - 6 * p.e * t[0]) - 2 * s2 * p.sg; };
      return corner<3>(x, [&](const Par &p, const Z *t) { return 2 * EE2(p, t[0], t[1], t[2]) + sh(p, t); }) < 0 || corner<3>(x, [&](const Par &p, const Z *t) { return 2 * K2(t[0], t[1], t[2], mA) + sh(p, t); }) < 0; };
    if (with(1)) return true;
    auto Q = [&](int m) { return corner<2>(x, [&](const Par &p, const Z *t) { return F * (q_(p, t[1] - t[0] - m * p.e) - p.sg); }); };
    return (with(2) || Q(0) < 0) && Q(2) + XX < 0; }); }
// E0 - ga - sigma - B(6e-B), two versions; t = beta_i, beta_j, rho
inline Z com(const Par &p, const Z *t, int ver) { Z S = Sb(p, t[0]), Ai = p.d + t[2], B = t[0] + t[1];
  return S * S - 2 * S * (ver ? Ai : p.d) + (ver ? 2 * t[2] * Ai : 0) - p.ga - p.sg - B * (6 * p.e - B); }
bool noL(I b, I rho) { I A{Id.l + rho.l, Id.h + rho.h}; return b.h < 2 * Ecell.l || b.l > 3 * Ecell.h || A.h < b.l || A.l > IA1.h || 2 * Id.l > N - Ecell.l + b.h; }
bool over2() {
  I x[3] = {{2 * Ecell.l, 3 * Ecell.h}, {0, 3 * Ecell.h}, {0, IA1.h - std::max<Z>(0, Id.l)}};
  return split<3>(x, [&](const I *x) {
    if (noL(x[0], x[2])) return true;
    for (int v = 0; v < 2; v++) if (corner<3>(x, [&](const Par &p, const Z *t) { return F * (com(p, t, v) + 22 * p.k * (N + p.e)); }) < 0) return true;
    return corner<3>(x, [&](const Par &p, const Z *t) { return F * (q_(p, p.d + t[2] - t[0] - t[1]) - p.sg); }) < 0; }); }
bool over3() {
  I x[5] = {{2 * Ecell.l, 3 * Ecell.h}, {2 * Ecell.l, 3 * Ecell.h}, {0, IA1.h - std::max<Z>(0, Id.l)}, {std::max<Z>(0, Id.l), IA1.h}, {0, 2 * N - 2 * Ecell.l}};  // beta_i, beta_j, rho, A_j, r_j
  return split<5>(x, [&](const I *x) {
    if (noL(x[0], x[2]) || none(x[1], x[3])) return true;
    Z mA = (x[3].l + x[3].h) / 2;
    for (int v = 0; v < 2; v++) {
      if (corner<5>(x, [&](const Par &p, const Z *t) { Z S = Sb(p, t[1]); return F * (com(p, t, v) + S * (S - 2 * t[3]) - 2 * t[4] * (p.A1 - t[3])); }) < 0) return true;
      if (corner<5>(x, [&](const Par &p, const Z *t) { return F * (com(p, t, v) + std::max<Z>(0, (N - p.e) * (22 * p.k - 2 * p.e))) + 2 * K2(t[1], t[3], t[4], mA); }) < 0) return true; }
    auto q = [&](const Par &p, const Z *t) { return F * (q_(p, p.d + t[2] - t[0] - t[1]) - p.sg); };
    return corner<5>(x, [&](const Par &p, const Z *t) { return q(p, t) + 2 * EE2(p, t[1], t[3], t[4]); }) < 0 || corner<5>(x, [&](const Par &p, const Z *t) { return q(p, t) + 2 * K2(t[1], t[3], t[4], mA); }) < 0; }); }

// ---------------------------------------------------------------- one parameter cell
void setcell(I e, I k) {
  Ecell = e; Kcell = k; NPC = 0; PC[NPC++] = par(e.l, k.l); if (e.h > e.l) PC[NPC++] = par(e.h, k.l); else if (k.h > k.l) PC[NPC++] = par(e.l, k.h);
  auto rng = [&](Z Par::*f) { I r{PC[0].*f, PC[0].*f}; for (int i = 1; i < NPC; i++) { r.l = std::min(r.l, PC[i].*f); r.h = std::max(r.h, PC[i].*f); } return r; };
  Id = rng(&Par::d); IA1 = rng(&Par::A1); Ic = rng(&Par::c); }   // d, A1, c are affine in e and in k
bool cell(I e, I k) {
  setcell(e, k);
  bool t1 = e.h * 16 <= N || over1(), t2 = e.h * 16 <= N || over2(), t3 = e.h * 16 <= N || over3();
  int top = 0; while (zc(top).l < N - Ecell.l) top++;      // cells 0..top-1 cover [-1/4, 1-e]
  int bot = 0; while (zc(bot).h < -Ecell.h) bot++;
  for (int i = bot; i < top; i++) { I z = zc(i); GT[i] = maxg(z); QP[i] = z.h <= 0 ? 0 : maxq(I{std::max<Z>(0, z.l), z.h});
    for (int w = 0; w < 3; w++) { PHI[w][i] = phi(w, z); }
    JT[i] = jump(z);
    for (int w = 0; w < 5; w++) { PSI[w][i] = psi(w, z); } }
  for (int i = 0; i < NV; i++) { I v{i * HV, (i + 1) * HV}; OM[i] = omega(false, v, 0); OS[0][i] = 0; for (int m = 1; m <= 32; m++) OS[m][i] = v.l <= N ? omega(true, v, m * N / 32) : 0; }
  bool f1 = true, f2 = true;
  for (int i = bot; i < top; i++) for (int j = bot; j <= i; j++) {
    Z amax = 2 * N - 2 * Ecell.l - zc(i).l - zc(j).l, amin = 2 * N - 2 * Ecell.h - zc(i).h - zc(j).h;
    if (amax < Id.l || amin > IA1.h) continue;
    if (f1) f1 = finalv(i, j, I{0, 2 * N + Ecell.h});
    if (f2) f2 = finalT(i, j, I{0, N}, amax); }
  bool ok = t1 && t2 && t3 && f1 && f2;
  if (!ok) printf("  not proved on e = [%lld,%lld]/%lld, k = [%lld,%lld]/%lld: (M1),(M2) %s, (M3) %s, (O1) %s, (O2) %s, (O3) %s\n", (long long)e.l, (long long)e.h, (long long)N,
                  (long long)k.l, (long long)k.h, (long long)N, f1 ? "ok" : "FAIL", f2 ? "ok" : "FAIL", t1 ? "ok" : "FAIL", t2 ? "ok" : "FAIL", t3 ? "ok" : "FAIL");
  return ok; }
int main(int argc, char **argv) {
  if (argc == 3 && !strcmp(argv[1], "control")) CONTROL = atoi(argv[2]);
  else if (argc == 2 && !strcmp(argv[1], "selftest")) SELF = true;
  else if (argc != 1) { printf("usage: check_near_third [control 1|2|3] [selftest]\n"); return 2; }
  if (argc == 3 && (CONTROL < 1 || CONTROL > 3)) { printf("controls: 1, 2, 3\n"); return 2; }
  const Z HE = N / 256, HK = N / 1024;      // widths of the parameter cells: 1/256 in e, 1/1024 in k (that is 14/1024 in zeta)
  const Z LE = SELF ? 16 : 1;               // the selftest takes only every 16th parameter cell
  bool ok1 = true, ok2 = true; int n1 = 0, n2 = 0;
  for (Z e = 0; e < N / 4; e += LE * HE) { n1++; ok1 = cell(I{e, e + HE}, I{0, 0}) && ok1; if (CONTROL && !ok1) break; }
  printf("family I   (zeta = 0, 0 <= eps <= 1/4):     %d parameter cells, %s\n", n1, ok1 ? "ok" : "FAILED"); fflush(stdout);
  for (Z k = 0; 88 * k < 5 * N; k += LE * HK) { n2++; ok2 = cell(I{N / 4, N / 4}, I{k, k + HK}) && ok2; if (CONTROL && !ok2) break; }
  printf("family II  (eps = 1/4, 0 <= zeta <= 35/44): %d parameter cells, %s\n", n2, ok2 ? "ok" : "FAILED");
  printf("boxes %lld, final cells %lld\n", BOXES, CELLS);
  if (SELF) { printf("inner points %lld, above the corner bound %lld\n%s\n", TESTED, ABOVE, ABOVE ? "SELFTEST FAILED" : "SELFTEST PASSED (this run is not the proof)"); return ABOVE != 0; }
  printf("%s\n", ok1 && ok2 ? "ALL INEQUALITIES PROVED" : "NOT PROVED"); return !(ok1 && ok2); }
