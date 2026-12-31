// Exact checker for the certificates of Theorem P and Theorem L in PEAKS.md.
// Integers only. The format and the reason why these checks suffice are in section 5 of PEAKS.md.
//
//   g++ -O2 -std=c++17 -o check_peaks check_peaks.cpp && ./check_peaks *.txt
//
// Certificate (whitespace separated integers):
//   N E k dmin
//   number of weights, then for each weight:  Q theta v[theta] v[theta+1] ... v[N]
//   number of boxes,   then for each box:     d0 d1  l1 ... lk  u1 ... uk  w
//
// Statement proved by an accepted certificate, for every number of machines and all real job sizes:
// if the best makespan is N, a machine of largest load X in a least-squares schedule has exactly k jobs,
// and some load is at most N - dmin, then X <= N + E.
#include <algorithm>
#include <bitset>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <string>
#include <utility>
#include <vector>

typedef long long ll;
typedef std::vector<int> Ints;
const int MAXSUM = 2048;                 // capacity of the bit sets of subset sums
typedef std::bitset<MAXSUM> Sums;

struct Weight { ll Q; int theta; std::vector<ll> v; };        // v[c] = 0 for c < theta
struct Box { int d0, d1; Ints l, u; int w; };

int N, E, k, dmin, X;                    // X = N + E
std::vector<Weight> weights;
std::vector<Box> boxes;
std::string file;

[[noreturn]] void reject(const std::string& why) {
  std::printf("%s: REJECTED, %s\n", file.c_str(), why.c_str());
  std::exit(1);
}

int readInt(std::istream& in) {
  int a;
  if (!(in >> a)) reject("cannot read the file");
  return a;
}

void readCertificate() {
  std::ifstream in(file);
  N = readInt(in); E = readInt(in); k = readInt(in); dmin = readInt(in);
  X = N + E;
  if (N < 1 || N > 1000 || E < 1 || k < 3 || k > 8 || dmin < 0 || k * E >= X) reject("bad parameters");
  weights.assign(std::max(0, readInt(in)), Weight());
  for (Weight& w : weights) {
    w.Q = readInt(in); w.theta = readInt(in);
    if (w.Q < 1 || w.theta < E || w.theta > N) reject("bad weight");
    w.v.assign(N + 1, 0);
    for (int c = w.theta; c <= N; c++) w.v[c] = readInt(in);
  }
  boxes.assign(std::max(0, readInt(in)), Box());
  for (Box& b : boxes) {
    b.d0 = readInt(in); b.d1 = readInt(in);
    b.l.resize(k); b.u.resize(k);
    for (int& a : b.l) a = readInt(in);
    for (int& a : b.u) a = readInt(in);
    b.w = readInt(in);
    if (b.w < 0 || b.w >= (int)weights.size() || b.d0 < 0 || b.d0 >= b.d1) reject("bad box");
    const int theta = weights[b.w].theta;
    if (theta > E + b.d0) reject("the threshold of a weight is too large for its box");
    for (int i = 0; i < k; i++)
      if (b.l[i] < theta || b.l[i] > N || b.u[i] <= b.l[i]) reject("bad box");
  }
  std::string extra;
  if (in >> extra) reject("extra text at the end");
}

// (W) The values are nonnegative and nondecreasing, and no bin has weight above 1.
// best[s] = largest total value of cells theta..N with sum s, or -1 if there are none.
void checkWeight(const Weight& w) {
  if (w.v[w.theta] < 0) reject("negative weight");
  for (int c = w.theta; c < N; c++)
    if (w.v[c] > w.v[c + 1]) reject("weight is not monotone");
  // If theta = E, the cell E is open: a job there is larger than E, so the sum of the cells is at most N-1.
  const bool open = w.theta == E;
  std::vector<ll> best(N + 1, -1);
  best[0] = 0;
  for (int s = 1; s <= N; s++)
    for (int c = w.theta + (open ? 1 : 0); c <= s; c++)
      if (best[s - c] >= 0) best[s] = std::max(best[s], best[s - c] + w.v[c]);
  for (int s = 0; s <= N; s++)
    if (best[s] > w.Q) reject("a bin has weight above 1");
  if (!open) return;
  for (int s = E; s <= N - 1; s++)
    if (best[s - E] >= 0) best[s] = std::max(best[s], best[s - E] + w.v[E]);
  for (int s = 0; s <= N - 1; s++)
    if (best[s] > w.Q) reject("a bin has weight above 1");
}

// (B1) Every integer vector f that can occur for d in [g, g+1] lies in a box.
ll covered = 0;
void cover(int g, Ints& f, int sum) {
  const int left = k - (int)f.size();
  if (left == 0) {
    if (sum <= X - k) return;
    if (g == 0 && sum == X && f.back() == E) return;          // all sizes are integers, but every size is above E
    covered++;
    for (const Box& b : boxes) {
      bool in = b.d0 <= g && g + 1 <= b.d1;
      for (int i = 0; i < k && in; i++) in = b.l[i] <= f[i] && f[i] < b.u[i];
      if (in) return;
    }
    reject("a list of k jobs is not covered");
  }
  for (int a = E + g; a <= (f.empty() ? N : f.back()) && sum + a + (left - 1) * (E + g) <= X; a++) {
    f.push_back(a);
    cover(g, f, sum + a);
    f.pop_back();
  }
}

// (B3) Every multiset T of cells with weight below 1 and small enough load has a split that breaks domination.
struct LightMachines {
  const Weight& w;
  std::vector<std::pair<int, int>> lo;                         // the pairs (Lo(U), Lo(U'))
  ll count = 0;
  void go(int smallest, int sum, int upper, ll value, const Sums& sums) {
    count++;                                                   // sums = sums of c+1 over all subsets of T
    bool found = false;
    for (const auto& p : lo) {
      for (int a = std::max(0, upper - p.second); a <= p.first && a <= upper && !found; a++) found = sums[a];
      if (found) break;
    }
    if (!found) reject("a light machine is not excluded");
    for (int c = smallest; c <= N && (ll)(k - 1) * (sum + c) < (ll)k * N && value + w.v[c] < w.Q; c++) {
      if (upper + c + 1 >= MAXSUM) reject("MAXSUM is too small");
      go(c, sum + c, upper + c + 1, value + w.v[c], sums | (sums << (c + 1)));
    }
  }
};

ll checkBox(const Box& b) {
  const Weight& w = weights[b.w];
  ll peak = 0;
  for (int a : b.l) peak += w.v[a];
  if (peak <= w.Q) reject("the busiest machine is not heavy");  // (B2)
  LightMachines t{w, {}};
  const int all = (1 << k) - 1;
  Ints lo(all + 1, 0);
  for (int U = 1; U < all; U++) {
    int inside = 0, outside = 0;
    for (int i = 0; i < k; i++) (U >> i & 1 ? inside += b.l[i] : outside += b.u[i]);
    lo[U] = std::max(inside, X - outside);
  }
  for (int U = 1; U < all; U++) t.lo.push_back({lo[U], lo[all ^ U]});
  std::sort(t.lo.begin(), t.lo.end());
  t.lo.erase(std::unique(t.lo.begin(), t.lo.end()), t.lo.end());
  Sums none;
  none[0] = true;
  t.go(w.theta, 0, 0, 0, none);
  return t.count;
}

int main(int argc, char** argv) {
  if (argc < 2) { std::puts("usage: check_peaks certificate.txt ..."); return 2; }
  for (int i = 1; i < argc; i++) {
    file = argv[i];
    readCertificate();
    for (const Weight& w : weights) checkWeight(w);
    covered = 0;
    for (int g = dmin; k * (E + g) < X; g++) { Ints f; cover(g, f, 0); }
    ll light = 0;
    for (const Box& b : boxes) light += checkBox(b);
    std::printf("%s: ACCEPTED (%zu weights, %zu boxes, %lld vectors covered, %lld light machines excluded)\n",
                file.c_str(), weights.size(), boxes.size(), covered, light);
    std::printf("    Busiest machine with exactly %d jobs", k);
    if (dmin > 0) std::printf(" and some load at most %d/%d of the best makespan", N - dmin, N);
    std::printf(": X <= %d/%d of the best makespan.\n", X, N);
    std::fflush(stdout);
  }
  std::puts("All certificates accepted.");
  return 0;
}
