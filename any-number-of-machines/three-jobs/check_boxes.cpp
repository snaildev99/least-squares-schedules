// Exact checker for the certificates of Theorems T1, T2 and T3 in THREE_JOBS.md.
// Integers only. The format and the reason why these checks suffice are in sections 3 to 5 of THREE_JOBS.md.
//
//   g++ -O2 -std=c++17 -o check_boxes check_boxes.cpp && gzip -dc boxes_*.txt.gz | ./check_boxes
//
// Options: ./check_boxes i n   checks only every n-th region, starting with region number i (0 <= i < n).
//          ./check_boxes i n s gives up on a region after s seconds (and then rejects it).
//
// Certificate (whitespace separated integers), one or more blocks of this form:
//   N X0 XMAX r
//   then r regions:  p2lo p2hi p3lo p3hi dlo dhi W0 n K   c_0 c_1 ... c_n
//                    then K weights:  Q v_1 ... v_n
//
// The unit of size is 1/N of the best makespan. Regions are closed boxes for (p2, p3, d).
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <utility>
#include <vector>

typedef long long Int;
const Int N = 3840;       // best makespan
const Int XMAX = 4704;    // 49/40 of N: no load is larger (Theorem P of PEAKS.md)
Int X0;                   // the bound that is to be proved

struct Interval { Int lo, hi; };
Interval operator+(Interval a, Interval b) { return {a.lo + b.lo, a.hi + b.hi}; }
Interval operator-(Interval a, Interval b) { return {a.lo - b.hi, a.hi - b.lo}; }

struct Weight { Int Q; std::vector<Int> v; };                  // weight v[c]/Q on the cell [cut[c], cut[c+1])
struct Region {
  Int X0;
  Interval p2, p3, d;
  Int W0;
  std::vector<Int> cut;
  std::vector<Weight> w;
};
Region R;                                                      // the region that is being checked
std::vector<Int> peakWeight;                                   // peakWeight[j]: lower bound for Q * (weight of P')

std::chrono::steady_clock::time_point started;
double secondsAllowed = 1e9;
double seconds() {
  return std::chrono::duration<double>(std::chrono::steady_clock::now() - started).count();
}

// ------------------------------------------------------------------------------------------------- rows
// A box of rows: job i lies in [lo[i], hi[i]), the jobs are in nonincreasing order.
// isT0: this row is the chosen machine T0 of least load N - d. Otherwise it is a different machine.
const int MAXJOBS = 15;
struct Row { int n = 0; bool isT0 = false; Int lo[MAXJOBS], hi[MAXJOBS]; };

Int weightOf(int j, Int size) {
  return R.w[j].v[std::upper_bound(R.cut.begin(), R.cut.end(), size) - R.cut.begin() - 1];
}
Int lowestWeight(int j, const Row& r) {
  Int s = 0;
  for (int i = 0; i < r.n; i++) s += weightOf(j, r.lo[i]);
  return s;
}

// Makes the box smaller with the known facts about a row: the order of the jobs and the possible loads.
// Returns false if no row is left, or if in every row of the box two jobs have total size below W0.
bool shrink(Row& r) {
  const Int least = N - R.d.hi, most = r.isT0 ? N - R.d.lo : XMAX;
  for (int round = 0; round < 4; round++) {
    Int lo = 0, hi = 0;
    for (int i = 0; i < r.n; i++) { lo += r.lo[i]; hi += r.hi[i]; }
    if (hi < least || lo > most) return false;
    bool changed = false;
    for (int i = 0; i < r.n; i++) {
      Int a = std::max(r.lo[i], least - (hi - r.hi[i]));
      Int b = std::min(r.hi[i], most - (lo - r.lo[i]) + 1);
      if (i > 0) b = std::min(b, r.hi[i - 1]);
      if (i + 1 < r.n) a = std::max(a, r.lo[i + 1]);
      if (a >= b) return false;
      if (a > r.lo[i] || b < r.hi[i]) {
        lo += a - r.lo[i]; hi += b - r.hi[i];
        r.lo[i] = a; r.hi[i] = b;
        changed = true;
      }
    }
    if (!changed) break;
  }
  return r.n < 2 || r.hi[r.n - 1] + r.hi[r.n - 2] > R.W0;
}

int widestJob(const Row& r) {
  int k = 0;
  for (int i = 1; i < r.n; i++) if (r.hi[i] - r.lo[i] > r.hi[k] - r.lo[k]) k = i;
  return k;
}
Int width(const Row& r) { int k = widestJob(r); return r.hi[k] - r.lo[k]; }
std::pair<Row, Row> halves(const Row& r) {
  const int k = widestJob(r);
  const Int middle = (r.lo[k] + r.hi[k]) / 2;
  std::pair<Row, Row> h(r, r);
  h.first.hi[k] = middle; h.second.lo[k] = middle;
  return h;
}

// The total size of a set of jobs of P'. Bit 0 is p1, bit 1 is p2, bit 2 is p3.
Interval peakPart(int set) {
  const Interval all{X0, X0}, none{0, 0};
  switch (set) {
    case 0: return none;
    case 1: return all - (R.p2 + R.p3);
    case 2: return R.p2;
    case 3: return all - R.p3;
    case 4: return R.p3;
    case 5: return all - R.p2;
    case 6: return R.p2 + R.p3;
    default: return all;
  }
}

// (D) Domination: true if for every row of the box some split of its large jobs has both parts smaller than
// the two parts of a split of P'. Every job that can be as large as D0 + d is counted as large.
bool breaksDomination(const Row& r) {
  const Int threshold = X0 - N + R.d.lo;
  std::vector<Int> large;
  Int total = 0;
  for (int i = 0; i < r.n; i++) if (r.hi[i] > threshold) { large.push_back(r.hi[i]); total += r.hi[i]; }
  for (int set = 0; set < (1 << large.size()); set++) {
    Int part = 0;
    for (size_t i = 0; i < large.size(); i++) if (set >> i & 1) part += large[i];
    for (int U = 1; U < 7; U++)
      if (part <= peakPart(U).lo && total - part <= peakPart(7 ^ U).lo) return true;
  }
  return false;
}

// -------------------------------------------------------------------------------------------- exchanges
// A group consists of P', one or two rows and, if none of these rows is T0, also T0 as a machine that only
// receives jobs. Machine 0 is P', machines 1 and 2 are the rows, the last machine is T0.
// Jobs 0, 1, 2 are p1, p2, p3. The others are the jobs of the rows.
const int MAXGROUP = 3 + 2 * MAXJOBS;
typedef std::array<signed char, MAXGROUP> Plan;                // the new machine of every job
struct Group {
  int rows = 0, machines = 0, n = 3;
  bool extra = true;                                           // T0 is an extra machine
  Interval job[MAXGROUP];
  int home[MAXGROUP];
  Group(const Row& a, const Row* b) {
    home[0] = home[1] = home[2] = 0;
    for (const Row* r : {&a, b}) {
      if (!r) continue;
      rows++;
      if (r->isT0) extra = false;
      for (int i = 0; i < r->n; i++) { job[n] = {r->lo[i], r->hi[i]}; home[n++] = rows; }
    }
    machines = 1 + rows + (extra ? 1 : 0);
  }
};

// Sorts four or fewer numbers.
template <class T, class Less> void sortFew(T* a, int n, Less less) {
  for (int i = 1; i < n; i++) for (int k = i; k > 0 && less(a[k], a[k - 1]); k--) std::swap(a[k], a[k - 1]);
}

const Int NEVER = 1LL << 60;
Int lastBound;                                                 // used by the search only

// (E) True only if the plan is a cheaper rearrangement for all sizes in the boxes, and every machine that
// receives a job of P' ends with load at most X0.
bool improves(const Group& g, const Plan& plan) {
  lastBound = NEVER;
  const Interval none{0, 0};
  Interval in[4], out[4], stay[4];
  int fromPeak[4] = {0, 0, 0, 0};
  for (int m = 0; m < 4; m++) in[m] = out[m] = stay[m] = none;
  for (int i = 0; i < 3; i++) fromPeak[(int)plan[i]] |= 1 << i;
  for (int i = 3; i < g.n; i++) {
    const int to = plan[i], from = g.home[i];
    if (to == from) stay[to] = stay[to] + g.job[i];
    else { in[to] = in[to] + g.job[i]; out[from] = out[from] + g.job[i]; }
  }
  Interval change[4], sum[4];                                  // new load minus old load, new load plus old load
  for (int m = 0; m < g.machines; m++) {
    Interval kept = stay[m];
    if (m == 0) {
      change[0] = in[0] - peakPart(7 ^ fromPeak[0]);
      sum[0] = Interval{2 * X0, 2 * X0} + change[0];
      if (fromPeak[0] && change[0].hi > 0) return false;
      continue;
    }
    in[m] = in[m] + peakPart(fromPeak[m]);
    if (g.extra && m == g.machines - 1) kept = {N - R.d.hi, N - R.d.lo};
    change[m] = in[m] - out[m];
    sum[m] = kept + kept + in[m] + out[m];
    if (fromPeak[m] && kept.hi + in[m].hi > X0) return false;
  }

  // First bound. The changes add up to 0, so the cost changes by the sum of change * (sum - c), for every c.
  for (Int c : {2 * N, 2 * N + N / 20, 2 * N + N / 10, 2 * N + N * 3 / 20, 2 * N + N * 11 / 50}) {
    Int total = 0;
    for (int m = 0; m < g.machines; m++) {
      const Interval a = change[m], b{sum[m].lo - c, sum[m].hi - c};
      total += std::max(std::max(a.lo * b.lo, a.lo * b.hi), std::max(a.hi * b.lo, a.hi * b.hi));
    }
    if (total < 0) return true;
  }

  // Second bound: the value at the centre of the box, plus bounds for the linear and the quadratic part.
  // All lengths are doubled, so that the centre is an integer. All squares are therefore 4 times as large.
  Int now[4] = {0, 0, 0, 0}, old[4] = {0, 0, 0, 0}, spread[4] = {0, 0, 0, 0};
  const Int c2 = R.p2.lo + R.p2.hi, c3 = R.p3.lo + R.p3.hi, w2 = R.p2.hi - R.p2.lo, w3 = R.p3.hi - R.p3.lo;
  old[0] = 2 * X0;
  now[(int)plan[0]] += 2 * X0 - c2 - c3;
  now[(int)plan[1]] += c2;
  now[(int)plan[2]] += c3;
  for (int i = 3; i < g.n; i++) {
    now[(int)plan[i]] += g.job[i].lo + g.job[i].hi;
    old[g.home[i]] += g.job[i].lo + g.job[i].hi;
    spread[(int)plan[i]] += g.job[i].hi - g.job[i].lo;
  }
  const int t0 = g.machines - 1;
  if (g.extra) {
    old[t0] = 2 * N - R.d.lo - R.d.hi;
    now[t0] += old[t0];
    spread[t0] += R.d.hi - R.d.lo;
  }
  if (plan[1] != plan[0]) { spread[(int)plan[1]] += w2; spread[(int)plan[0]] += w2; }
  if (plan[2] != plan[0]) { spread[(int)plan[2]] += w3; spread[(int)plan[0]] += w3; }
  Int centre = 0, linear = 0, quadratic = 0;
  for (int m = 0; m < g.machines; m++) {
    centre += now[m] * now[m] - old[m] * old[m];
    quadratic += spread[m] * spread[m];
  }
  for (int i = 3; i < g.n; i++)
    linear += (g.job[i].hi - g.job[i].lo) * std::llabs(now[(int)plan[i]] - old[g.home[i]]);
  linear += w2 * std::llabs(now[(int)plan[1]] - now[(int)plan[0]]);
  linear += w3 * std::llabs(now[(int)plan[2]] - now[(int)plan[0]]);
  if (g.extra) linear += (R.d.hi - R.d.lo) * std::llabs(now[t0] - old[t0]);
  lastBound = centre + 2 * linear + quadratic;
  return lastBound < 0;
}

// The search for a good plan. It does not have to be trusted: every plan is tested by improves().
// Plans that worked are tried again first. They are kept by the numbers of jobs of the rows.
std::vector<Plan> knownPlans[MAXJOBS + 1][MAXJOBS + 1][2];

struct PlanSearch {
  const Group& g;
  int order[MAXGROUP];
  Int size[MAXGROUP], rest[MAXGROUP + 1], load[4] = {0, 0, 0, 0}, oldCost = 0, limit = 0;
  Plan plan;
  long steps = 0;
  bool found = false;
  std::vector<std::pair<Int, Plan>> best;                      // the cheapest plans at the centre of the box

  explicit PlanSearch(const Group& group) : g(group) {
    size[1] = R.p2.lo + R.p2.hi; size[2] = R.p3.lo + R.p3.hi; size[0] = 2 * X0 - size[1] - size[2];
    Int old[4] = {2 * X0, 0, 0, 0};
    for (int i = 3; i < g.n; i++) { size[i] = g.job[i].lo + g.job[i].hi; old[g.home[i]] += size[i]; }
    if (g.extra) old[g.machines - 1] = load[g.machines - 1] = 2 * N - R.d.lo - R.d.hi;
    for (int m = 0; m < g.machines; m++) oldCost += old[m] * old[m];
    for (int i = 0; i < g.n; i++) order[i] = i;
    std::sort(order, order + g.n, [&](int a, int b) { return size[a] != size[b] ? size[a] > size[b] : a < b; });
    rest[g.n] = 0;
    for (int i = g.n - 1; i >= 0; i--) rest[i] = rest[i + 1] + size[order[i]];
    plan.fill(0);
  }

  // Lower bound for the cost: spread the remaining jobs like a liquid.
  double liquid(int k) const {
    Int l[4] = {load[0], load[1], load[2], load[3]};
    sortFew(l, g.machines, [](Int a, Int b) { return a < b; });
    double sum = (double)rest[k], cost = -(double)oldCost;
    int m = 0;
    for (; m < g.machines; m++) {
      sum += l[m];
      if (m + 1 == g.machines || sum <= (double)l[m + 1] * (m + 1)) { cost += sum * sum / (m + 1); m++; break; }
    }
    for (; m < g.machines; m++) cost += (double)l[m] * l[m];
    return cost;
  }

  void place(int k) {
    if (found || ++steps > 60000) return;
    if (k == g.n) {
      Int cost = -oldCost;
      for (int m = 0; m < g.machines; m++) cost += load[m] * load[m];
      if (cost >= limit) return;
      if (improves(g, plan)) { found = true; return; }
      if (lastBound == NEVER) return;
      best.push_back({cost, plan});
      std::sort(best.begin(), best.end(), [](const auto& a, const auto& b) { return a.first < b.first; });
      if (best.size() > 12) best.pop_back();
      if (best.size() == 12) limit = best.back().first;
      return;
    }
    if (liquid(k) >= limit) return;
    const int j = order[k];
    int to[4] = {0, 1, 2, 3};
    sortFew(to, g.machines, [&](int a, int b) { return load[a] < load[b]; });
    bool emptyTried = false;
    for (int q = 0; q < g.machines; q++) {
      const int m = to[q];
      if (load[m] == 0) { if (emptyTried) continue; emptyTried = true; }
      if (load[m] + size[j] > 2 * XMAX + N / 8 || (j < 3 && load[m] + size[j] > 2 * X0)) continue;
      load[m] += size[j]; plan[j] = m;
      place(k + 1);
      if (found) return;
      load[m] -= size[j];
    }
  }

  // All exchanges between P' and a single row, possibly with one job of the row sent to T0.
  bool singleRow() {
    const int jobs = g.n - 3;
    if (g.rows != 1 || jobs > 8) return false;
    for (int a = 0; a < 8; a++)
      for (int b = 0; b < (1 << jobs); b++)
        for (int e = -1; e < (g.extra ? jobs : 0); e++) {
          if (!a && !b && e < 0) continue;
          for (int i = 0; i < 3; i++) plan[i] = a >> i & 1;
          for (int i = 0; i < jobs; i++) plan[3 + i] = b >> i & 1 ? 0 : 1;
          if (e >= 0) plan[3 + e] = g.machines - 1;
          if (improves(g, plan)) return true;
          if (lastBound < NEVER && best.size() < 60) best.push_back({0, plan});
        }
    return false;
  }

  // Start from the best plan so far and lower the bound by moving one job or exchanging two jobs.
  bool descend() {
    Int lowest = NEVER;
    Plan current = plan;
    for (const auto& b : best) {
      if (improves(g, b.second)) { plan = b.second; return true; }
      if (lastBound < lowest) { lowest = lastBound; current = b.second; }
    }
    while (lowest < NEVER) {
      Plan next = current;
      Int value = lowest;
      auto attempt = [&](const Plan& z) {
        if (improves(g, z)) { plan = z; return true; }
        if (lastBound < value) { value = lastBound; next = z; }
        return false;
      };
      for (int i = 0; i < g.n; i++)
        for (int m = 0; m < g.machines; m++) {
          if (m == current[i]) continue;
          Plan z = current; z[i] = m;
          if (attempt(z)) return true;
        }
      for (int i = 0; i < g.n; i++)
        for (int k = 0; k < i; k++) {
          if (current[i] == current[k]) continue;
          Plan z = current; std::swap(z[i], z[k]);
          if (attempt(z)) return true;
        }
      if (value >= lowest) break;
      lowest = value; current = next;
    }
    return false;
  }

  bool run() { place(0); return found || singleRow() || descend(); }
};

// True only if one fixed plan improves the group {P', a, b} (b may be missing) for all sizes in the boxes.
bool exchangeable(const Row& a, const Row* b, bool search) {
  const Group g(a, b);
  auto& known = knownPlans[a.n][b ? b->n : 0][g.extra];
  for (size_t i = 0; i < known.size(); i++)
    if (improves(g, known[i])) { std::swap(known[i], known[i / 2]); return true; }
  if (!search) return false;
  PlanSearch s(g);
  if (!s.run()) return false;
  known.insert(known.begin(), s.plan);
  if (known.size() > 40) known.pop_back();
  return true;
}

// -------------------------------------------------------------------------------------- impossible rows
// light[j] holds all boxes of rows of weight below 1 for weight number j, cut in halves when needed.
struct Node { Row row; enum { UNKNOWN, IMPOSSIBLE, POSSIBLE } state = UNKNOWN; int halves = -1; };
struct LightRows { std::vector<Node> node; std::vector<int> roots; };
std::vector<LightRows> light;
long budget;                                                   // limits one attempt, see excludedBy()

bool impossible(const Row& r, int weights);

// True only if for every row a of the box and every row b of the node (b is another machine) one of these
// holds: a or b does not exist, or the group {P', a, b} can be improved.
bool allPairsImprove(Row a, int j, int id) {
  if (--budget < 0) return false;
  if (light[j].node[id].state == Node::UNKNOWN) {
    Row b = light[j].node[id].row;
    const long saved = budget;
    const bool gone = !shrink(b) || impossible(b, j);
    budget = saved;
    light[j].node[id].row = b;
    light[j].node[id].state = gone ? Node::IMPOSSIBLE : Node::POSSIBLE;
  }
  if (light[j].node[id].state == Node::IMPOSSIBLE) return true;
  if (!shrink(a)) return true;
  const Row b = light[j].node[id].row;
  if (a.isT0 && b.isT0) return true;                           // T0 is only one machine
  const Int wa = width(a), wb = width(b);
  if (exchangeable(a, &b, std::max(wa, wb) <= 24)) return true;
  if (std::max(wa, wb) <= 1) return false;
  if (wb >= wa) {
    if (light[j].node[id].halves < 0) {
      const auto h = halves(b);
      Node x, y;
      x.row = h.first; y.row = h.second;
      light[j].node[id].halves = (int)light[j].node.size();
      light[j].node.push_back(x);
      light[j].node.push_back(y);
    }
    const int k = light[j].node[id].halves;
    return allPairsImprove(a, j, k) && allPairsImprove(a, j, k + 1);
  }
  const auto h = halves(a);
  return allPairsImprove(h.first, j, id) && allPairsImprove(h.second, j, id);
}

// (K) The rows of the box are excluded by weight number j.
bool excludedBy(const Row& r, int j) {
  if (peakWeight[j] + lowestWeight(j, r) <= 2 * R.w[j].Q) return false;
  auto& roots = light[j].roots;
  for (size_t i = 0; i < roots.size(); i++) {
    budget = 4000;
    if (!allPairsImprove(r, j, roots[i])) { std::swap(roots[i], roots[0]); return false; }
  }
  return true;
}

// True only if no row of the box is a machine of x. Only the weights 0, ..., weights-1 are used.
bool impossible(const Row& r, int weights) {
  if (breaksDomination(r) || exchangeable(r, nullptr, true)) return true;
  for (int j = 0; j < weights; j++) if (excludedBy(r, j)) return true;
  return false;
}

bool impossibleAfterCuts(Row r, int weights) {
  if (seconds() > secondsAllowed) return false;
  if (!shrink(r) || impossible(r, weights)) return true;
  if (width(r) <= 1) return false;
  const auto h = halves(r);
  return impossibleAfterCuts(h.first, weights) && impossibleAfterCuts(h.second, weights);
}

// Lists boxes that contain every row of weight below 1 for weight number j in which any two jobs have total
// size at least W0. Rows that break domination because all their jobs in the last level are small are left out.
struct LightRowList {
  struct Level { Int lo, hi, v; };                             // neighbouring cells of equal weight
  std::vector<Level> level;                                    // the heaviest level first
  Int Q;
  std::vector<Row> rows;
  LightRowList(int j) : Q(R.w[j].Q) {
    const auto& v = R.w[j].v;
    for (int c = (int)v.size() - 1; c >= 0; c--) {
      if (!level.empty() && level.back().v == v[c]) level.back().lo = R.cut[c];
      else level.push_back({R.cut[c], R.cut[c + 1], v[c]});
    }
  }
  // zeros: the number of jobs in the last level, which has weight 0 and begins at size 0
  bool list(size_t from, Row& r, Int weight, Int lo, Int hi, int zeros) {
    if (r.n && hi >= N - R.d.hi)
      for (bool t0 : {false, true}) { Row copy = r; copy.isT0 = t0; rows.push_back(copy); }
    for (size_t l = from; l < level.size(); l++) {
      const Level& e = level[l];
      const bool last = l + 1 == level.size();
      if (weight + e.v >= Q || lo + e.lo > XMAX) continue;
      if (last && zeros >= 1 && 2 * lo + (zeros + 1) * R.W0 > 2 * XMAX) continue;
      if (last && zeros == 0 && e.hi <= X0 - N + R.d.lo && (r.n == 0 || breaksDomination(r))) continue;
      if (r.n == MAXJOBS) return false;
      r.lo[r.n] = e.lo; r.hi[r.n] = e.hi; r.n++;
      const bool ok = list(l, r, weight + e.v, lo + e.lo, hi + e.hi, zeros + last);
      r.n--;
      if (!ok) return false;
    }
    return true;
  }
};

// ---------------------------------------------------------------------------------------------- regions
const char* reason;
bool no(const char* why) { reason = why; return false; }

// (R1) and (R2): the form of a region and of its weights.
bool wellFormed() {
  const int cells = (int)R.cut.size() - 1;
  if (R.p2.lo < 0 || R.p3.lo < 0 || R.d.lo < 0) return no("negative bound");
  if (R.p2.lo >= R.p2.hi || R.p3.lo >= R.p3.hi || R.d.lo >= R.d.hi) return no("empty region");
  if (R.p2.hi > N || R.p3.hi > N || R.d.hi >= N || R.p2.hi + R.p3.hi >= X0) return no("region too large");
  if (X0 - R.p2.hi - R.p3.hi > N) return no("p1 is above N in the whole region");
  if (R.W0 < 1 || R.W0 > X0 - N + R.d.lo) return no("bad W0");
  if (R.cut[0] != 0 || R.cut[cells] != N + 1) return no("bad cells");
  for (int c = 0; c < cells; c++) if (R.cut[c] >= R.cut[c + 1]) return no("bad cells");
  peakWeight.clear();
  for (size_t j = 0; j < R.w.size(); j++) {
    const Weight& w = R.w[j];
    if (w.Q < 1 || w.Q > 1000000000000 || w.v[0] != 0) return no("bad weight");
    for (int c = 0; c < cells; c++) {
      if (w.v[c] < 0 || w.v[c] > w.Q || (c && w.v[c] < w.v[c - 1])) return no("weight is not monotone");
      if (R.cut[c] < R.W0 && w.v[c] != 0) return no("positive weight below W0");
    }
    // most[s]: the largest weight of a list of cells whose lower ends have sum at most s
    std::vector<Int> most(N + 1, 0);
    for (Int s = 1; s <= N; s++) {
      most[s] = most[s - 1];
      for (int c = 1; c < cells && R.cut[c] <= s; c++) most[s] = std::max(most[s], most[s - R.cut[c]] + w.v[c]);
    }
    if (most[N] > w.Q) return no("a bin has weight above 1");
    const int k = (int)j;
    peakWeight.push_back(weightOf(k, X0 - R.p2.hi - R.p3.hi) + weightOf(k, R.p2.lo) + weightOf(k, R.p3.lo));
    if (peakWeight[j] <= w.Q) return no("the busiest machine is not heavy");
  }
  return true;
}

bool checkRegion() {
  started = std::chrono::steady_clock::now();
  X0 = R.X0;
  if (!wellFormed()) return false;
  for (auto& a : knownPlans) for (auto& b : a) for (auto& c : b) c.clear();
  const int last = (int)R.w.size() - 1;
  light.assign(last + 1, LightRows());
  for (int j = 0; j <= last; j++) {
    LightRowList l(j);
    Row none;
    if (!l.list(0, none, 0, 0, 0, 0)) return no("a light row has too many jobs");
    if (j == last) {
      for (const Row& r : l.rows)
        if (!impossibleAfterCuts(r, last)) return no(seconds() > secondsAllowed ? "time is up" : "a light row is not excluded");
    } else {
      for (const Row& r : l.rows) {
        Node x;
        x.row = r;
        light[j].roots.push_back((int)light[j].node.size());
        light[j].node.push_back(x);
      }
    }
  }
  return true;
}

// --------------------------------------------------------------------------------------------- coverage
// (C) Every (p2, p3, d) in the box with  0 <= d <= p3 - D0,  p3 <= p2 <= p1  and  p1 <= N,  p1 = bound - p2 - p3,
// lies in one of the regions for this bound.
struct Coverage {
  const std::vector<Region>& regions;
  Int bound, holes = 0;
  typedef std::array<Interval, 3> Box;                         // p2, p3, d

  // True only if no interior point of the box satisfies all conditions.
  bool outside(Box q) const {
    const Int D0 = bound - N;
    Interval &p2 = q[0], &p3 = q[1], &d = q[2];
    for (int round = 0; round < 6; round++) {
      p3.lo = std::max({p3.lo, D0 + d.lo, bound - N - p2.hi});
      d.hi = std::min(d.hi, p3.hi - D0);
      p2.lo = std::max({p2.lo, p3.lo, bound - N - p3.hi});
      p2.hi = std::min(p2.hi, (bound - p3.lo + 1) / 2);
      p3.hi = std::min({p3.hi, p2.hi, bound - 2 * p2.lo});
      for (const Interval& i : q) if (i.lo >= i.hi) return true;
    }
    return false;
  }
  void go(const Box& q, const std::vector<int>& candidates) {
    if (outside(q)) return;
    std::vector<int> meet;
    for (int i : candidates) {
      const Interval b[3] = {regions[i].p2, regions[i].p3, regions[i].d};
      bool contains = true, apart = false;
      for (int k = 0; k < 3; k++) {
        if (b[k].lo > q[k].lo || b[k].hi < q[k].hi) contains = false;
        if (b[k].lo >= q[k].hi || b[k].hi <= q[k].lo) apart = true;
      }
      if (contains) return;
      if (!apart) meet.push_back(i);
    }
    int k = 0;
    for (int j = 1; j < 3; j++) if (q[j].hi - q[j].lo > q[k].hi - q[k].lo) k = j;
    if (meet.empty() || q[k].hi - q[k].lo <= 1) { holes++; return; }
    const Int middle = (q[k].lo + q[k].hi) / 2;
    Box a = q, b = q;
    a[k].hi = middle; b[k].lo = middle;
    go(a, meet); go(b, meet);
  }
  bool complete(const Box& q) {
    std::vector<int> all;
    for (size_t i = 0; i < regions.size(); i++) if (regions[i].X0 == bound) all.push_back((int)i);
    go(q, all);
    return holes == 0;
  }
};

bool covers(const std::vector<Region>& regions, Int bound, Interval p2, Interval p3, Int dmin) {
  Coverage c{regions, bound};
  return c.complete({p2, p3, Interval{dmin, N}});
}

Int readInt() {
  Int a;
  if (!(std::cin >> a)) { std::puts("REJECTED: cannot read the certificate"); std::exit(1); }
  return a;
}

int main(int argc, char** argv) {
  const int part = argc > 2 ? std::atoi(argv[1]) : 0, parts = argc > 2 ? std::atoi(argv[2]) : 1;
  if (argc > 3) secondsAllowed = std::atof(argv[3]);
  if (parts < 1 || part < 0 || part >= parts) { std::puts("usage: check_boxes [i n [seconds]]  with 0 <= i < n"); return 2; }
  std::vector<Region> regions;
  for (Int first; std::cin >> first;) {
    const Int bound = readInt(), xmax = readInt(), count = readInt();
    if (first != N || xmax != XMAX || bound <= N || bound >= XMAX || count < 0) { std::puts("REJECTED: bad header"); return 1; }
    for (Int i = 0; i < count; i++) {
      Region z;
      z.X0 = bound;
      for (Interval* q : {&z.p2, &z.p3, &z.d}) { q->lo = readInt(); q->hi = readInt(); }
      z.W0 = readInt();
      const Int cells = readInt(), K = readInt();
      if (cells < 1 || cells > N + 1 || K < 1 || K > 100) { std::puts("REJECTED: bad region"); return 1; }
      z.cut.resize(cells + 1);
      for (Int& a : z.cut) a = readInt();
      z.w.resize(K);
      for (Weight& w : z.w) { w.Q = readInt(); w.v.resize(cells); for (Int& a : w.v) a = readInt(); }
      regions.push_back(z);
    }
  }
  if (!std::cin.eof()) { std::puts("REJECTED: the certificate contains something else than integers"); return 1; }

  int accepted = 0, rejected = 0;
  for (size_t i = part; i < regions.size(); i += parts) {
    R = regions[i];
    const bool ok = checkRegion();
    (ok ? accepted : rejected)++;
    if (!ok || seconds() > 10)
      std::printf("region %zu, p2 %lld-%lld, p3 %lld-%lld, d %lld-%lld, %zu weights: %s%s, %.0f s\n", i, R.p2.lo, R.p2.hi,
                  R.p3.lo, R.p3.hi, R.d.lo, R.d.hi, R.w.size(), ok ? "accepted" : "REJECTED, ", ok ? "" : reason, seconds());
    std::fflush(stdout);
  }
  std::printf("Regions checked: %d accepted, %d rejected, out of %zu.\n", accepted, rejected, regions.size());
  if (rejected) return 1;

  const Interval all{0, N};
  const bool t1 = covers(regions, 4616, all, all, 0), t2 = covers(regions, 4480, all, all, 220);
  const bool t3 = covers(regions, 4480, {1440, 1568}, {768, 1088}, 0) && covers(regions, 4480, {1440, 1600}, {800, 1088}, 0);
  if (parts > 1) std::printf("This was part %d of the parts 0 to %d. A theorem is proved only if all parts are accepted.\n", part, parts - 1);
  const char* yes = parts > 1 ? "the regions cover all cases" : "the regions cover all cases, PROVED";
  const char* not_ = "the regions do NOT cover all cases";
  std::printf("Theorem T1 (X <= 4616/3840 = 577/480): %s\n", t1 ? yes : not_);
  std::printf("Theorem T2 (X <= 7/6 if some load is at most 3620/3840 = 181/192): %s\n", t2 ? yes : not_);
  std::printf("Theorem T3 (X <= 7/6 in the two rectangles): %s\n", t3 ? yes : not_);
  return t1 && t2 && t3 ? 0 : 1;
}
