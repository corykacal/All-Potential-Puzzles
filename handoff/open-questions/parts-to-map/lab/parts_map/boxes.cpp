// The exact puzzle map for loose parts made of axis-parallel boxes of any sizes.
//
// All loose parts may slide at once, in any direction. They never turn. Nothing is sampled. All numbers are integers.
//
//   g++ -O2 -std=c++17 -o boxes boxes.cpp
//   ./boxes PROBLEM [options]        PROBLEM is the plain text that boxes.py writes
//
// Method.
// 1. For two parts i, j the forbidden shifts u = t_j - t_i are a union of open boxes, one for every pair of their boxes.
//    The closed rest is covered by a few closed boxes, the CELLS. Flat cells are kept, so a slot without play is not lost.
// 2. A ROOM picks cells for some pairs so that all other pairs are then apart by themselves. Along each axis it is a
//    system of inequalities t_j - t_i <= c, kept as a closed shortest-path matrix. So a room is a convex set of legal positions.
// 3. All rooms are the leaves of one decision tree. At a node take the system A of the choices made so far. If the range of
//    shifts of every pair is free, the node is a room. Otherwise branch over the cells of one pair. Every
//    legal position lies in some room.
// 4. Two rooms are neighbours if they share a point. For a given room R the tree is walked with R, and a branch is left as soon
//    as its system and R have no common point. This finds all neighbours of R exactly. So the search reaches exactly the
//    positions that continuous motion reaches.
//    Flipping one pair at a time and dropping rooms that lie in known rooms would not be correct: two pairs may have to
//    change their cells at the same moment, and every half-changed room is then a thin part of the old one.
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
typedef long long i64;
typedef array<i64, 3> Vec;
static const i64 INF = 1LL << 60, BIG = 1LL << 59;
[[noreturn]] static void fail(const string& s) { fprintf(stderr, "boxes: %s\n", s.c_str()); exit(2); }
static inline i64 clampInf(i64 x) { return x >= BIG ? INF : x; }

struct Box { Vec lo, hi; };

// ---------------------------------------------------------------- problem

struct Window { int part, axis; i64 lo, hi; };
struct Problem {
  vector<int> axes; bool fr[3] = {false, false, false};
  vector<string> name; vector<vector<Box>> box; vector<Vec> start; vector<i64> weight;
  string goal = "none"; vector<int> out; vector<Window> in; bool emptyBase = false;
  int N() const { return (int)name.size(); }
};
static i64 num(const string& s) { if (s == "inf") return INF; if (s == "-inf") return -INF; return stoll(s); }
static Problem readProblem(istream& in) {
  string all, line; while (getline(in, line)) { size_t h = line.find('#'); if (h != string::npos) line.resize(h); all += line + "\n"; }
  istringstream s(all); string w; Problem p; int n;
  auto need = [&](const char* x) { if (!(s >> w) || w != x) fail(string("expected ") + x + " and found " + w); };
  auto val = [&]() { if (!(s >> w)) fail("file ends early"); return num(w); };
  need("boxes-problem"); val(); need("free"); n = (int)val(); for (int i = 0; i < n; i++) { p.axes.push_back((int)val()); p.fr[p.axes.back()] = true; }
  need("parts"); n = (int)val(); p.name.resize(n); p.box.resize(n); p.start.assign(n, Vec{0, 0, 0}); p.weight.assign(n, 1);
  for (int i = 0; i < n; i++) { need("part"); s >> p.name[i]; int m = (int)val(); for (int b = 0; b < m; b++) { Box x; for (int k = 0; k < 3; k++) x.lo[k] = val(); for (int k = 0; k < 3; k++) x.hi[k] = val(); p.box[i].push_back(x); } }
  need("start"); for (int i = 1; i < n; i++) for (int k = 0; k < 3; k++) p.start[i][k] = val();
  need("weights"); for (int i = 0; i < n; i++) p.weight[i] = val();
  need("goal"); s >> p.goal;
  if (p.goal == "out") { int m = (int)val(); for (int i = 0; i < m; i++) p.out.push_back((int)val()); }
  else if (p.goal == "in") { int m = (int)val(); for (int i = 0; i < m; i++) { Window x; x.part = (int)val(); x.axis = (int)val(); x.lo = val(); x.hi = val(); p.in.push_back(x); } }
  return p;
}
// Parts whose faces all lie E/S further inside, with everything multiplied by S.
static Problem scaled(const Problem& p, i64 S, i64 E) {
  Problem q = p;
  for (int i = 0; i < p.N(); i++) {
    q.box[i].clear();
    for (Box b : p.box[i]) { bool ok = true; for (int k = 0; k < 3; k++) { b.lo[k] = b.lo[k] * S + E * p.weight[i]; b.hi[k] = b.hi[k] * S - E * p.weight[i]; ok &= b.lo[k] < b.hi[k]; } if (ok) q.box[i].push_back(b); }
    for (int k = 0; k < 3; k++) q.start[i][k] *= S;
  }
  for (Window& w : q.in) { if (w.lo > -INF) w.lo *= S; if (w.hi < INF) w.hi *= S; }
  return q;
}
// Keep only some parts. ids[0] is held still.
static Problem selection(const Problem& p, const vector<int>& ids) {
  Problem q; q.axes = p.axes; for (int k = 0; k < 3; k++) q.fr[k] = p.fr[k];
  map<int, int> to;
  for (int a : ids) { to[a] = q.N(); q.name.push_back(p.name[a]); q.box.push_back(p.box[a]); q.weight.push_back(p.weight[a]); Vec t; for (int k = 0; k < 3; k++) t[k] = p.start[a][k] - p.start[ids[0]][k]; q.start.push_back(t); }
  q.goal = p.goal; q.emptyBase = p.box[ids[0]].empty();
  for (int g : p.out) if (to.count(g)) q.out.push_back(to[g]);
  for (Window w : p.in) if (to.count(w.part)) { w.part = to[w.part]; q.in.push_back(w); }
  return q;
}

// ---------------------------------------------------------------- systems of inequalities

// D(k,i,j) is the largest value of t_j[k] - t_i[k]. Always closed.
struct Sys {
  int n = 0; vector<i64> d;
  Sys() {}
  Sys(int n, const bool* fr) : n(n), d(3 * n * n, INF) { for (int k = 0; k < 3; k++) for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (i == j || !fr[k]) at(k, i, j) = 0; }
  i64& at(int k, int i, int j) { return d[(k * n + i) * n + j]; }
  i64 at(int k, int i, int j) const { return d[(k * n + i) * n + j]; }
  // Adds t_j - t_i <= w. False if nothing is left.
  bool add(int k, int i, int j, i64 w) {
    if (w >= at(k, i, j)) return true;
    if (at(k, j, i) + w < 0) return false;
    i64* m = &d[k * n * n]; const i64* row = m + j * n; i64 rj[64]; for (int b = 0; b < n; b++) rj[b] = row[b];
    for (int a = 0; a < n; a++) { i64 x = m[a * n + i]; if (x >= BIG) continue; x += w; i64* r = m + a * n; for (int b = 0; b < n; b++) if (rj[b] < BIG && x + rj[b] < r[b]) r[b] = x + rj[b]; }
    return true;
  }
  Box range(int i, int j) const { Box b; for (int k = 0; k < 3; k++) { i64 x = at(k, j, i); b.lo[k] = x >= BIG ? -INF : -x; b.hi[k] = at(k, i, j); } return b; }
  bool addBox(int i, int j, const Box& c, const bool* fr) { for (int k = 0; k < 3; k++) if (fr[k]) { if (c.hi[k] < BIG && !add(k, i, j, c.hi[k])) return false; if (c.lo[k] > -BIG && !add(k, j, i, -c.lo[k])) return false; } return true; }
  bool addPoint(const vector<Vec>& t, const bool* fr) { for (int i = 1; i < n; i++) for (int k = 0; k < 3; k++) if (fr[k]) { if (!add(k, 0, i, t[i][k]) || !add(k, i, 0, -t[i][k])) return false; } return true; }
  bool has(const vector<Vec>& t) const { for (int k = 0; k < 3; k++) for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { i64 c = at(k, i, j); if (c < BIG && t[j][k] - t[i][k] > c) return false; } return true; }
};
static inline bool meets(const Box& a, const Box& b) { for (int k = 0; k < 3; k++) if (a.lo[k] > b.hi[k] || b.lo[k] > a.hi[k]) return false; return true; }
static inline bool inside(const Box& a, const Box& b) { for (int k = 0; k < 3; k++) if (a.lo[k] < b.lo[k] || a.hi[k] > b.hi[k]) return false; return true; }
static inline Box common(Box a, const Box& b) { for (int k = 0; k < 3; k++) { a.lo[k] = max(a.lo[k], b.lo[k]); a.hi[k] = min(a.hi[k], b.hi[k]); } return a; }

// ---------------------------------------------------------------- one pair of parts

struct Wall { Box o; int a, b; };   // open forbidden box of box a of part i and box b of part j
struct Pair {
  int i, j; vector<i64> c[3]; int n[3]; vector<uint8_t> v; vector<int> pre; vector<Box> cells; vector<Wall> walls; Box reach;
  // Exact places along an axis: 2m+1 is the coordinate c[m], 2m is the open gap before it.
  int place(int k, i64 x) const { int m = (int)(lower_bound(c[k].begin(), c[k].end(), x) - c[k].begin()); return m < (int)c[k].size() && c[k][m] == x ? 2 * m + 1 : 2 * m; }
  int id(int x, int y, int z) const { return (x * n[1] + y) * n[2] + z; }
  int P(int x, int y, int z) const { return pre[(x * (n[1] + 1) + y) * (n[2] + 1) + z]; }
  int count(const int* a, const int* b) const {   // forbidden places in a..b
    int x0 = a[0], x1 = b[0] + 1, y0 = a[1], y1 = b[1] + 1, z0 = a[2], z1 = b[2] + 1;
    return P(x1, y1, z1) - P(x0, y1, z1) - P(x1, y0, z1) - P(x1, y1, z0) + P(x0, y0, z1) + P(x0, y1, z0) + P(x1, y0, z0) - P(x0, y0, z0);
  }
  bool free(const Box& b) const { int lo[3], hi[3]; for (int k = 0; k < 3; k++) { lo[k] = place(k, b.lo[k]); hi[k] = place(k, b.hi[k]); } return count(lo, hi) == 0; }
  i64 low(int k, int p) const { return p & 1 ? c[k][p / 2] : p == 0 ? -INF : c[k][p / 2 - 1]; }
  i64 high(int k, int p) const { return p & 1 ? c[k][p / 2] : p / 2 == (int)c[k].size() ? INF : c[k][p / 2]; }

  // `from` is the range of shifts at the start, `rb` a range that the shift never leaves.
  void build(const Problem& p, int i_, int j_, const Box& from, const Box& rb) {
    i = i_; j = j_;
    vector<Wall> o;
    for (int a = 0; a < (int)p.box[i].size(); a++) for (int b = 0; b < (int)p.box[j].size(); b++) {
      Wall w; w.a = a; w.b = b; bool ok = true;
      for (int k = 0; k < 3; k++) { w.o.lo[k] = p.box[i][a].lo[k] - p.box[j][b].hi[k]; w.o.hi[k] = p.box[i][a].hi[k] - p.box[j][b].lo[k]; if (!p.fr[k]) { ok &= w.o.lo[k] < 0 && 0 < w.o.hi[k]; w.o.lo[k] = -INF; w.o.hi[k] = INF; } else ok &= w.o.lo[k] < rb.hi[k] && w.o.hi[k] > rb.lo[k]; }
      if (ok) o.push_back(w);
    }
    sort(o.begin(), o.end(), [](const Wall& x, const Wall& y) { auto vol = [](const Wall& w) { double v = 1; for (int k = 0; k < 3; k++) v *= (double)(w.o.hi[k] - w.o.lo[k]); return v; }; return vol(x) > vol(y); });
    for (auto& w : o) { bool in = false; for (auto& x : walls) if (inside(w.o, x.o)) { in = true; break; } if (!in) walls.push_back(w); }
    for (int k = 0; k < 3; k++) {
      if (p.fr[k]) for (auto& w : walls) for (i64 x : {w.o.lo[k], w.o.hi[k]}) if (x >= rb.lo[k] && x <= rb.hi[k]) c[k].push_back(x);
      sort(c[k].begin(), c[k].end()); c[k].erase(unique(c[k].begin(), c[k].end()), c[k].end()); n[k] = 2 * (int)c[k].size() + 1;
    }
    double vol = (double)n[0] * n[1] * n[2]; if (vol > 2e8) fail("the parts " + p.name[i] + " and " + p.name[j] + " have too many faces");
    vector<int> df((size_t)(n[0] + 1) * (n[1] + 1) * (n[2] + 1), 0);
    auto D = [&](int x, int y, int z) -> int& { return df[((size_t)x * (n[1] + 1) + y) * (n[2] + 1) + z]; };
    for (auto& w : walls) {
      int a[3], b[3]; for (int k = 0; k < 3; k++) { int s = place(k, w.o.lo[k]), t = place(k, w.o.hi[k]); a[k] = s & 1 ? s + 1 : s; b[k] = t & 1 ? t : t + 1; if (w.o.lo[k] <= -INF) a[k] = 0; if (w.o.hi[k] >= INF) b[k] = n[k]; }
      D(a[0], a[1], a[2])++; D(b[0], a[1], a[2])--; D(a[0], b[1], a[2])--; D(a[0], a[1], b[2])--; D(b[0], b[1], a[2])++; D(b[0], a[1], b[2])++; D(a[0], b[1], b[2])++; D(b[0], b[1], b[2])--;
    }
    for (int x = 0; x <= n[0]; x++) for (int y = 0; y <= n[1]; y++) for (int z = 1; z <= n[2]; z++) D(x, y, z) += D(x, y, z - 1);
    for (int x = 0; x <= n[0]; x++) for (int y = 1; y <= n[1]; y++) for (int z = 0; z <= n[2]; z++) D(x, y, z) += D(x, y - 1, z);
    for (int x = 1; x <= n[0]; x++) for (int y = 0; y <= n[1]; y++) for (int z = 0; z <= n[2]; z++) D(x, y, z) += D(x - 1, y, z);
    // 1 = not reached by this pair alone, 2 = outside rb and so never asked for, 0 = reached
    v.assign((size_t)n[0] * n[1] * n[2], 1); vector<uint8_t> out[3];
    for (int k = 0; k < 3; k++) { out[k].assign(n[k], 0); for (int q = 0; q < n[k]; q += 2) if (p.fr[k] && !(low(k, q) < rb.hi[k] && high(k, q) > rb.lo[k]) ) out[k][q] = 1; }
    vector<int> todo; int a[3], b[3]; for (int k = 0; k < 3; k++) { a[k] = place(k, max(from.lo[k], p.fr[k] ? rb.lo[k] : -INF)); b[k] = place(k, min(from.hi[k], p.fr[k] ? rb.hi[k] : INF)); while (a[k] < n[k] && out[k][a[k]]) a[k]++; while (b[k] >= 0 && out[k][b[k]]) b[k]--; }
    for (int x = a[0]; x <= b[0]; x++) for (int y = a[1]; y <= b[1]; y++) for (int z = a[2]; z <= b[2]; z++) if (D(x, y, z) == 0) { v[id(x, y, z)] = 0; todo.push_back(id(x, y, z)); }
    while (!todo.empty()) {
      int q = todo.back(); todo.pop_back(); int z = q % n[2], y = q / n[2] % n[1], x = q / n[2] / n[1];
      for (int s = 0; s < 6; s++) { int t[3] = {x, y, z}; t[s / 2] += s & 1 ? 1 : -1; if (t[s / 2] < 0 || t[s / 2] >= n[s / 2] || out[s / 2][t[s / 2]] || D(t[0], t[1], t[2])) continue; int r = id(t[0], t[1], t[2]); if (v[r]) { v[r] = 0; todo.push_back(r); } }
    }
    for (int x = 0; x < n[0]; x++) for (int y = 0; y < n[1]; y++) for (int z = 0; z < n[2]; z++) if (out[0][x] || out[1][y] || out[2][z]) v[id(x, y, z)] = 2;
    vector<int>().swap(df);
    for (int k = 0; k < 3; k++) squeeze(k);
    bounds();
    sums(); cover();
  }
  void bounds() {   // smallest box around the reached shifts
    for (int k = 0; k < 3; k++) { reach.lo[k] = INF; reach.hi[k] = -INF; }
    for (int x = 0; x < n[0]; x++) for (int y = 0; y < n[1]; y++) for (int z = 0; z < n[2]; z++) if (v[id(x, y, z)] == 0) { int t[3] = {x, y, z}; for (int k = 0; k < 3; k++) { reach.lo[k] = min(reach.lo[k], low(k, t[k])); reach.hi[k] = max(reach.hi[k], high(k, t[k])); } }
  }
  // Drop coordinates at which nothing changes.
  void squeeze(int k) {
    int u = (k + 1) % 3, w = (k + 2) % 3; size_t sz = (size_t)n[u] * n[w];
    auto plane = [&](int q) { vector<uint8_t> r(sz); int t[3]; t[k] = q; for (t[u] = 0; t[u] < n[u]; t[u]++) for (t[w] = 0; t[w] < n[w]; t[w]++) r[(size_t)t[u] * n[w] + t[w]] = v[id(t[0], t[1], t[2])]; return r; };
    auto fit = [&](vector<uint8_t>& x, const vector<uint8_t>& y) { for (size_t q = 0; q < sz; q++) if (x[q] != y[q] && x[q] != 2 && y[q] != 2) return false; return true; };
    vector<vector<uint8_t>> keep; vector<i64> cc; vector<uint8_t> cur = plane(0);
    for (size_t m = 0; m < c[k].size(); m++) {
      auto pt = plane(2 * m + 1), nx = plane(2 * m + 2);
      if (fit(cur, pt) && fit(cur, nx) && fit(pt, nx)) { for (size_t q = 0; q < sz; q++) { if (cur[q] == 2) cur[q] = pt[q]; if (cur[q] == 2) cur[q] = nx[q]; } }
      else { keep.push_back(cur); keep.push_back(pt); cc.push_back(c[k][m]); cur = nx; }
    }
    keep.push_back(cur); c[k] = cc; n[k] = (int)keep.size(); v.assign((size_t)n[0] * n[1] * n[2], 0);
    for (int q = 0; q < n[k]; q++) { int t[3]; t[k] = q; for (t[u] = 0; t[u] < n[u]; t[u]++) for (t[w] = 0; t[w] < n[w]; t[w]++) v[id(t[0], t[1], t[2])] = keep[q][(size_t)t[u] * n[w] + t[w]]; }
  }
  void sums() {
    pre.assign((size_t)(n[0] + 1) * (n[1] + 1) * (n[2] + 1), 0);
    auto Q = [&](int x, int y, int z) -> int& { return pre[((size_t)x * (n[1] + 1) + y) * (n[2] + 1) + z]; };
    for (int x = 1; x <= n[0]; x++) for (int y = 1; y <= n[1]; y++) { int r = 0; for (int z = 1; z <= n[2]; z++) { r += v[id(x - 1, y - 1, z - 1)] == 1; Q(x, y, z) = Q(x - 1, y, z) + Q(x, y - 1, z) - Q(x - 1, y - 1, z) + r; } }
  }
  // Few largest closed free boxes that cover all reached shifts.
  void cover() {
    struct R { int a[3], b[3]; }; vector<R> got; vector<int> times(v.size(), 0);
    static const int perm[6][3] = {{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}};
    auto fresh = [&](const R& r) { i64 s = 0; for (int x = r.a[0]; x <= r.b[0]; x++) for (int y = r.a[1]; y <= r.b[1]; y++) for (int z = r.a[2]; z <= r.b[2]; z++) { int q = id(x, y, z); s += v[q] == 0 && times[q] == 0; } return s; };
    for (int x = 0; x < n[0]; x++) for (int y = 0; y < n[1]; y++) for (int z = 0; z < n[2]; z++) {
      int q = id(x, y, z); if (v[q] || times[q]) continue;
      R best{}; i64 most = -1; vector<R> seen;
      for (auto& pm : perm) {
        R r; r.a[0] = r.b[0] = x; r.a[1] = r.b[1] = y; r.a[2] = r.b[2] = z;
        for (int s = 0; s < 3; s++) { int k = pm[s]; while (r.a[k] > 0) { r.a[k]--; if (count(r.a, r.b)) { r.a[k]++; break; } } while (r.b[k] + 1 < n[k]) { r.b[k]++; if (count(r.a, r.b)) { r.b[k]--; break; } } }
        bool old = false; for (auto& s : seen) if (!memcmp(&s, &r, sizeof r)) old = true;
        if (old) continue;
        seen.push_back(r); i64 f = fresh(r); if (f > most) { most = f; best = r; }
      }
      got.push_back(best);
      for (int a = best.a[0]; a <= best.b[0]; a++) for (int b = best.a[1]; b <= best.b[1]; b++) for (int d = best.a[2]; d <= best.b[2]; d++) times[id(a, b, d)]++;
    }
    for (size_t g = 0; g < got.size();) {   // drop what the others cover
      R& r = got[g]; bool need = false;
      for (int a = r.a[0]; a <= r.b[0] && !need; a++) for (int b = r.a[1]; b <= r.b[1] && !need; b++) for (int d = r.a[2]; d <= r.b[2]; d++) { int q = id(a, b, d); if (v[q] == 0 && times[q] == 1) { need = true; break; } }
      if (need) { g++; continue; }
      for (int a = r.a[0]; a <= r.b[0]; a++) for (int b = r.a[1]; b <= r.b[1]; b++) for (int d = r.a[2]; d <= r.b[2]; d++) times[id(a, b, d)]--;
      got.erase(got.begin() + g);
    }
    for (auto& r : got) { Box b; for (int k = 0; k < 3; k++) { b.lo[k] = low(k, r.a[k]); b.hi[k] = high(k, r.b[k]); } cells.push_back(b); }
  }
};

// ---------------------------------------------------------------- the tree of rooms

struct Space {
  const Problem p; int n; vector<Pair> pairs; vector<vector<int>> at; Sys from; bool stuck = false;
  struct Node { int parent; int first = -1; int16_t pair = -1; uint16_t cell = 0; uint16_t kids = 0; uint8_t state = 0; };   // state bits: 1 opened, 2 dead, 4 room, 8 done
  vector<Node> node;
  struct Room { int node, parent; bool split = false, goal = false; vector<int> group; int within = -1; int size = 0; bool spread = false; };   // within: a searched room that contains this one
  vector<Room> room; size_t limit = SIZE_MAX; bool full = false; long long walks = 0;
  bool throughSplits = false, stopAtGoal = false, stopAtSplit = false;
  int found = -1, firstSplit = -1;

  Space(const Problem& q, const Sys& start) : p(q), n(q.N()), from(start) {
    at.assign(n, vector<int>(n, -1)); vector<Box> lim(n); Box all; for (int k = 0; k < 3; k++) { all.lo[k] = -INF; all.hi[k] = INF; }
    Box zero; zero.lo = zero.hi = Vec{0, 0, 0}; lim[0] = zero;
    for (int j = 1; j < n; j++) { lim[j] = all; if (p.box[0].empty()) continue; add(0, j, all); lim[j] = pairs.back().reach; }
    for (int i = 1; i < n; i++) for (int j = i + 1; j < n; j++) { Box r; for (int k = 0; k < 3; k++) { r.lo[k] = lim[j].lo[k] <= -BIG || lim[i].hi[k] >= BIG ? -INF : lim[j].lo[k] - lim[i].hi[k]; r.hi[k] = lim[j].hi[k] >= BIG || lim[i].lo[k] <= -BIG ? INF : lim[j].hi[k] - lim[i].lo[k]; } add(i, j, r); }
    node.push_back(Node{-1});
  }
  void add(int i, int j, const Box& r) { Pair q; q.build(p, i, j, from.range(i, j), r); at[i][j] = (int)pairs.size(); if (q.cells.empty()) stuck = true; pairs.push_back(move(q)); }
  Sys whole() const { return Sys(n, p.fr); }
  Sys system(int v) const { vector<int> path; for (; node[v].parent >= 0; v = node[v].parent) path.push_back(v); Sys a = whole(); for (size_t s = path.size(); s--;) { const Pair& q = pairs[node[node[path[s]].parent].pair]; a.addBox(q.i, q.j, q.cells[node[path[s]].cell], p.fr); } return a; }
  void open(int v, const Sys& a) {
    int best = -1, fewest = INT32_MAX; vector<int> pick, kids; node[v].state |= 1;
    for (int q = 0; q < (int)pairs.size(); q++) {
      const Pair& r = pairs[q]; Box b = a.range(r.i, r.j); if (r.free(b)) continue;
      kids.clear(); vector<Box> cut;
      for (int c = 0; c < (int)r.cells.size(); c++) {
        if (!meets(b, r.cells[c])) continue;
        Box x = common(b, r.cells[c]); bool in = false; for (auto& y : cut) if (inside(x, y)) { in = true; break; }
        if (in) continue;
        size_t w = 0; for (size_t s = 0; s < cut.size(); s++) if (!inside(cut[s], x)) { cut[w] = cut[s]; kids[w++] = kids[s]; }
        cut.resize(w); kids.resize(w); cut.push_back(x); kids.push_back(c);
      }
      if ((int)kids.size() < fewest) { fewest = (int)kids.size(); best = q; pick = kids; if (fewest <= 1) break; }
    }
    if (best < 0) { node[v].state |= 4; return; }
    if (fewest == 0) { node[v].state |= 2 | 8; return; }
    node[v].pair = (int16_t)best; node[v].kids = (uint16_t)pick.size(); int f = (int)node.size(); node[v].first = f;
    for (int c : pick) { Node x{v}; x.cell = (uint16_t)c; node.push_back(x); }
  }
  // Which parts can go infinitely far from each other inside the room.
  vector<int> groups(const Sys& a) const {
    vector<int> g(n, -1); int m = 0;
    for (int i = 0; i < n; i++) if (g[i] < 0) { g[i] = m; for (int j = i + 1; j < n; j++) if (g[j] < 0) { bool tied = true; for (int k = 0; k < 3; k++) tied &= a.at(k, i, j) < BIG && a.at(k, j, i) < BIG; if (tied) g[j] = m; } m++; }
    return g;
  }
  bool goalIn(Sys& a) const { for (auto& w : p.in) { if (w.hi < INF && !a.add(w.axis, 0, w.part, w.hi)) return false; if (w.lo > -INF && !a.add(w.axis, w.part, 0, -w.lo)) return false; } return true; }
  void enter(int v, const Sys& a, int via) {
    node[v].state |= 8; Room r; r.node = v; r.parent = via; r.group = groups(a);
    int big = 0; for (int i = 0; i < n; i++) big = max(big, r.group[i]); r.split = p.emptyBase ? big > 1 : big > 0;
    if (p.goal == "out") { r.goal = true; for (int g : p.out) { int same = 0; for (int i = 0; i < n; i++) same += r.group[i] == r.group[g]; r.goal &= same == 1; } }
    else if (p.goal == "in") { Sys b = a; r.goal = goalIn(b); }
    if (r.split && firstSplit < 0) firstSplit = (int)room.size();
    if (r.goal && found < 0) found = (int)room.size();
    for (int k = 0; k < 3; k++) for (int i = 0; i < n; i++) for (int j = 0; j < i; j++) r.size += a.at(k, i, j) >= BIG || a.at(k, j, i) >= BIG ? 2 : a.at(k, i, j) + a.at(k, j, i) > 0;
    queue.push_back({r.size, -(int)room.size()}); push_heap(queue.begin(), queue.end());
    room.push_back(move(r));
  }
  vector<pair<int, int>> queue;
  // Is every point of this one also in the other?
  static bool within(const Sys& a, const Sys& b) { for (size_t x = 0; x < a.d.size(); x++) if (a.d[x] > b.d[x]) return false; return true; }
  // A searched room that contains the whole system w. Every room that meets w meets that room too, so w needs no search.
  int holder(int v, const Sys& w) const {
    const Node& x = node[v]; if (x.state & 4) { if (!(x.state & 16)) return -1; auto it = spreadAt.find(v); return it->second; } if (x.state & 2 || x.pair < 0) return -1;
    const Pair& q = pairs[x.pair]; Box b = w.range(q.i, q.j);
    for (int s = 0; s < x.kids; s++) if (inside(b, q.cells[node[x.first + s].cell])) { int h = holder(x.first + s, w); if (h >= 0) return h; }
    return -1;
  }
  unordered_map<int, int> spreadAt;
  bool over() const { return (stopAtGoal && found >= 0) || (stopAtSplit && firstSplit >= 0) || room.size() > limit; }
  vector<Sys> As, Ws; vector<char> haveA; int current = -1; vector<int> trail; vector<int>* meetsList = nullptr;
  Sys& needA(size_t d) { if (!haveA[d]) { size_t e = d; while (!haveA[e]) e--; for (; e < d; e++) { As[e + 1] = As[e]; int v = trail[e + 1]; const Pair& q = pairs[node[trail[e]].pair]; As[e + 1].addBox(q.i, q.j, q.cells[node[v].cell], p.fr); haveA[e + 1] = 1; } } return As[d]; }
  // Walk the tree with the points of Ws[d]. True when everything below v is known.
  bool walk(int v, size_t d) {
    walks++; if (d + 2 > As.size()) { As.resize(d + 2); Ws.resize(d + 2); haveA.resize(d + 2, 0); trail.resize(d + 2); }
    trail[d] = v; if (d) haveA[d] = 0;
    if (!(node[v].state & 1)) open(v, needA(d));
    if (node[v].state & 2) return true;
    if (!(node[v].state & 4) && current >= 0 && within(needA(d), now)) { node[v].state |= 8; return true; }
    if (node[v].state & 4) { if (!(node[v].state & 8)) enter(v, needA(d), current); return true; }
    const int q = node[v].pair, f = node[v].first, m = node[v].kids; bool all = true; Box b = Ws[d].range(pairs[q].i, pairs[q].j);
    for (int s = 0; s < m; s++) {
      if (node[f + s].state & 8) continue;
      const Box& c = pairs[q].cells[node[f + s].cell];
      if (!meets(b, c)) { all = false; continue; }
      if (d + 2 > Ws.size()) { As.resize(d + 2); Ws.resize(d + 2); haveA.resize(d + 2, 0); trail.resize(d + 2); }
      Ws[d + 1] = Ws[d]; if (!inside(b, c)) Ws[d + 1].addBox(pairs[q].i, pairs[q].j, c, p.fr);
      if (!walk(f + s, d + 1)) all = false;
      if (over()) return false;
    }
    if (all) node[v].state |= 8;
    return all;
  }
  Sys now;
  void visit(const Sys& w, int cur) { current = cur; now = w; if (As.empty()) { As.resize(1); Ws.resize(1); haveA.resize(1); trail.resize(1); } As[0] = whole(); haveA[0] = 1; Ws[0] = w; walk(0, 0); }
  void search() {
    if (stuck) return;
    visit(from, -1);
    while (!queue.empty() && !over()) {   // large rooms first
      pop_heap(queue.begin(), queue.end()); int r = -queue.back().second; queue.pop_back(); Sys w = system(room[r].node);
      int h = holder(0, w); if (h >= 0) { room[r].within = h; continue; }
      room[r].spread = true; node[room[r].node].state |= 16; spreadAt[room[r].node] = r;
      if (room[r].split && !throughSplits) continue;
      visit(w, r);
    }
    full = !over() || (room.size() <= limit && found >= 0 && !stopAtGoal && !(stopAtSplit && firstSplit >= 0));
  }
};

// ---------------------------------------------------------------- motions

typedef vector<Vec> Pos;
// The point of a nonempty system that stays close to t. Parts that can stay where they are stay there.
static Pos closest(Sys s, const Pos& t, const bool* fr) {
  Pos r(s.n, Vec{0, 0, 0});
  for (int i = 1; i < s.n; i++) for (int k = 0; k < 3; k++) if (fr[k]) { i64 hi = s.at(k, 0, i), lo = s.at(k, i, 0); lo = lo >= BIG ? -INF : -lo; i64 x = max(lo, min(hi, t[i][k])); s.add(k, 0, i, x); s.add(k, i, 0, -x); r[i][k] = x; }
  return r;
}
struct Slide { vector<int> parts; int axis; i64 by; };
// One straight move p to q is legal if for every pair the box spanned by both shifts is free.
static bool direct(const Space& s, const Pos& p, const Pos& q) {
  for (auto& r : s.pairs) { Box b; for (int k = 0; k < 3; k++) { i64 x = p[r.j][k] - p[r.i][k], y = q[r.j][k] - q[r.i][k]; b.lo[k] = min(x, y); b.hi[k] = max(x, y); } if (!r.free(b)) return false; }
  return true;
}
// Such a move as slides of groups along the axes. Along one axis all parts first drop to the lower of their two places,
// or first rise to the higher one. Every inequality t_j - t_i <= c that holds at both ends holds all the way.
static vector<Slide> slides(const Pos& p, const Pos& q) {
  vector<Slide> out; int n = (int)p.size();
  auto half = [&](int k, const vector<i64>& from, const vector<i64>& to, bool far) {   // all go the same way
    vector<i64> d(n); vector<i64> levels; for (int i = 0; i < n; i++) { d[i] = llabs(to[i] - from[i]); if (d[i]) levels.push_back(d[i]); }
    sort(levels.begin(), levels.end()); levels.erase(unique(levels.begin(), levels.end()), levels.end());
    i64 sign = 1; for (int i = 0; i < n; i++) if (to[i] < from[i]) sign = -1;
    vector<Slide> r; i64 last = 0; for (i64 l : levels) { Slide s; s.axis = k; s.by = sign * (l - last); for (int i = 0; i < n; i++) if (d[i] > last) s.parts.push_back(i); last = l; r.push_back(s); }
    if (far) reverse(r.begin(), r.end());
    return r;
  };
  for (int k = 0; k < 3; k++) {
    vector<i64> a(n), b(n), lo(n), hi(n); for (int i = 0; i < n; i++) { a[i] = p[i][k]; b[i] = q[i][k]; lo[i] = min(a[i], b[i]); hi[i] = max(a[i], b[i]); }
    auto x = half(k, a, lo, false), y = half(k, lo, b, true), u = half(k, a, hi, false), w = half(k, hi, b, true);
    x.insert(x.end(), y.begin(), y.end()); u.insert(u.end(), w.begin(), w.end());
    auto& best = u.size() < x.size() ? u : x; out.insert(out.end(), best.begin(), best.end());
  }
  return out;
}
static vector<Slide> joined(const vector<Slide>& a) {
  vector<Slide> r; for (auto& s : a) { if (!r.empty() && r.back().axis == s.axis && r.back().parts == s.parts) { r.back().by += s.by; if (!r.back().by) r.pop_back(); } else r.push_back(s); } return r;
}
static vector<Pos> walkThrough(const Space& s, int room, const Pos& start) {   // corner points of a path into the room
  vector<int> chain; for (int r = room; r >= 0; r = s.room[r].parent) chain.push_back(r);
  reverse(chain.begin(), chain.end());
  vector<Pos> w{start};
  for (size_t c = 1; c < chain.size(); c++) {
    Sys z = s.system(s.room[chain[c]].node), y = s.system(s.room[chain[c - 1]].node);
    for (int k = 0; k < 3; k++) for (int i = 0; i < s.n; i++) for (int j = 0; j < s.n; j++) if (y.at(k, i, j) < BIG && !z.add(k, i, j, y.at(k, i, j))) fail("internal: neighbours do not meet");
    w.push_back(closest(z, w.back(), s.p.fr));
  }
  if (s.p.goal == "in" && s.room[room].goal) { Sys z = s.system(s.room[room].node); s.goalIn(z); w.push_back(closest(z, w.back(), s.p.fr)); }
  vector<Pos> t{w[0]}; for (size_t a = 0; a + 1 < w.size();) { size_t b = w.size() - 1; while (b > a + 1 && !direct(s, w[a], w[b])) b--; if (w[b] != w[a]) t.push_back(w[b]); a = b; }
  return t;
}

// Directions in which the groups of a room go apart for good.
static vector<Vec> apart(const Sys& a, const bool* fr) {
  int n = a.n; vector<Vec> v(n, Vec{0, 0, 0});
  for (int k = 0; k < 3; k++) if (fr[k]) {   // finite t_j - t_i <= c asks v_j <= v_i
    vector<int> cls(n, -1); vector<int> rep; for (int i = 0; i < n; i++) if (cls[i] < 0) { cls[i] = (int)rep.size(); for (int j = i + 1; j < n; j++) if (a.at(k, i, j) < BIG && a.at(k, j, i) < BIG) cls[j] = cls[i]; rep.push_back(i); }
    int m = (int)rep.size(); vector<int> rank(m, -1);
    for (int r = 0; r < m; r++) for (int c = 0; c < m; c++) if (rank[c] < 0) { bool low = true; for (int d = 0; d < m; d++) if (d != c && rank[d] < 0 && a.at(k, rep[c], rep[d]) < BIG) low = false; if (low) { rank[c] = r; break; } }
    for (int i = 0; i < n; i++) v[i][k] = rank[cls[i]] - rank[cls[0]];
  }
  return v;
}

struct Answer {
  int status = -1;               // 1 possible, 0 impossible, -1 the room limit was hit, -2 the start is not legal
  vector<Pos> path; vector<Vec> dir; vector<int> blocked; size_t rooms = 0, nodes = 0; int phases = 0; double sec = 0;
};
static size_t gLimit = 5000000;
static i64 reachOf(const Problem& p) { i64 m = 1; for (auto& b : p.box) for (auto& x : b) for (int k = 0; k < 3; k++) m = max({m, llabs(x.lo[k]), llabs(x.hi[k])}); return m; }

static Answer decide(const Problem& p, const Sys& from, const Pos& start, const vector<int>& ids, bool wantPath) {
  auto t0 = chrono::steady_clock::now(); Answer a; Space s(p, from); s.limit = gLimit; s.stopAtGoal = true; s.stopAtSplit = p.goal != "in"; s.throughSplits = p.goal == "in"; s.search();
  a.rooms = s.room.size(); a.nodes = s.node.size(); a.phases = 1; a.sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  if (s.room.empty()) { a.status = -2; return a; }
  int r = s.found >= 0 ? s.found : p.goal == "in" ? -1 : s.firstSplit;
  if (r < 0) { a.status = s.room.size() > s.limit ? -1 : 0; a.blocked = ids; return a; }
  a.path = walkThrough(s, r, start); Sys sys = s.system(s.room[r].node); auto& g = s.room[r].group;
  if (p.goal == "in") { a.status = 1; return a; }
  vector<Vec> v = apart(sys, p.fr); a.status = 1;
  if (s.found >= 0 || p.goal == "none") { a.dir = v; return a; }
  // Some groups came apart. Each group with a goal part goes on alone, the others are far away.
  Pos at = a.path.back(); struct Part { vector<int> mem; Answer sub; }; vector<Part> subs; i64 amp = reachOf(p);
  for (auto& q : a.path) for (auto& x : q) for (i64 y : x) amp = max(amp, llabs(y));
  for (int c = 0; c < p.N(); c++) {
    vector<int> mem; bool goal = false; for (int i = 0; i < p.N(); i++) if (g[i] == c) { mem.push_back(i); for (int o : p.out) goal |= o == i; }
    if (!goal || mem.size() < 2) continue;
    Problem q = p; q.start = at; q = selection(q, mem); vector<int> up; for (int i : mem) up.push_back(ids[i]);
    Sys f(q.N(), q.fr); f.addPoint(q.start, q.fr); Answer b = decide(q, f, q.start, up, wantPath);
    a.rooms += b.rooms; a.nodes += b.nodes; a.phases += b.phases; a.sec += b.sec;
    if (b.status != 1) { a.status = b.status; a.blocked = b.blocked; return a; }
    for (auto& x : b.path) for (auto& y : x) for (i64 z : y) amp = max(amp, llabs(z));
    subs.push_back({mem, b});
  }
  i64 lam = 8 * amp + 8, most = 1; for (auto& u : subs) for (auto& x : u.sub.dir) for (i64 y : x) most = max(most, llabs(y));
  Pos far = at; for (int i = 0; i < p.N(); i++) for (int k = 0; k < 3; k++) far[i][k] += lam * v[i][k];
  a.path.push_back(far); for (auto& x : v) for (auto& y : x) y *= 2 * most + 1;
  for (auto& u : subs) {
    int ref = u.mem[0]; for (size_t q = 1; q < u.sub.path.size(); q++) { Pos w = a.path.back(); for (size_t i = 0; i < u.mem.size(); i++) for (int k = 0; k < 3; k++) w[u.mem[i]][k] = far[ref][k] + u.sub.path[q][i][k]; a.path.push_back(w); }
    for (size_t i = 0; i < u.mem.size(); i++) for (int k = 0; k < 3; k++) v[u.mem[i]][k] += u.sub.dir[i][k];
  }
  a.dir = v; return a;
}
// The start as a set.
struct Ineq { int k, i, j; i64 c; };
// For parts that grow, every two boxes stay on the side on which they are farthest apart at the start.
static bool startSides(const Problem& p, i64 S, i64 E, vector<Ineq>& out) {
  for (int i = 0; i < p.N(); i++) for (int j = i + 1; j < p.N(); j++) for (auto& a : p.box[i]) for (auto& b : p.box[j]) {
    i64 best = -INF; int side = -1; i64 w = 0, grow = E * (p.weight[i] + p.weight[j]); bool apartAlways = false;
    for (int k = 0; k < 3; k++) {
      i64 after = b.lo[k] + p.start[j][k] - a.hi[k] - p.start[i][k], before = a.lo[k] + p.start[i][k] - b.hi[k] - p.start[j][k];
      if (!p.fr[k]) { if (max(after, before) * S + grow >= 0) apartAlways = true; continue; }
      if (after > best) { best = after; side = 2 * k; w = S * (b.lo[k] - a.hi[k]) + grow; }
      if (before > best) { best = before; side = 2 * k + 1; w = S * (a.lo[k] - b.hi[k]) + grow; }
    }
    if (apartAlways) continue;
    if (best < 0) return false;
    out.push_back(side & 1 ? Ineq{side / 2, i, j, w} : Ineq{side / 2, j, i, w});
  }
  return true;
}
static bool startSet(const Problem& p, i64 S, i64 E, Sys& s, Pos& t, const Problem& q) {
  s = Sys(p.N(), p.fr); if (E >= 0) { t = q.start; return s.addPoint(t, q.fr); }
  vector<Ineq> l; if (!startSides(p, S, E, l)) return false;
  for (auto& x : l) if (!s.add(x.k, x.i, x.j, x.c)) return false;
  t = closest(s, q.start, q.fr); return true;
}
static Answer decideAt(const Problem& p, i64 S, i64 E, bool wantPath, Problem* out = nullptr, Pos* st = nullptr) {
  Problem q = scaled(p, S, E); q.emptyBase = q.box[0].empty(); Sys s; Pos t; if (!startSet(p, S, E, s, t, q)) { Answer a; a.status = -2; return a; }
  vector<int> ids(p.N()); iota(ids.begin(), ids.end(), 0); q.start = t; if (out) *out = q; if (st) *st = t;
  return decide(q, s, t, ids, wantPath);
}

// ---------------------------------------------------------------- inequalities of a room and how far they hold

// The cell faces that cut when the choices of a room are added one after the other.
static vector<Ineq> facesOf(const Space& s, int v) {
  vector<int> path; for (; s.node[v].parent >= 0; v = s.node[v].parent) path.push_back(v);
  Sys a = s.whole(); vector<Ineq> r;
  for (size_t x = path.size(); x--;) {
    const Pair& q = s.pairs[s.node[s.node[path[x]].parent].pair]; const Box& c = q.cells[s.node[path[x]].cell];
    for (int k : s.p.axes) { if (c.hi[k] < a.at(k, q.i, q.j)) { r.push_back({k, q.i, q.j, c.hi[k]}); a.add(k, q.i, q.j, c.hi[k]); } if (c.lo[k] > -BIG && -c.lo[k] < a.at(k, q.j, q.i)) { r.push_back({k, q.j, q.i, -c.lo[k]}); a.add(k, q.j, q.i, -c.lo[k]); } }
  }
  return r;
}
// All rooms that share a point with the system w.
static void neighbours(const Space& s, int v, const Sys& w, const function<void(int)>& hit) {
  const auto& x = s.node[v]; if (x.state & 4) { hit(v); return; } if (x.state & 2 || x.pair < 0) return;
  const Pair& q = s.pairs[x.pair]; Box b = w.range(q.i, q.j);
  for (int c = 0; c < x.kids; c++) { const Box& y = q.cells[s.node[x.first + c].cell]; if (!meets(b, y)) continue; if (inside(b, y)) { neighbours(s, x.first + c, w, hit); continue; } Sys u = w; u.addBox(q.i, q.j, y, s.p.fr); neighbours(s, x.first + c, u, hit); }
}
// Largest growth E of every face, in units 1/S, at which every two rooms that meet still meet. Every wall t_j - t_i <= c
// becomes c - E(w_i + w_j). Then the grown parts have the same map of rooms. links counts the meetings.
struct Same { i64 E = -1; size_t links = 0; bool whole = true; };
static Same sameUntil(const Space& s, const Sys& from, const vector<Ineq>& start, i64 S, i64 cap, size_t most) {
  (void)from; Same r; unordered_map<int, int> idx; vector<vector<Ineq>> f; for (auto& x : s.room) { idx[x.node] = (int)f.size(); f.push_back(facesOf(s, x.node)); }
  auto holds = [&](const vector<Ineq>& a, const vector<Ineq>& b, i64 E) { Sys z(s.n, s.p.fr); for (auto* l : {&a, &b}) for (auto& q : *l) if (!z.add(q.k, q.i, q.j, q.c * S - E * (s.p.weight[q.i] + s.p.weight[q.j]))) return false; return true; };
  i64 best = cap;
  auto take = [&](const vector<Ineq>& a, const vector<Ineq>& b) { r.links++; if (holds(a, b, best)) return; i64 lo = 0, hi = best; while (hi - lo > 1) { i64 m = lo + (hi - lo) / 2; (holds(a, b, m) ? lo : hi) = m; } best = lo; };
  if (!f.empty()) take(f[0], start);
  for (size_t x = 0; x < f.size() && best > 0 && r.whole; x++) {
    if (s.room[x].split && !s.throughSplits) continue;
    neighbours(s, 0, s.system(s.room[x].node), [&](int v) { auto it = idx.find(v); if (it == idx.end() || (size_t)it->second <= x) return; take(f[x], f[it->second]); });
    if (r.links > most) r.whole = false;
  }
  r.E = best; return r;
}

// ---------------------------------------------------------------- stops, links and fewest slides

typedef vector<i64> Key;
struct KeyHash { size_t operator()(const Key& k) const { uint64_t h = 1469598103934665603ULL; for (i64 x : k) { h ^= (uint64_t)x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2); h *= 1099511628211ULL; } return h; } };
static Key keyOf(const Pos& p) { Key k; for (auto& x : p) for (i64 y : x) k.push_back(y); return k; }
static Pos posOf(const Key& k) { Pos p(k.size() / 3); for (size_t i = 0; i < k.size(); i++) p[i / 3][i % 3] = k[i]; return p; }

struct Local {   // what is free right around a position
  const Space& s; int n; typedef vector<uint8_t> Cone;   // Cone[(k*n+i)*n+j] = 1 if v_j <= v_i along k is asked
  Local(const Space& s) : s(s), n(s.n) {}
  vector<array<int, 3>> places(const Pos& p) const { vector<array<int, 3>> r; for (auto& q : s.pairs) { array<int, 3> a; for (int k = 0; k < 3; k++) a[k] = q.place(k, p[q.j][k] - p[q.i][k]); r.push_back(a); } return r; }
  static bool freeCone(const Pair& q, const array<int, 3>& at, const int* down, const int* up) { int a[3], b[3]; for (int k = 0; k < 3; k++) { a[k] = at[k]; b[k] = at[k]; if (at[k] & 1) { a[k] -= down[k]; b[k] += up[k]; } } return q.count(a, b) == 0; }
  void span(const Cone& c, const Pair& q, int* down, int* up) const { for (int k = 0; k < 3; k++) { up[k] = s.p.fr[k] && !c[(k * n + q.i) * n + q.j]; down[k] = s.p.fr[k] && !c[(k * n + q.j) * n + q.i]; } }
  void ask(Cone& c, int k, int i, int j) const { if (c[(k * n + i) * n + j]) return; for (int a = 0; a < n; a++) if (a == i || c[(k * n + a) * n + i]) for (int b = 0; b < n; b++) if (b == j || c[(k * n + j) * n + b]) c[(k * n + a) * n + b] = 1; }
  // The small motions at a position as a union of cones.
  void cones(const vector<array<int, 3>>& at, const Cone& c, vector<Cone>& out) const {
    for (size_t x = 0; x < s.pairs.size(); x++) {
      const Pair& q = s.pairs[x]; int down[3], up[3]; span(c, q, down, up); if (freeCone(q, at[x], down, up)) continue;
      vector<array<int, 6>> opt;
      for (int m = 0; m < 64; m++) { array<int, 6> o; bool ok = true; for (int k = 0; k < 3; k++) { o[k] = m >> k & 1; o[k + 3] = m >> (k + 3) & 1; ok &= o[k] <= down[k] && o[k + 3] <= up[k]; if (!(at[x][k] & 1)) ok &= o[k] == down[k] && o[k + 3] == up[k]; } if (ok && freeCone(q, at[x], &o[0], &o[3])) opt.push_back(o); }
      for (auto& o : opt) { bool most = true; for (auto& w : opt) if (&w != &o) { bool in = true; for (int k = 0; k < 6; k++) in &= o[k] <= w[k]; if (in) most = false; } if (!most) continue;
        Cone d = c; for (int k = 0; k < 3; k++) { if (up[k] && !o[k + 3]) ask(d, k, q.i, q.j); if (down[k] && !o[k]) ask(d, k, q.j, q.i); } cones(at, d, out); }
      return;
    }
    out.push_back(c);
  }
  vector<Cone> cones(const Pos& p) const { vector<Cone> r; cones(places(p), Cone(3 * n * n, 0), r); return r; }
  bool within(const vector<Cone>& c, const vector<array<int, 3>>& at, int axis = -1, unsigned group = 0, int sign = 0) const {   // also after adding a slide of a group
    for (auto& x : c) for (size_t y = 0; y < s.pairs.size(); y++) { const Pair& q = s.pairs[y]; int down[3], up[3]; span(x, q, down, up); if (axis >= 0) { int d = (int)(group >> q.j & 1) - (int)(group >> q.i & 1); if (d * sign > 0) up[axis] = 1; if (d * sign < 0) down[axis] = 1; } if (!freeCone(q, at[y], down, up)) return false; }
    return true;
  }
  bool alike(const Pos& p, const Pos& q) const { auto a = places(p), b = places(q); return a == b || (within(cones(p), b) && within(cones(q), a)); }
};

struct Link { int a, b; unsigned group; int axis, sign; i64 by; int freedom; };
struct Stops { vector<Pos> at; vector<char> stop; vector<int> comp; vector<Link> link; bool whole = false; int start = -1; int corners = 0; };
// Corner positions: every part is tied to the held part along every axis by borders of free shifts. From corner to corner a group slides.
static Stops corners(const Space& s, const Pos& start, size_t most) {
  Stops r; int n = s.n; if (n > 16) return r; unsigned all = (1u << n) - 1; unordered_map<Key, int, KeyHash> id; vector<Pos>& v = r.at;
  auto ties = [&](const Pos& p, int k) { vector<unsigned> t(n, 0); for (auto& q : s.pairs) if (q.place(k, p[q.j][k] - p[q.i][k]) & 1) { t[q.i] |= 1u << q.j; t[q.j] |= 1u << q.i; } return t; };
  auto grow = [&](const vector<unsigned>& t, int from, unsigned in) { unsigned g = 1u << from, h = g; while (h) { unsigned w = 0; for (int i = 0; i < n; i++) if (h >> i & 1) w |= t[i]; h = w & in & ~g; g |= h; } return g; };
  // How far a group can go until some shift meets the next border. 0 = nothing in the way for ever, -1 = not at all.
  auto way = [&](const Pos& p, int k, unsigned g, int sign) -> i64 {
    i64 d = INF; for (auto& q : s.pairs) { int m = (int)(g >> q.j & 1) - (int)(g >> q.i & 1); if (!m) continue; m *= sign; int at[3]; i64 u[3]; for (int x = 0; x < 3; x++) { u[x] = p[q.j][x] - p[q.i][x]; at[x] = q.place(x, u[x]); }
      if (at[k] & 1) { at[k] += m; if (q.count(at, at)) return -1; }
      i64 e = m > 0 ? q.high(k, at[k]) - u[k] : u[k] - q.low(k, at[k]); if (e < BIG) d = min(d, e); }
    return d >= BIG ? 0 : d; };
  Pos p = start;
  for (int k : s.p.axes) for (;;) { auto t = ties(p, k); unsigned g = grow(t, 0, all); if (g == all) break; int o = 0; while (g >> o & 1) o++; unsigned h = grow(t, o, all); int sign = -1; i64 d = way(p, k, h, -1); if (d == 0) d = way(p, k, h, sign = 1); if (d <= 0) return r; for (int i = 0; i < n; i++) if (h >> i & 1) p[i][k] += sign * d; }
  id[keyOf(p)] = 0; v.push_back(p); r.start = 0; Local loc(s);
  for (size_t x = 0; x < v.size(); x++) {
    if (v.size() > most) return r;
    Pos at = v[x];
    for (int k : s.p.axes) { auto t = ties(at, k);
      for (unsigned g = 2; g <= all; g += 2) { if (g == 0) break; if (grow(t, __builtin_ctz(g), g) != g || grow(t, 0, all & ~g) != (all & ~g)) continue;
        for (int sign : {-1, 1}) { i64 d = way(at, k, g, sign); if (d <= 0) continue; Pos q = at; for (int i = 0; i < n; i++) if (g >> i & 1) q[i][k] += sign * d; auto it = id.emplace(keyOf(q), (int)v.size()); if (it.second) v.push_back(q); if (sign > 0) r.link.push_back({(int)x, it.first->second, g, k, 1, d, 1}); } } } }
  r.corners = (int)v.size(); r.whole = true;
  // A corner where the small motions are the same as on a slide through it is no stop. Classes: union of corners and slides with equal small motions.
  vector<int> up(v.size() + r.link.size()); iota(up.begin(), up.end(), 0); function<int(int)> top = [&](int a) { while (up[a] != a) a = up[a] = up[up[a]]; return a; };
  vector<Pos> mid; vector<vector<Local::Cone>> mc, vc; vector<vector<array<int, 3>>> mp, vp; for (auto& q : v) { vc.push_back(loc.cones(q)); vp.push_back(loc.places(q)); }
  for (size_t l = 0; l < r.link.size(); l++) { auto& e = r.link[l]; Pos m = v[e.a]; for (int i = 0; i < n; i++) if (e.group >> i & 1) m[i][e.axis] += e.by / 2; mc.push_back(loc.cones(m)); mp.push_back(loc.places(m)); for (int w : {e.a, e.b}) if (loc.within(mc[l], vp[w]) && loc.within(vc[w], mp[l])) up[top((int)(v.size() + l))] = top(w); }
  for (size_t l = 0; l < r.link.size(); l++) {   // freedom of the class of a slide
    int f = 0; for (int k : s.p.axes) { vector<unsigned> basis; for (unsigned g = 2; g <= all; g += 2) { if (!g) break; if (!loc.within(mc[l], mp[l], k, g, 1) || !loc.within(mc[l], mp[l], k, g, -1)) continue; basis.push_back(g); }
      vector<vector<double>> m; for (unsigned g : basis) { vector<double> y(n); for (int i = 0; i < n; i++) y[i] = g >> i & 1; for (auto& b : m) { int c = 0; while (!b[c]) c++; double z = y[c] / b[c]; for (int i = 0; i < n; i++) y[i] -= z * b[i]; } bool nz = false; for (double& z : y) { if (fabs(z) < 1e-9) z = 0; nz |= z != 0; } if (nz) m.push_back(y); } f += (int)m.size(); }
    r.link[l].freedom = f; }
  r.stop.assign(v.size(), 1); vector<int> size(up.size(), 0); for (size_t a = 0; a < up.size(); a++) size[top((int)a)]++; for (size_t a = 0; a < v.size(); a++) r.stop[a] = size[top((int)a)] == 1;
  r.comp.resize(up.size()); for (size_t a = 0; a < up.size(); a++) r.comp[a] = top((int)a);
  return r;
}

// Fewest straight slides of groups on the grid to which all borders and the start belong. Distance does not count.
struct Glide { int moves = -1, apart = -1, steps = -1; size_t places = 0; bool whole = false; vector<Slide> way; Vec pitch{0, 0, 0}; };
static Glide fewest(const Space& s, const Pos& start, size_t most) {
  Glide r; int n = s.n; if (n > 20) return r; Vec g{0, 0, 0};
  for (auto& q : s.pairs) for (int k : s.p.axes) for (i64 c : q.c[k]) g[k] = std::gcd(g[k], llabs(c - (start[q.j][k] - start[q.i][k])));
  r.pitch = g; unordered_map<Key, int, KeyHash> id; vector<Key> v; struct From { int a; unsigned g; int k; i64 by; }; vector<From> from; vector<int> dist;
  auto won = [&](const Pos& p) { if (s.p.goal != "in") return false; for (auto& w : s.p.in) if (p[w.part][w.axis] < w.lo || p[w.part][w.axis] > w.hi) return false; return true; };
  auto finish = [&](int x, int d) { r.moves = d; for (; from[x].a >= 0; x = from[x].a) { Slide m; m.axis = from[x].k; m.by = from[x].by; for (int i = 0; i < n; i++) if (from[x].g >> i & 1) m.parts.push_back(i); r.way.push_back(m); } reverse(r.way.begin(), r.way.end()); };
  v.push_back(keyOf(start)); id[v[0]] = 0; from.push_back({-1, 0, 0, 0}); dist.push_back(0); if (won(start)) finish(0, 0);
  size_t work = 0;
  for (size_t x = 0; x < v.size(); x++) {
    Pos p = posOf(v[x]); if (r.apart >= 0 && dist[x] >= r.apart && s.p.goal != "in") { r.whole = true; r.places = v.size(); return r; }
    for (int k : s.p.axes) for (int sign : {-1, 1}) {
      vector<unsigned> need(n); for (int i = 0; i < n; i++) need[i] = 1u << i; i64 g1 = g[k] ? g[k] : 1;
      for (auto& q : s.pairs) for (int w = 0; w < 2; w++) { int m = w ? q.j : q.i, o = w ? q.i : q.j; i64 u = p[q.j][k] - p[q.i][k], d = w ? sign : -sign; Box b; for (int a = 0; a < 3; a++) b.lo[a] = b.hi[a] = p[q.j][a] - p[q.i][a]; (d > 0 ? b.hi : b.lo)[k] = u + d * g1; if (!q.free(b)) need[m] |= 1u << o; }
      for (int z = 0; z < n; z++) for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (need[i] >> j & 1) need[i] |= need[j];
      vector<unsigned> gs; set<unsigned> seen; for (int i = 1; i < n; i++) if (!(need[i] & 1)) { vector<unsigned> add; for (unsigned y : gs) if (seen.insert(y | need[i]).second) add.push_back(y | need[i]); if (seen.insert(need[i]).second) add.push_back(need[i]); gs.insert(gs.end(), add.begin(), add.end()); }
      for (unsigned y : gs) { Pos q = p; for (i64 step = 1;; step++) {
          i64 reach = 0; for (auto& h : s.pairs) { int m = ((int)(y >> h.j & 1) - (int)(y >> h.i & 1)) * sign; if (!m) continue; i64 u = q[h.j][k] - q[h.i][k]; int pl = h.place(k, u); reach = max(reach, m > 0 ? (pl < h.n[k] - 1 ? h.c[k].back() - u : 0) : (pl > 0 ? u - h.c[k][0] : 0)); }
          if (reach == 0) { bool clear = true; for (auto& h : s.pairs) { int m = ((int)(y >> h.j & 1) - (int)(y >> h.i & 1)) * sign; if (!m) continue; Box b; for (int a = 0; a < 3; a++) b.lo[a] = b.hi[a] = q[h.j][a] - q[h.i][a]; if (m > 0) b.hi[k] = INF; else b.lo[k] = -INF; clear &= h.free(b); } if (clear && r.apart < 0) { r.apart = dist[x] + 1; if (s.p.goal != "in") { finish((int)x, dist[x]); Slide m; m.axis = k; m.by = sign > 0 ? INF : -INF; for (int i = 0; i < n; i++) if (y >> i & 1) m.parts.push_back(i); r.way.push_back(m); r.moves = r.apart; } } break; }
          bool ok = true; for (auto& h : s.pairs) { int m = ((int)(y >> h.j & 1) - (int)(y >> h.i & 1)) * sign; if (!m) continue; Box b; for (int a = 0; a < 3; a++) b.lo[a] = b.hi[a] = q[h.j][a] - q[h.i][a]; if (m > 0) b.hi[k] += g1; else b.lo[k] -= g1; if (!h.free(b)) { ok = false; break; } }
          if (!ok) break;
          for (int i = 0; i < n; i++) if (y >> i & 1) q[i][k] += sign * g1;
          if (++work > 200 * most) { r.places = v.size(); return r; }
          Key z = keyOf(q); auto it = id.emplace(z, (int)v.size()); if (!it.second) continue; v.push_back(z); from.push_back({(int)x, y, k, sign * step * g1}); dist.push_back(dist[x] + 1); if (r.moves < 0 && won(q)) finish((int)v.size() - 1, dist.back());
        } }
    }
    if (v.size() > most) { r.places = v.size(); return r; }
  }
  r.whole = true; r.places = v.size(); return r;
}

// ---------------------------------------------------------------- certificates, see CERTIFICATE.md

static string word(i64 x) { return x >= BIG ? "inf" : x <= -BIG ? "-inf" : to_string(x); }
static void writeHead(ostream& f, const Problem& p, const Pos& start, i64 S, i64 E, bool possible) {
  f << "boxes-certificate 1\n"; if (S != 1 || E) f << "# scale " << S << " shrink " << E << "\n";
  f << "free " << p.axes.size(); for (int k : p.axes) f << " " << k; f << "\nparts " << p.N() << "\n";
  for (int i = 0; i < p.N(); i++) { f << "part " << p.name[i] << " " << p.box[i].size() << "\n"; for (auto& b : p.box[i]) f << b.lo[0] << " " << b.lo[1] << " " << b.lo[2] << " " << b.hi[0] << " " << b.hi[1] << " " << b.hi[2] << "\n"; }
  f << "start\n"; for (int i = 1; i < p.N(); i++) f << start[i][0] << " " << start[i][1] << " " << start[i][2] << "\n";
  f << "goal " << p.goal; if (p.goal == "out") { f << " " << p.out.size(); for (int g : p.out) f << " " << g; } if (p.goal == "in") { f << " " << p.in.size(); for (auto& w : p.in) f << "\n" << w.part << " " << w.axis << " " << word(w.lo) << " " << word(w.hi); }
  f << "\nanswer " << (possible ? "possible" : "impossible") << "\n";
}
struct Prover {
  const Space& s; ostream& f; unordered_map<int, int> idx; vector<vector<Ineq>> rooms; vector<Ineq> list; size_t base = 0; size_t nodes = 0;
  Prover(const Space& s, ostream& f) : s(s), f(f) {}
  // Cheapest chain of listed inequalities from i to j. Empty if there is none.
  vector<int> chain(int k, int i, int j, size_t lo) const {
    vector<i64> d(s.n, INF); vector<int> by(s.n, -1); d[i] = 0; vector<int> r;
    for (int round = 0; round < s.n; round++) { bool ch = false; for (size_t x = lo; x < list.size(); x++) { auto& q = list[x]; if (q.k == k && d[q.i] < BIG && d[q.i] + q.c < d[q.j]) { d[q.j] = d[q.i] + q.c; by[q.j] = (int)x; ch = true; } } if (!ch) break; }
    if (d[j] >= BIG) return r;
    for (int y = j; y != i;) { r.push_back(by[y]); y = list[by[y]].i; } reverse(r.begin(), r.end()); return r;
  }
  void numbers(const vector<int>& c) { f << c.size(); for (int x : c) f << " " << x; }
  // Adds an inequality. Writes a contradiction and returns false if nothing is left.
  bool push(const Ineq& q, Sys& w, Sys& a) { bool ok = true; if (w.at(q.k, q.j, q.i) < BIG && w.at(q.k, q.j, q.i) + q.c < 0) { auto c = chain(q.k, q.j, q.i, 0); c.insert(c.begin(), (int)list.size()); f << "N "; numbers(c); f << "\n"; nodes++; ok = false; } list.push_back(q); if (ok) { w.add(q.k, q.i, q.j, q.c); a.add(q.k, q.i, q.j, q.c); } return ok; }
  void prove(int v, const Sys& w, const Sys& a) {
    const auto& x = s.node[v]; if (x.state & 4) { f << "R " << idx.at(v) << "\n"; nodes++; return; }
    const Pair& q = s.pairs[x.pair]; Sys full = s.system(v); Box b = full.range(q.i, q.j); vector<vector<Ineq>> need(x.kids);
    for (int c = 0; c < x.kids; c++) { const Box& y = q.cells[s.node[x.first + c].cell]; for (int k : s.p.axes) { if (y.hi[k] < b.hi[k]) need[c].push_back({k, q.i, q.j, y.hi[k]}); if (y.lo[k] > b.lo[k]) need[c].push_back({k, q.j, q.i, -y.lo[k]}); } }
    split(v, q, need, w, a);
  }
  Ineq side(const Pair& q, const Wall& o, int t) const { int k = t / 2; return t & 1 ? Ineq{k, q.i, q.j, o.o.lo[k]} : Ineq{k, q.j, q.i, -o.o.hi[k]}; }
  void split(int v, const Pair& q, const vector<vector<Ineq>>& need, const Sys& w, const Sys& a) {
    for (size_t c = 0; c < need.size(); c++) {
      bool ok = true; for (auto& y : need[c]) ok &= a.at(y.k, y.i, y.j) <= y.c; if (!ok) continue;
      size_t old = list.size(); for (auto& y : need[c]) { bool have = false; for (size_t z = base; z < list.size(); z++) have |= list[z].k == y.k && list[z].i == y.i && list[z].j == y.j && list[z].c <= y.c; if (have) continue; auto ch = chain(y.k, y.i, y.j, base); i64 sum = 0; for (int z : ch) sum += list[z].c; f << "D "; numbers(ch); f << "\n"; nodes++; list.push_back({y.k, y.i, y.j, sum}); }
      prove(s.node[v].first + (int)c, w, a); list.resize(old); return;
    }
    Box ra = a.range(q.i, q.j), rw = w.range(q.i, q.j); int best = -1, fewest = 99; bool hits = false;
    for (size_t o = 0; o < q.walls.size(); o++) {
      const Box& z = q.walls[o].o; bool open = true; for (int k = 0; k < 3; k++) open &= ra.hi[k] > z.lo[k] && ra.lo[k] < z.hi[k]; if (!open) continue;
      bool touch = true; for (int k = 0; k < 3; k++) touch &= rw.hi[k] >= z.lo[k] && rw.lo[k] <= z.hi[k];
      int m = 0; bool useful = false; for (int k : s.p.axes) { bool x1 = rw.hi[k] >= z.hi[k], x2 = rw.lo[k] <= z.lo[k]; m += x1 + x2; for (auto& l : need) for (auto& y : l) if (y.k == k) useful |= (x2 && y.i == q.i && y.c == z.lo[k]) || (x1 && y.i == q.j && y.c == -z.hi[k]); }
      int score = 2 * m + !useful + (touch ? 0 : 20); if (score < fewest) { fewest = score; best = (int)o; hits = touch; }
    }
    if (best >= 0 && hits) {
      const Wall& o = q.walls[best]; f << "B " << q.i << " " << o.a << " " << q.j << " " << o.b << "\n"; nodes++;
      for (int k : s.p.axes) for (int t = 2 * k; t < 2 * k + 2; t++) { size_t old = list.size(); Sys w2 = w, a2 = a; if (push(side(q, o, t), w2, a2)) split(v, q, need, w2, a2); list.resize(old); }
      return;
    }
    // Everything near is free. Cut along a face of a cell that this room meets.
    Ineq cut{-1, 0, 0, 0}; size_t least = SIZE_MAX;
    for (size_t c = 0; c < need.size(); c++) { const Box& y = q.cells[s.node[s.node[v].first + c].cell]; if (!meets(y, rw)) continue; if (need[c].size() < least) for (auto& z : need[c]) if (a.at(z.k, z.i, z.j) > z.c) { least = need[c].size(); cut = z; break; } }
    if (cut.k < 0) fail("internal: no cut for a certificate");
    f << "C " << cut.k << " " << cut.i << " " << cut.j << " " << cut.c << "\n"; nodes++;
    for (int t = 0; t < 2; t++) { size_t old = list.size(); Sys w2 = w, a2 = a; Ineq z = t ? Ineq{cut.k, cut.j, cut.i, -cut.c} : cut; if (push(z, w2, a2)) split(v, q, need, w2, a2); list.resize(old); }
  }
  void run() {
    for (size_t r = 0; r < s.room.size(); r++) { idx[s.room[r].node] = (int)r; rooms.push_back(facesOf(s, s.room[r].node)); }
    f << "rooms " << s.room.size() << "\n";
    for (size_t r = 0; r < s.room.size(); r++) {
      f << "room " << rooms[r].size() << "\n"; for (auto& q : rooms[r]) f << q.k << " " << q.i << " " << q.j << " " << q.c << "\n";
      list = rooms[r]; base = list.size(); Sys w = s.system(s.room[r].node);
      if (s.p.goal == "out") { bool done = false; for (int g : s.p.out) for (int j = 0; j < s.n && !done; j++) if (j != g && s.room[r].group[j] == s.room[r].group[g]) { f << "bounded " << g << " " << j; for (int k : s.p.axes) { f << " "; numbers(chain(k, g, j, 0)); f << " "; numbers(chain(k, j, g, 0)); } f << "\n"; done = true; } if (!done) fail("internal: goal room in an impossible answer"); }
      if (s.p.goal == "in") { vector<Ineq> all; for (auto& x : s.p.in) { all.push_back({x.axis, 0, x.part, x.hi}); all.push_back({x.axis, x.part, 0, x.lo <= -BIG ? INF : -x.lo}); } Sys z = w; bool hit = false; f << "goal "; for (auto& q : all) { if (q.c >= BIG) { q.k = -1; list.push_back(q); continue; } Sys d = z; if (!push(q, z, d)) { hit = true; break; } } if (!hit) fail("internal: goal room in an impossible answer"); list.resize(base); }
      f << "tree\n"; prove(0, w, s.whole());
    }
  }
};

// ---------------------------------------------------------------- output

static string frac(i64 x, i64 S) { if (x >= BIG) return "\"inf\""; if (x <= -BIG) return "\"-inf\""; i64 g = std::gcd(llabs(x), S); if (S / g == 1) return to_string(x / g); return "\"" + to_string(x / g) + "/" + to_string(S / g) + "\""; }
static string posJson(const Problem& p, const Pos& t, i64 S) { string r = "{"; for (int i = 1; i < p.N(); i++) r += string(i > 1 ? "," : "") + "\"" + p.name[i] + "\":[" + frac(t[i][0], S) + "," + frac(t[i][1], S) + "," + frac(t[i][2], S) + "]"; return r + "}"; }
static string namesJson(const Problem& p, const vector<int>& v) { string r = "["; for (size_t i = 0; i < v.size(); i++) r += string(i ? "," : "") + "\"" + p.name[v[i]] + "\""; return r + "]"; }
static string slidesJson(const Problem& p, const vector<Slide>& w, i64 S) { string r = "["; for (size_t i = 0; i < w.size(); i++) r += string(i ? "," : "") + "{\"parts\":" + namesJson(p, w[i].parts) + ",\"axis\":\"" + string(1, "xyz"[w[i].axis]) + "\",\"by\":" + frac(w[i].by, S) + "}"; return r + "]"; }
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }

int main(int argc, char** argv) {
  if (argc < 2) fail("usage: boxes PROBLEM [--gap E/S] [--critical] [--map N] [--certificate FILE] [--limit ROOMS] [--ladder LO HI STEPS]");
  ifstream in(argv[1]); if (!in) fail("cannot read the problem"); Problem p = readProblem(in);
  i64 S = 1, E = 0; bool critical = false; string cert; size_t map = 0; i64 lo = 0, hi = 0; int steps = 0;
  for (int i = 2; i < argc; i++) { string a = argv[i]; auto next = [&]() { if (++i >= argc) fail(a + " needs a value"); return string(argv[i]); };
    if (a == "--gap") { string g = next(); size_t c = g.find('/'); E = stoll(g.substr(0, c)); if (c != string::npos) S = stoll(g.substr(c + 1)); }
    else if (a == "--critical") critical = true; else if (a == "--map") map = stoull(next()); else if (a == "--certificate") cert = next(); else if (a == "--limit") gLimit = stoull(next()); else if (a == "--ladder") { lo = stoll(next()); hi = stoll(next()); steps = stoi(next()); } else fail("unknown option " + a); }
  if (p.N() > 63) fail("at most 63 parts"); double t0 = now(); string o = "{";
  auto put = [&](const string& k, const string& v) { o += (o.size() > 1 ? ",\n\"" : "\n\"") + k + "\":" + v; };
  Problem q; Pos st; Answer a = decideAt(p, S, E, true, &q, &st);
  if (a.status == -2) { put("legal_start", "false"); put("solvable", "false"); printf("%s\n}\n", o.c_str()); return 0; }
  const char* says = a.status == 1 ? "true" : a.status == 0 ? "false" : "null";
  put(p.goal == "none" ? "comes_apart" : "solvable", says); put("decision", "{\"rooms\":" + to_string(a.rooms) + ",\"tree\":" + to_string(a.nodes) + ",\"phases\":" + to_string(a.phases) + ",\"seconds\":" + to_string(a.sec) + "}");
  if (a.status == 1) {
    vector<Slide> w; for (size_t i = 0; i + 1 < a.path.size(); i++) { auto z = slides(a.path[i], a.path[i + 1]); w.insert(w.end(), z.begin(), z.end()); } w = joined(w);
    string z = "["; for (size_t i = 0; i < a.path.size(); i++) z += (i ? "," : "") + posJson(q, a.path[i], S); put("path", z + "]"); put("path_slides", slidesJson(q, w, S)); if (!a.dir.empty()) put("leaves_along", posJson(q, a.dir, 1));
  } else if (a.status == 0) put("stuck_parts", namesJson(q, a.blocked));
  Sys from(q.N(), q.fr); vector<Ineq> sf; from.addPoint(st, q.fr); startSides(p, S, 0, sf);
  if (!cert.empty() && a.status >= 0) {
    ofstream f(cert);
    if (a.status == 1 && p.goal != "none") { writeHead(f, q, st, S, E, true); f << "path " << a.path.size() - 1 << "\n"; for (size_t i = 1; i < a.path.size(); i++) { for (int j = 1; j < q.N(); j++) f << a.path[i][j][0] << " " << a.path[i][j][1] << " " << a.path[i][j][2] << "  "; f << "\n"; } f << "end " << p.goal << "\n"; if (p.goal == "out") { for (int j = 1; j < q.N(); j++) f << a.dir[j][0] << " " << a.dir[j][1] << " " << a.dir[j][2] << "  "; f << "\n"; } }
    if (a.status == 0 && p.goal != "none") { Problem u = selection(q, a.blocked); Sys z(u.N(), u.fr); z.addPoint(u.start, u.fr); Space s(u, z); s.limit = gLimit; s.throughSplits = true; s.search(); writeHead(f, u, u.start, S, E, false); Prover v(s, f); v.run(); f.flush(); put("certificate", "{\"rooms\":" + to_string(s.room.size()) + ",\"tree_nodes\":" + to_string(v.nodes) + ",\"bytes\":" + to_string((long long)f.tellp()) + "}"); }
  }
  i64 tight = -1; Same same;
  if (map) {
    Space s(q, from); s.limit = gLimit; s.throughSplits = p.goal == "in"; s.search(); int split = 0, goal = 0; for (auto& r : s.room) { split += r.split; goal += r.goal; }
    if (s.room.size() > s.limit) put("rooms", "null");
    else {
      put("rooms", to_string(s.room.size())); put("exits", to_string(split)); put("goal_rooms", to_string(goal)); put("room_seconds", to_string(now() - t0));
      if (E == 0 && S == 1) { same = sameUntil(s, from, sf, 2, 2 * reachOf(q), 3000000); if (same.whole) { tight = same.E; put("same_map_when_faces_grow_by", frac(tight, 2)); put("meetings", to_string(same.links)); } }
    }
    // stops and fewest slides, for the tight version when its map is the same
    i64 S2 = 2 * S, E2 = 2 * E; if (tight > 0) { S2 = 2; E2 = -tight; } S2 *= 2; E2 *= 2; Problem g = scaled(p, S2, E2); g.emptyBase = g.box[0].empty(); Sys h; Pos t2; if (!startSet(p, S2, E2, h, t2, g)) fail("internal: tight start");
    Space u(g, h); u.search(); Glide l = fewest(u, t2, map); if (!l.whole && l.moves < 0) put("fewest_slides", "null"); else put("fewest_slides", l.moves < 0 ? "null" : to_string(l.moves));
    put("grid", "{\"places\":" + to_string(l.places) + ",\"whole\":" + (l.whole ? "true" : "false") + ",\"pitch\":[" + frac(l.pitch[0], S2) + "," + frac(l.pitch[1], S2) + "," + frac(l.pitch[2], S2) + "],\"fewest_until_apart\":" + to_string(l.apart) + ",\"slides\":" + slidesJson(g, l.way, S2) + "}");
    Stops c = corners(u, t2, map); put("map_of", tight > 0 ? "\"tight version\"" : "\"parts as given\""); put("corners", to_string(c.corners)); put("stops_listed", c.whole ? "true" : "false");
    if (c.whole) {
      string z = "["; int m = 0; for (size_t i = 0; i < c.at.size(); i++) if (c.stop[i]) { z += (m++ ? ",\n" : "") + string("{\"id\":") + to_string(i) + ",\"shift\":" + posJson(g, c.at[i], S2) + "}"; } put("stops", z + "]"); put("stop_count", to_string(m));
      // Join slides that pass through corners which are no stops.
      z = "["; m = 0; vector<vector<int>> at(c.at.size()); for (size_t e = 0; e < c.link.size(); e++) { at[c.link[e].a].push_back((int)e); at[c.link[e].b].push_back((int)e); } int wide = 0;
      for (size_t e0 = 0; e0 < c.link.size(); e0++) { auto& e = c.link[e0]; if (e.freedom != 1) { wide++; continue; } if (!c.stop[e.a]) continue; int cur = (int)e0, y = e.b; i64 by = e.by; while (!c.stop[y]) { int nx = -1; for (int x : at[y]) if (c.link[x].a == y && c.comp[c.at.size() + x] == c.comp[c.at.size() + cur]) nx = x; if (nx < 0) break; cur = nx; by += c.link[nx].by; y = c.link[nx].b; } vector<int> ps; for (int i = 0; i < g.N(); i++) if (e.group >> i & 1) ps.push_back(i); z += (m++ ? ",\n" : "") + string("{\"a\":") + to_string(e.a) + ",\"b\":" + to_string(y) + ",\"parts\":" + namesJson(g, ps) + ",\"dir\":\"+" + "xyz"[e.axis] + "\",\"by\":" + frac(by, S2) + "}"; }
      put("links", z + "]"); put("link_count", to_string(m)); put("slides_inside_areas", to_string(wide));
    }
  }
  if (critical) {
    // Every critical gap is minus a sum of bounds over at most N inequalities, divided by the sum of their weights. With this scale it is whole.
    i64 T = 2; bool even = true; for (i64 w : p.weight) even &= w == 1; int top = even ? p.N() : 2 * p.N(); for (int i = 2; i <= top; i++) T = std::lcm(T, (i64)(even ? 2 * i : i)); if (T > (i64)1e12) fail("too many parts for exact critical gaps");
    i64 thin = INF; for (auto& b : p.box) for (auto& x : b) for (int k = 0; k < 3; k++) if (p.fr[k]) thin = min(thin, x.hi[k] - x.lo[k]);
    int solves = 0; double tc = now(); auto ok = [&](i64 e) { solves++; return decideAt(p, T, e, false).status; };
    i64 bad = -reachOf(p) * T * 2, good = thin * T / 2 - 1; if (ok(good) != 1) put("critical", "{\"solvable_from\":null,\"searched_up_to\":" + frac(thin, 2) + "}");
    else { while (good - bad > 1) { i64 m = bad + (good - bad) / 2; (ok(m) == 1 ? good : bad) = m; } i64 fb = -reachOf(p) * T * 2, fg = 0; auto fits = [&](i64 e) { Sys s; Pos t; return startSet(p, T, e, s, t, scaled(p, T, e)); }; while (fg - fb > 1) { i64 m = fb + (fg - fb) / 2; (fits(m) ? fg : fb) = m; }
      put("critical", "{\"solvable_from\":" + frac(good, T) + ",\"start_fits_from\":" + frac(fg, T) + ",\"solves\":" + to_string(solves) + ",\"seconds\":" + to_string(now() - tc) + "}"); }
  }
  if (steps) {
    string z = "["; for (int i = 0; i <= steps; i++) { i64 e = lo * steps + (hi - lo) * i; Problem g = scaled(p, steps, e); g.emptyBase = g.box[0].empty(); Sys h; Pos t2; string r = "null", w = "false"; if (startSet(p, steps, e, h, t2, g)) { Space s(g, h); s.limit = gLimit; s.throughSplits = p.goal == "in"; s.search(); r = to_string(s.room.size()); w = s.found >= 0 || (p.goal == "none" && s.firstSplit >= 0) ? "true" : "false"; } z += (i ? ",\n" : "") + string("{\"gap\":") + frac(e, steps) + ",\"rooms\":" + r + ",\"reaches_goal_in_first_phase\":" + w + "}"; } put("ladder", z + "]");
  }
  put("seconds", to_string(now() - t0)); printf("%s\n}\n", o.c_str());
}
