// Fast core of grid_check.py. The same search in C++ for large puzzles.
//   g++ -O2 -std=c++17 -o grid_core grid_check.cpp
// Input on stdin, written by grid_check.py:
//   n cells-of-part-0 ... , start of every part, limit, goal boxes, mode
// Part 0 stands still. Output is one line of JSON.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
typedef array<int, 3> V;
static const int MAX = 20;
int n;
vector<V> cells[MAX];
int lo[MAX][3], hi[MAX][3];
struct Table { int lo[3], size[3]; vector<char> hit; } table_[MAX][MAX];
struct State {
  signed char t[MAX][3];
  bool operator==(const State& o) const { return !memcmp(t, o.t, 3 * n); }
};
struct Hash {
  size_t operator()(const State& s) const {
    uint64_t h = 1469598103934665603ull;
    for (int i = 3; i < 3 * n; i++) h = (h ^ (unsigned char)((const char*)s.t)[i]) * 1099511628211ull;
    return h ^ (h >> 29);
  }
};
bool overlap(int i, int j, const signed char* a, const signed char* b) {
  const Table& T = table_[i][j];
  int k = 0;
  for (int d = 0; d < 3; d++) {
    int u = b[d] - a[d] - T.lo[d];
    if (u < 0 || u >= T.size[d]) return false;
    k = k * T.size[d] + u;
  }
  return T.hit[k];
}
bool apart(const State& s) {
  for (int k = 0; k < 3; k++) {
    pair<int, int> p[MAX];
    for (int i = 0; i < n; i++) p[i] = {lo[i][k] + s.t[i][k], hi[i][k] + s.t[i][k]};
    sort(p, p + n);
    int end = p[0].second;
    for (int i = 1; i < n; i++) {
      if (p[i].first >= end) return true;
      end = max(end, p[i].second);
    }
  }
  return false;
}
bool clear_of(int i, const State& s) {
  for (int k = 0; k < 3; k++) {
    bool a = true, b = true;
    for (int j = 0; j < n; j++) if (j != i) {
      if (lo[j][k] + s.t[j][k] < hi[i][k] + s.t[i][k]) a = false;
      if (hi[j][k] + s.t[j][k] > lo[i][k] + s.t[i][k]) b = false;
    }
    if (a || b) return true;
  }
  return false;
}
// smallest groups for one direction, as bit masks without part 0
void groups(const State& s, int k, int e, vector<uint32_t>& out) {
  uint32_t push[MAX];
  for (int i = 0; i < n; i++) {
    signed char m[3] = {s.t[i][0], s.t[i][1], s.t[i][2]};
    m[k] += e;
    push[i] = 0;
    for (int j = 0; j < n; j++) if (j != i && overlap(i, j, m, s.t[j])) push[i] |= 1u << j;
  }
  out.clear();
  for (int i = 1; i < n; i++) {
    uint32_t g = 1u << i, done = 0;
    while (g & ~done) {
      int j = __builtin_ctz(g & ~done);
      done |= 1u << j;
      g |= push[j];
      if (g & 1) break;
    }
    if (!(g & 1)) out.push_back(g);
  }
  sort(out.begin(), out.end());
  out.erase(unique(out.begin(), out.end()), out.end());
}
State moved(const State& s, uint32_t g, int k, int e) {
  State r = s;
  for (; g; g &= g - 1) r.t[__builtin_ctz(g)][k] += e;
  return r;
}
bool legal(const State& s) {
  for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if (overlap(i, j, s.t[i], s.t[j])) return false;
  return true;
}
int has_goal;
int g_lo[MAX][3], g_hi[MAX][3];
bool at_goal(const State& s) {
  for (int i = 0; i < n; i++) for (int k = 0; k < 3; k++) if (s.t[i][k] < g_lo[i][k] || s.t[i][k] > g_hi[i][k]) return false;
  return true;
}
int main() {
  State start;
  memset(&start, 0, sizeof start);
  long limit;
  int mode;
  if (scanf("%d", &n) != 1 || n > MAX) return 1;
  for (int i = 0; i < n; i++) {
    int c; if (scanf("%d", &c) != 1) return 1;
    cells[i].resize(c);
    for (auto& v : cells[i]) if (scanf("%d %d %d", &v[0], &v[1], &v[2]) != 3) return 1;
    for (int k = 0; k < 3; k++) {
      lo[i][k] = 1 << 30; hi[i][k] = -(1 << 30);
      for (auto& v : cells[i]) { lo[i][k] = min(lo[i][k], v[k]); hi[i][k] = max(hi[i][k], v[k] + 1); }
    }
  }
  for (int i = 0; i < n; i++) for (int k = 0; k < 3; k++) { int v; if (scanf("%d", &v) != 1) return 1; start.t[i][k] = v; }
  if (scanf("%ld %d %d", &limit, &mode, &has_goal) != 3) return 1;
  if (has_goal) for (int i = 0; i < n; i++) for (int k = 0; k < 3; k++) if (scanf("%d %d", &g_lo[i][k], &g_hi[i][k]) != 2) return 1;
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (i != j) {
    Table& T = table_[i][j];
    for (int k = 0; k < 3; k++) { T.lo[k] = lo[i][k] - hi[j][k] + 1; T.size[k] = hi[i][k] - lo[j][k] - T.lo[k]; }
    T.hit.assign((size_t)T.size[0] * T.size[1] * T.size[2], 0);
    for (auto& a : cells[i]) for (auto& b : cells[j])
      T.hit[((size_t)(a[0] - b[0] - T.lo[0]) * T.size[1] + a[1] - b[1] - T.lo[1]) * T.size[2] + a[2] - b[2] - T.lo[2]] = 1;
  }
  if (!legal(start)) { printf("{\"error\":\"overlap at start\"}\n"); return 0; }
  vector<uint32_t> small;
  if (mode & 1) {   // whole component by unit steps
    unordered_map<State, int, Hash> seen;
    vector<State> order{start};
    seen.emplace(start, 0);
    long free_ = 0, links = 0; int goal = -1; bool full = true;
    if (has_goal && at_goal(start)) goal = 0;
    for (size_t q = 0; q < order.size(); q++) {
      State s = order[q];
      int d = seen[s];
      if (apart(s)) { free_++; continue; }
      for (int k = 0; k < 3; k++) for (int e = -1; e <= 1; e += 2) {
        groups(s, k, e, small);
        for (uint32_t g : small) {
          State r = moved(s, g, k, e);
          links++;
          if (seen.emplace(r, d + 1).second) {
            order.push_back(r);
            if (has_goal && goal < 0 && at_goal(r)) goal = d + 1;
          }
        }
      }
      if ((long)order.size() > limit) { full = false; break; }
    }
    printf("{\"placements\":%ld,\"single_group_links\":%ld,\"complete\":%s,\"falls_apart\":%s,\"unit_steps\":%d", (long)order.size() - free_, links, full ? "true" : "false", free_ ? "true" : "false", goal);
  } else printf("{\"complete\":false");
  if (mode & 2) {   // moves: one group glides any distance
    unordered_map<State, int, Hash> seen;
    vector<State> order{start};
    seen.emplace(start, 0);
    int level = apart(start) ? 0 : -1, goal = has_goal && at_goal(start) ? 0 : -1;
    vector<uint32_t> all;
    for (size_t q = 0; q < order.size() && (level < 0 || (has_goal && goal < 0)); q++) {
      State s = order[q];
      int d = seen[s];
      if (apart(s)) continue;
      for (int k = 0; k < 3; k++) for (int e = -1; e <= 1; e += 2) {
        groups(s, k, e, small);
        all.assign(1, 0);
        for (uint32_t g : small) { size_t m = all.size(); for (size_t i = 0; i < m; i++) all.push_back(all[i] | g); }
        sort(all.begin(), all.end());
        all.erase(unique(all.begin(), all.end()), all.end());
        for (uint32_t g : all) if (g) {
          State r = s;
          for (;;) {
            r = moved(r, g, k, e);
            if (!legal(r)) break;
            bool off = apart(r);
            if (seen.emplace(r, d + 1).second) {
              order.push_back(r);
              if (off && level < 0) level = d + 1;
              if (has_goal && goal < 0 && at_goal(r)) goal = d + 1;
            }
            if (off) break;
          }
        }
      }
      if ((long)order.size() > limit) break;
    }
    printf(",\"level\":%d,\"moves\":%d,\"glide_places\":%ld", level, goal, (long)order.size());
  }
  printf("}\n");
}
