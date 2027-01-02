// Least worst-case clicks of an adaptive reader that puts a marked wheel back.
// Usage: six_marks MARKS FIRST LAST all|gaps [show]
// "all" plays every asymmetric layout at every budget. "gaps" first drops layouts that break the
// two local constraints of research/travel/reader_bound.md and starts at the general lower bound.
// Output per line: sites, least cost, layouts played at that cost, layouts that attain it.
// Companion of research/travel/six_marks.md.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;
typedef array<uint64_t, 4> Set;  // settings, at most 256, so at most 128 sites
const int NEVER = 10000;
int n, k, H, g[16];
bool every;
vector<Set> wet;      // wet[o+H]: settings that show a mark at displacement o
vector<short> memo;
vector<vector<int>> wins;
long played;

static Set meet(const Set &a, const Set &b, bool in) {
  Set r;
  for (int i = 0; i < 4; i++) r[i] = a[i] & (in ? b[i] : ~b[i]);
  return r;
}
static int count(const Set &a) {
  int c = 0;
  for (auto w : a) c += __builtin_popcountll(w);
  return c;
}
static int lowest(const Set &a) {
  for (int i = 0; i < 4; i++) if (a[i]) return 64 * i + __builtin_ctzll(a[i]);
  return -1;
}
// Settings alive after seeing displacements -l..r, standing at the end named by `right`.
// They are determined by any one member and the interval, so the lowest member indexes the memo.
int cost(const Set &s, int l, int r, int right) {
  if (count(s) <= 1) return right ? r : l;
  if (l + r >= H) return NEVER;
  short &m = memo[((lowest(s) * (H + 1) + l) * (H + 1) + r) * 2 + right];
  if (m >= 0) return m;
  int best = NEVER;
  for (int turn = 0; turn < 2; turn++) {
    int to = turn ? !right : right, step = turn ? l + r + 1 : 1;
    if (step >= best) continue;
    int L = l + !to, R = r + to;
    const Set &w = wet[(to ? R : -L) + H];
    int a = cost(meet(s, w, true), L, R, to);
    if (step + a >= best) continue;
    best = min(best, step + max(a, cost(meet(s, w, false), L, R, to)));
  }
  return m = best;
}
bool attains() {
  vector<char> mark(n, 0);
  for (int i = 0, x = 0; i < k; x += g[i++]) mark[x] = 1;
  wet.assign(2 * H + 1, Set{});
  for (int o = -H; o <= H; o++)
    for (int i = 0; i < n; i++) {
      if (mark[((i + o) % n + n) % n]) wet[o + H][i >> 6] |= 1ull << (i & 63);
      int j = i + n;
      if (mark[((i - o) % n + n) % n]) wet[o + H][j >> 6] |= 1ull << (j & 63);
    }
  memo.assign((size_t)4 * n * (H + 1) * (H + 1), -1);
  Set full{};
  for (int i = 0; i < 2 * n; i++) full[i >> 6] |= 1ull << (i & 63);
  for (int b = 0; b < 2; b++)
    if (cost(meet(full, wet[H], b), 0, 0, 1) > 2 * H) return false;
  return true;
}
bool leader() {  // least form of its class, and no symmetry
  int same = 0;
  for (int d = 0; d < 2; d++)
    for (int s = 0; s < k; s++) {
      int c = 0;
      for (int i = 0; i < k && !c; i++) {
        int y = d ? g[(s - i + k) % k] : g[(s + i) % k];
        c = (y > g[i]) - (y < g[i]);
      }
      if (c < 0) return false;
      same += c == 0;
    }
  return same == 1;
}
bool fits(int u, int d, int v) {
  int a = min(u, v), b = max(u, v);
  return every || d + a < H + 1 || (d + a == H + 1 && d > b);
}
void fill(int i, int rest) {
  if (i == k - 1) {
    g[i] = rest;
    if (rest < g[0]) return;
    for (int j = 0; j < k; j++) if (!fits(g[(j + k - 1) % k], g[j], g[(j + 1) % k])) return;
    if (!leader()) return;
    played++;
    if (attains()) wins.push_back(vector<int>(g, g + k));
    return;
  }
  int top = min(every ? n : H, rest - g[0] * (k - 1 - i));
  for (g[i] = g[0]; g[i] <= top; g[i]++)
    if (i < 2 || fits(g[i - 2], g[i - 1], g[i])) fill(i + 1, rest - g[i]);
}
int main(int c, char **v) {
  if (c < 5) return 1;
  k = atoi(v[1]);
  every = !strcmp(v[4], "all");
  for (n = atoi(v[2]); n <= atoi(v[3]); n++) {
    int parts = 2 * k / 3;
    wins.clear();
    for (H = every ? 1 : max(1, (n + parts - 1) / parts - 1); 2 * H < n; H++) {
      played = 0;
      for (int a = 1; a * k <= n; a++) { g[0] = a; fill(1, n - a); }
      if (!wins.empty()) break;
    }
    if (wins.empty()) { printf("%d no route below a lap\n", n); continue; }
    printf("%d %d %ld %zu", n, 2 * H, played, wins.size());
    if (c > 5) for (auto &w : wins) {
      printf(" ");
      for (int i = 0; i < k; i++) printf("%d%s", w[i], i + 1 < k ? "," : "");
    }
    puts("");
    fflush(stdout);
  }
}
