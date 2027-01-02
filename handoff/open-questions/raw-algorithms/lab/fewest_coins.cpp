// Fewest coins for the puzzle in which every position leads to every other one in one press,
// when every press turns over exactly one coin.
// Usage: fewest_coins POSITIONS COINS
// Searches all ways to give some of the 2^COINS coin settings one of POSITIONS names such that
// every named setting has, for each other name, a neighbour with that name. Prints one way or NONE.
#include <cstdio>
#include <cstdlib>
#include <vector>
int P, C, M; long long nodes = 0;
typedef unsigned char u8;
std::vector<u8> dom, val; // dom: bit 0 is "not used", bit k is name k-1. val: 0 open, else value+1
bool solve(std::vector<u8> dom, std::vector<u8> val) {
  nodes++;
  for (;;) {
    int best = 99, bv = -1, bd = -1; bool changed = false;
    for (int v = 0; v < M; v++) {
      if (!dom[v]) return false;
      if (val[v] < 2) continue;           // open or not used
      for (int d = 1; d <= P; d++) {
        if (d == val[v] - 1) continue;
        int count = 0, last = -1; bool have = false;
        for (int i = 0; i < C; i++) {
          int u = v ^ (1 << i);
          if (val[u] == d + 1) { have = true; break; }
          if (!val[u] && (dom[u] >> d & 1)) { count++; last = u; }
        }
        if (have) continue;
        if (!count) return false;
        if (count == 1) { dom[last] = 1 << d; val[last] = d + 1; changed = true; break; }
        if (count < best) { best = count; bv = v; bd = d; }
      }
      if (changed) break;
    }
    if (changed) continue;
    if (bv < 0) { ::val = val; return true; }
    for (int i = 0; i < C; i++) {
      int u = bv ^ (1 << i);
      if (val[u] || !(dom[u] >> bd & 1)) continue;
      auto d2 = dom; auto v2 = val;
      d2[u] = 1 << bd; v2[u] = bd + 1;
      if (solve(d2, v2)) return true;
      dom[u] &= ~(1 << bd);
      if (!dom[u]) return false;
      if (dom[u] == 1) val[u] = 1;
    }
    return false;
  }
}
int main(int n, char** a) {
  P = atoi(a[1]); C = atoi(a[2]); M = 1 << C;
  dom.assign(M, (1 << (P + 1)) - 1); val.assign(M, 0);
  dom[0] = 2; val[0] = 2;
  // the first P-1 coins may be ordered such that coin i leads to name i+1
  for (int i = 0; i + 1 < P && i < C; i++) { dom[1 << i] = 1 << (i + 2); val[1 << i] = i + 3; }
  if (P - 1 > C) { puts("NONE"); return 0; }
  if (solve(dom, val)) {
    printf("FOUND nodes=%lld\n", nodes);
    for (int v = 0; v < M; v++) printf("%d ", (int)val[v] ? val[v] - 2 : -1);
    puts("");
  } else printf("NONE nodes=%lld\n", nodes);
}
