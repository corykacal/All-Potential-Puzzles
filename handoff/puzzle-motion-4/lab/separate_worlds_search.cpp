// All machines with three bars of a, b, c places (a*b*c <= 32) and rules on pairs.
// Prints the largest number of pieces, the same if every piece has at least two poses, the number of
// sets of legal poses in which one piece shows every allowed pair while another piece exists with the
// largest number of poses outside it, and the number of sets that fall into two equal halves in which
// every bar visits all its places. Statements: research/bars/separate_worlds.md.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned U;
int main(int argc, char **argv) {
  if (argc < 4) return 1;
  int a = atoi(argv[1]), b = atoi(argv[2]), c = atoi(argv[3]), N = a * b * c;
  if (N > 32) return 1;
  auto id = [&](int x, int y, int z) { return (x * b + y) * c + z; };
  vector<U> near(N, 0), XY(1 << (a * b)), XZ(1 << (a * c)), YZ(1 << (b * c));
  vector<unsigned long long> shows(N);
  vector<U> at(a + b + c, 0);
  for (int x = 0; x < a; x++) for (int y = 0; y < b; y++) for (int z = 0; z < c; z++) {
    int i = id(x, y, z);
    auto join = [&](int j) { near[i] |= 1u << j; near[j] |= 1u << i; };
    if (x + 1 < a) join(id(x + 1, y, z));
    if (y + 1 < b) join(id(x, y + 1, z));
    if (z + 1 < c) join(id(x, y, z + 1));
    shows[i] = 1ull << (x * b + y) | 1ull << (a * b + x * c + z) | 1ull << (a * b + a * c + y * c + z);
    at[x] |= 1u << i; at[a + y] |= 1u << i; at[a + b + z] |= 1u << i;
  }
  for (size_t m = 0; m < XY.size(); m++) for (int i = 0; i < N; i++) if (m >> (i / c) & 1) XY[m] |= 1u << i;
  for (size_t m = 0; m < XZ.size(); m++) for (int i = 0; i < N; i++) if (m >> (i / (b * c) * c + i % c) & 1) XZ[m] |= 1u << i;
  for (size_t m = 0; m < YZ.size(); m++) for (int i = 0; i < N; i++) if (m >> (i % (b * c)) & 1) YZ[m] |= 1u << i;
  auto piece = [&](U S) {
    U part = S & -S, edge = part;
    while (edge) {
      U next = 0;
      for (U t = edge; t; t &= t - 1) next |= near[__builtin_ctz(t)];
      edge = next & S & ~part; part |= edge;
    }
    return part;
  };
  auto shadow = [&](U S) { unsigned long long h = 0; for (; S; S &= S - 1) h |= shows[__builtin_ctz(S)]; return h; };
  auto visits = [&](U S) { for (U m : at) if (!(S & m)) return false; return true; };
  int most = 0, moving = 0, outside = 0;
  set<U> alike, halves;
  for (U p : XY) for (U q : XZ) {
    U pq = p & q;
    if (!pq) continue;
    for (U r : YZ) {
      U S = pq & r, part[32];
      if (!S) continue;
      int n = 0, small = 99;
      for (U R = S; R; R &= ~part[n++]) { part[n] = piece(R); small = min(small, __builtin_popcount(part[n])); }
      most = max(most, n);
      if (small > 1) moving = max(moving, n);
      if (n == 1) continue;
      unsigned long long all = shadow(S);
      for (int i = 0; i < n; i++) if (shadow(part[i]) == all) { alike.insert(S); outside = max(outside, __builtin_popcount(S & ~part[i])); }
      if (n == 2 && __builtin_popcount(part[0]) == __builtin_popcount(part[1]) && visits(part[0]) && visits(part[1])) halves.insert(S);
    }
  }
  printf("pieces %d, all with two poses or more %d, one piece shows everything %zu (outside it at most %d), equal halves %zu\n",
         most, moving, alike.size(), outside, halves.size());
}
