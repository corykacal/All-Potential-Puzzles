// Second census, sharing no code or method with census.cpp.
// Orders grow by a new MINIMAL stage. They are stored as exact keys in tables.
// An order is discarded when deleting one stage leaves an order without an
// interval-preserving pair of lists. Every other order goes to a search that
// inserts the stages one at a time into two lists.
//
//   ./second N [parts]
//
// Output per size: orders with a plane, orders with a plane separating the
// minima, and minimal orders without a plane.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
typedef uint32_t W; typedef uint64_t K;
struct P { int n; W up[12]; };          // up[i] contains only labels above i

static void opposite(const P &p, W *dn) {
  for (int i = 0; i < p.n; i++) dn[i] = 0;
  for (int i = 0; i < p.n; i++) for (int j = i+1; j < p.n; j++) if (p.up[i] >> j & 1) dn[j] |= 1u << i;
}
static K pack(const P &p) {
  K k = 0; for (int i = 0; i < p.n; i++) k = k << (p.n-1-i) | p.up[i] >> (i+1); return k;
}
static P unpack(K k, int n) {
  P p; p.n = n;
  for (int i = n-1; i >= 0; i--) { int w = n-1-i; p.up[i] = (W)(k & ((1ull << w)-1)) << (i+1); k >>= w; }
  return p;
}
static K mix(K x) { x ^= x >> 31; x *= 0x7fb5d329728ea185ull; x ^= x >> 27; x *= 0x81dadef4bc2dd44dull; return x ^ x >> 33; }

// Least key over the labelings that list stages by class, a class being fixed
// by three rounds of neighborhood sums. Classes start with the number of
// stages below, so every such labeling is a linear extension.
struct Least {
  int n; W up[12], dn[12]; K cls[12]; int cell[12]; K best; int at[12]; 
  void go(int pos, W left, K key) {
    if (pos == n) { if (key < best) best = key; return; }
    // key holds, for each placed stage, its column of placed predecessors.
    K lo = ~0ull; W pick = 0;
    for (int v = 0; v < n; v++) if ((left >> v & 1) && cell[v] == cell[ordr[pos]]) {
      K col = 0; for (int i = 0; i < pos; i++) col = col << 1 | (dn[v] >> at[i] & 1);
      if (col < lo) lo = col, pick = 0;
      if (col == lo) pick |= 1u << v;
    }
    key = key << pos | lo;
    int rest = 0; for (int i = pos+1; i < n; i++) rest += i;
    if (best != ~0ull && key > best >> rest) return;
    for (int v = 0; v < n; v++) if (pick >> v & 1) {
      bool twin = false;
      for (int w = 0; w < v; w++) if ((pick >> w & 1) && up[w] == up[v] && dn[w] == dn[v]) twin = true;
      if (twin) continue;
      at[pos] = v; go(pos+1, left & ~(1u << v), key);
    }
  }
  int ordr[12];
  // The result is keyed by columns of predecessors, then repacked by rows.
  K run(const P &p) {
    n = p.n; for (int i = 0; i < n; i++) up[i] = p.up[i];
    opposite(p, dn);
    for (int v = 0; v < n; v++) cls[v] = mix(64*__builtin_popcount(dn[v]) + __builtin_popcount(up[v]) + 1);
    for (int r = 0; r < 3; r++) { K c[12];
      for (int v = 0; v < n; v++) { K a = 0, b = 0;
        for (int w = 0; w < n; w++) { if (up[v] >> w & 1) a += mix(cls[w]+5); if (dn[v] >> w & 1) b += mix(cls[w]+11); }
        c[v] = mix(cls[v] + 3*a + 7*mix(b)); }
      for (int v = 0; v < n; v++) cls[v] = c[v]; }
    for (int v = 0; v < n; v++) ordr[v] = v;
    sort(ordr, ordr+n, [&](int a, int b) { int x = __builtin_popcount(dn[a]), y = __builtin_popcount(dn[b]); return x != y ? x < y : cls[a] < cls[b]; });
    for (int i = 0; i < n; i++) cell[ordr[i]] = i && cls[ordr[i]] == cls[ordr[i-1]] ? cell[ordr[i-1]] : i;
    best = ~0ull; go(0, (1u << n)-1, 0);
    // unpack columns
    P q; q.n = n; for (int i = 0; i < n; i++) q.up[i] = 0;
    K k = best; for (int j = n-1; j >= 0; j--) { for (int i = j-1; i >= 0; i--) { if (k & 1) q.up[i] |= 1u << j; k >>= 1; } }
    return pack(q);
  }
} least;

struct Table {                          // open addressing, zero kept aside
  vector<K> a; K mask; size_t used; bool zero;
  void init(size_t cap) { size_t s = 64; while (s < cap*3/2) s *= 2; a.assign(s, 0); mask = s-1; used = 0; zero = false; }
  bool add(K k) {
    if (!k) { bool f = !zero; zero = true; return f; }
    if (used*4 > a.size()*3) { vector<K> b; b.swap(a); a.assign(b.size()*2, 0); mask = a.size()-1; used = 0; for (K x : b) if (x) add(x); }
    for (K i = mix(k) & mask;; i = (i+1) & mask) { if (a[i] == k) return false; if (!a[i]) { a[i] = k; used++; return true; } }
  }
  bool has(K k) const {
    if (!k) return zero;
    for (K i = mix(k) & mask;; i = (i+1) & mask) { if (a[i] == k) return true; if (!a[i]) return false; }
  }
  size_t size() const { return used + zero; }
  template<class F> void each(F f) const { if (zero) f(0); for (K x : a) if (x) f(x); }
};

// Insert stages 0,1,... into two lists. Keep the plane comparisons among the
// placed stages, and reject a slot as soon as an old interval gets an outsider.
struct Insert {
  int n; W up[12], dn[12], bar[12]; int one[12], two[12]; long steps;
  bool go(int v, const W *U, const W *D) {
    steps++;
    if (v == n) return true;
    W b1[13], b2[13]; b1[0] = b2[0] = 0;
    for (int i = 0; i < v; i++) b1[i+1] = b1[i] | 1u << one[i], b2[i+1] = b2[i] | 1u << two[i];
    W all = (1u << v)-1;
    for (int i = v; i >= 0; i--) { if (dn[v] & ~b1[i]) break;
      for (int j = 0; j <= v; j++) { if (dn[v] & ~b2[j]) continue;
        W lo = b1[i] & b2[j], hi = all & ~b1[i] & ~b2[j];
        // Labels are a linear extension of the old order, so nothing in hi is old.
        if ((lo | hi) & bar[v]) continue;
        bool ok = true;
        for (int x = 0; x < v && ok; x++) {
          if ((lo >> x & 1) && (up[x] & hi)) ok = false;                          // v strictly inside an old interval
          if ((dn[v] >> x & 1) && (U[x] & lo) != (up[x] & dn[v])) ok = false;     // the old interval from x to v
        }
        if (!ok) continue;
        W u[12], d[12];
        for (int x = 0; x < v; x++) u[x] = U[x] | (lo >> x & 1) << v, d[x] = D[x] | (hi >> x & 1) << v;
        u[v] = hi; d[v] = lo;
        int s1[12], s2[12]; for (int x = 0; x < v; x++) s1[x] = one[x], s2[x] = two[x];
        for (int x = v; x > i; x--) one[x] = one[x-1]; one[i] = v;
        for (int x = v; x > j; x--) two[x] = two[x-1]; two[j] = v;
        if (go(v+1, u, d)) return true;
        for (int x = 0; x < v; x++) one[x] = s1[x], two[x] = s2[x];
      } }
    return false;
  }
  bool run(const P &p, bool apart) {
    n = p.n; for (int i = 0; i < n; i++) up[i] = p.up[i];
    opposite(p, dn);
    for (int i = 0; i < n; i++) { bar[i] = 0;
      for (int j = 0; j < n; j++) if (i != j && !((up[i] | dn[i]) >> j & 1) && ((up[i] & up[j]) || (dn[i] & dn[j]) || (apart && !dn[i] && !dn[j]))) bar[i] |= 1u << j; }
    W u[12], d[12]; if (!go(0, u, d)) return false;
    // Final check straight from the definition.
    int r[12], s[12]; for (int i = 0; i < n; i++) r[one[i]] = i, s[two[i]] = i;
    auto lt = [&](int a, int b) { return r[a] < r[b] && s[a] < s[b]; };
    for (int a = 0; a < n; a++) for (int b = 0; b < n; b++) {
      if (apart && !dn[a] && !dn[b] && lt(a, b)) abort();
      if (up[a] >> b & 1) { if (!lt(a, b)) abort();
        for (int c = 0; c < n; c++) if (lt(a, c) && lt(c, b) && !((up[a] >> c & 1) && (up[c] >> b & 1))) abort(); } }
    return true;
  }
} ins;

int main(int argc, char **argv) {
  int N = atoi(argv[1]); int parts = argc > 2 ? atoi(argv[2]) : 1;
  Table good; good.init(4); good.add(0);      // the order with one stage
  FILE *obs = fopen("obstructions.txt", "w");
  for (int n = 2; n <= N; n++) {
    Table next; size_t plane = 0, apart = 0, minimal = 0, seen = 0; long worst = 0;
    bool last = n == N;
    if (!last) next.init(good.size()*4);
    for (int part = 0; part < (last ? parts : 1); part++) {
      Table all; all.init(good.size()*(last ? 24/parts + 2 : 16));
      good.each([&](K k) {
        P p = unpack(k, n-1); W full = (1u << (n-1))-1;
        for (W s = 0; s <= full; s++) {       // upward closed subsets
          bool ok = true;
          for (int i = 0; i < n-1 && ok; i++) if ((s >> i & 1) && (p.up[i] & ~s)) ok = false;
          if (!ok) continue;
          P q; q.n = n; q.up[0] = s << 1; for (int i = 0; i < n-1; i++) q.up[i+1] = p.up[i] << 1;
          K c = least.run(q);
          if (last && parts > 1 && mix(c^12345) % parts != (K)part) continue;
          all.add(c);
        } });
      seen += all.size();
      all.each([&](K k) {
        P q = unpack(k, n);
        for (int v = 0; v < n; v++) { P r; r.n = n-1;
          for (int i = 0, a = 0; i < n; i++) if (i != v) { W u = q.up[i]; r.up[a++] = (u & ((1u << v)-1)) | (u >> (v+1)) << v; }
          if (!good.has(least.run(r))) return; }
        ins.steps = 0;
        if (ins.run(q, true)) { plane++; apart++; if (!last) next.add(k); }
        else { bool e = ins.run(q, false);
          if (e) { plane++; printf("EXCEPTION %d %llx\n", n, (unsigned long long)k); if (!last) next.add(k); }
          else { minimal++; fprintf(obs, "%d", n); for (int i = 0; i < n; i++) fprintf(obs, " %x", q.up[i]); fputs("\n", obs); } }
        worst = max(worst, ins.steps); });
    }
    printf("n=%d candidates=%zu plane=%zu separated=%zu minimal_without_plane=%zu longest_search=%ld\n", n, seen, plane, apart, minimal, worst);
    fflush(stdout);
    good.a.swap(next.a); good.mask = next.mask; good.used = next.used; good.zero = next.zero;
  }
  fclose(obs);
}
