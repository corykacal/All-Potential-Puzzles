// Census of finite orders up to isomorphism, with the plane tests.
// For every order with n stages report whether an interval-preserving pair of
// lists exists, and whether one keeps all minimal stages incomparable.
//
//   ./last N [count|quick] [part parts]
//
// As in census.cpp, but children of the last size first try to fit the added
// stage into the lists found for the parent. In quick mode the last size is not
// reduced up to isomorphism and only exceptions are reported.
//
// Generation: add a maximal stage over each downset of a smaller order, and keep
// the child only when the added stage is the canonically chosen maximal stage
// (McKay's canonical augmentation). No table of earlier orders is needed.
// "prune" extends only orders with an interval-preserving pair, which is sound
// because such a pair restricts to every induced suborder.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <algorithm>
#include <array>
#include <vector>
#include <set>
#include <string>
using namespace std;
typedef uint16_t M;
const int MX = 13;
#define PC __builtin_popcount
#define CT __builtin_ctz
struct Order { int n; M up[MX], dn[MX]; };

// ---------- canonical form of an order with one marked stage ----------
typedef array<M, MX> Form;
struct Canon {
  const Order *p; int n; Form best; bool have;
  void refine(int *col) {
    // col[v] = number of stages in strictly smaller cells. Stable refinement.
    for (;;) {
      uint64_t key[MX]; int idx[MX];
      for (int v = 0; v < n; v++) {
        uint64_t a = 0, b = 0;
        for (M m = p->up[v]; m; m &= m-1) { uint64_t c = col[CT(m)]+1; a += c*c*c*0x9E3779B97F4A7C15ull ^ (c<<7); }
        for (M m = p->dn[v]; m; m &= m-1) { uint64_t c = col[CT(m)]+1; b += (c*c*c+17)*0xC2B2AE3D27D4EB4Full ^ (c<<9); }
        key[v] = (a ^ (b >> 31)) + b*3; key[v] = (key[v] >> 4) | ((uint64_t)col[v] << 60);
        idx[v] = v;
      }
      sort(idx, idx+n, [&](int x, int y){ return key[x] < key[y]; });
      int nc[MX], cells = 0, old = 0; bool seen[MX] = {};
      for (int i = 0; i < n; i++) {
        if (i && key[idx[i]] == key[idx[i-1]]) nc[idx[i]] = nc[idx[i-1]];
        else { nc[idx[i]] = i; cells++; }
      }
      for (int v = 0; v < n; v++) if (!seen[col[v]]) { seen[col[v]] = true; old++; }
      memcpy(col, nc, sizeof(int)*n);
      if (cells == old) return;
    }
  }
  void rec(int *col) {
    refine(col);
    int cnt[MX] = {};
    for (int v = 0; v < n; v++) cnt[col[v]]++;
    int c = -1;
    for (int i = 0; i < n; i++) if (cnt[i] > 1) { c = i; break; }
    if (c < 0) {
      Form f; f.fill(0);
      for (int v = 0; v < n; v++) for (M m = p->up[v]; m; m &= m-1) f[col[v]] |= 1 << col[CT(m)];
      if (!have || f < best) { best = f; have = true; }
      return;
    }
    M used = 0;
    for (int v = 0; v < n; v++) if (col[v] == c) {
      bool twin = false;
      for (M m = used; m; m &= m-1) { int w = CT(m); if (p->up[w] == p->up[v] && p->dn[w] == p->dn[v]) twin = true; }
      if (twin) continue;
      used |= 1 << v;
      int d[MX]; memcpy(d, col, sizeof(int)*n);
      for (int w = 0; w < n; w++) if (w != v && col[w] == c) d[w] = c+1;
      rec(d);
    }
  }
  // The marked stage gets the last cell.
  Form run(const Order &q, int mark) {
    p = &q; n = q.n; have = false;
    int col[MX];
    for (int v = 0; v < n; v++) col[v] = 0;
    if (mark >= 0) col[mark] = n-1;
    rec(col); return best;
  }
};

// ---------- plane search ----------
struct Side { M up[2][MX], dn[2][MX], ban[MX], rev[MX]; };
struct Solver {
  int n; M full; const Order *p; M out[2][MX]; long nodes = 0;
  struct Item { uint8_t k, i, j; };
  bool close(Side &s, vector<Item> &st) {
    while (!st.empty()) {
      Item t = st.back(); st.pop_back(); int k = t.k, i = t.i, j = t.j;
      if (s.up[k][i] >> j & 1) continue;
      if (s.up[k][j] >> i & 1) return false;
      M right = s.up[k][j] | 1 << j, left = s.dn[k][i] | 1 << i;
      for (M a = left; a; a &= a-1) { int x = CT(a);
        M fresh = right & ~s.up[k][x];
        for (M b = fresh & s.ban[x]; b; b &= b-1) st.push_back({(uint8_t)(1-k), (uint8_t)CT(b), (uint8_t)x});
        for (M b = fresh & ~s.ban[x] & s.up[1-k][x]; b; b &= b-1) { int y = CT(b);
          // x<y is new in both lists unless old. Then y<z is banned for old x<z,
          // and z<x is banned for old z<y.
          if (p->up[x] >> y & 1) continue;
          for (M c = p->up[x] & ~s.ban[y]; c; c &= c-1) { int z = CT(c);
            s.ban[y] |= 1 << z; s.rev[z] |= 1 << y;
            for (int e = 0; e < 2; e++) if (s.up[e][y] >> z & 1) st.push_back({(uint8_t)(1-e), (uint8_t)z, (uint8_t)y}); }
          for (M c = p->dn[y] & ~s.rev[x]; c; c &= c-1) { int z = CT(c);
            s.ban[z] |= 1 << x; s.rev[x] |= 1 << z;
            for (int e = 0; e < 2; e++) if (s.up[e][z] >> x & 1) st.push_back({(uint8_t)(1-e), (uint8_t)x, (uint8_t)z}); }
        }
        s.up[k][x] |= right;
      }
      for (M b = right; b; b &= b-1) s.dn[k][CT(b)] |= left;
    }
    return true;
  }
  bool search(Side &s, vector<Item> &st) {
    nodes++;
    if (!close(s, st)) return false;
    for (int req = 1; req >= 0; req--) for (int k = 0; k < 2; k++) for (int i = 0; i < n; i++) {
      M c = full & ~(s.up[k][i] | s.dn[k][i] | 1 << i);
      if (req) c &= s.ban[i] & s.rev[i];
      if (c) { int j = CT(c); Side t = s; vector<Item> u{{(uint8_t)k, (uint8_t)i, (uint8_t)j}};
        if (search(t, u)) return true;
        u.assign(1, {(uint8_t)k, (uint8_t)j, (uint8_t)i});
        return search(s, u); }
    }
    memcpy(out, s.up, sizeof out); return true;
  }
  bool solve(const Order &q, bool separate) {
    p = &q; n = q.n; full = (1 << n)-1; Side s; memset(&s, 0, sizeof s);
    M mins = 0; for (int i = 0; i < n; i++) if (!q.dn[i]) mins |= 1 << i;
    for (int i = 0; i < n; i++) {
      for (int k = 0; k < 2; k++) s.up[k][i] = q.up[i], s.dn[k][i] = q.dn[i];
      M b = 0;
      for (M m = q.dn[i]; m; m &= m-1) b |= q.up[CT(m)];
      for (M m = q.up[i]; m; m &= m-1) b |= q.dn[CT(m)];
      if (separate && (mins >> i & 1)) b |= mins;
      b &= ~(q.up[i] | q.dn[i] | 1 << i);
      s.ban[i] = s.rev[i] = b;
    }
    // By symmetry of the two lists the first banned pair may be oriented at will.
    vector<Item> st;
    for (int i = 0; i < n && st.empty(); i++) if (s.ban[i]) st.push_back({0, (uint8_t)i, (uint8_t)CT(s.ban[i])});
    if (!search(s, st)) return false;
    verify(q, separate); return true;
  }
  // Direct check of a positive answer, independent of the propagated bans.
  void verify(const Order &q, bool separate) {
    M up[MX], dn[MX]; memset(dn, 0, sizeof dn);
    for (int k = 0; k < 2; k++) { int seen = 0;
      int at[MX]; for (int i = 0; i < n; i++) at[i] = PC(out[k][i]), seen |= 1 << at[i];
      if (seen != full) bad("not a list");
      for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (i != j && ((out[k][i] >> j & 1) != (at[j] < at[i]))) bad("not a list"); }
    for (int i = 0; i < n; i++) { up[i] = out[0][i] & out[1][i]; for (M m = up[i]; m; m &= m-1) dn[CT(m)] |= 1 << i; }
    for (int i = 0; i < n; i++) {
      if (q.up[i] & ~up[i]) bad("lost comparison");
      if (separate && !q.dn[i] && dn[i]) bad("minimum not minimal");
      for (M m = q.up[i]; m; m &= m-1) { int j = CT(m); if ((up[i] & dn[j]) != (q.up[i] & q.dn[j])) bad("interval"); }
    }
  }
  void bad(const char *s) { fprintf(stderr, "check failed: %s\n", s); abort(); }
};

// ---------- generation ----------
int N; bool quick; long part = 0, parts = 1, serial = 0; int splitAt;
long tot[MX], pla[MX], fitted = 0, solved = 0, skipped = 0;
Canon can; Solver sol;
struct Lists { int a[MX], b[MX]; M U[MX]; };      // stages in list order, plane comparisons
void print(const Order &q, const char *tag) {
  printf("%s %d", tag, q.n); for (int i = 0; i < q.n; i++) printf(" %x", q.up[i]); puts(""); fflush(stdout);
}
uint64_t inv(const Order &q, int v) {
  uint64_t h = PC(q.dn[v]); uint64_t s = 0;
  for (M m = q.dn[v]; m; m &= m-1) { int w = CT(m); uint64_t t = PC(q.up[w])*32+PC(q.dn[w])+1; s += t*t*t; }
  return h << 48 | (s & 0xFFFFFFFFFFFFull);
}
bool fits(const Order &p, const Lists &l, M D, M mins) {
  int n = p.n; M all = (1 << n)-1, P1[MX+1], P2[MX+1]; P1[0] = P2[0] = 0;
  for (int i = 0; i < n; i++) P1[i+1] = P1[i] | 1 << l.a[i], P2[i+1] = P2[i] | 1 << l.b[i];
  for (int i = n; i >= 0 && !(D & ~P1[i]); i--) for (int j = n; j >= 0 && !(D & ~P2[j]); j--) {
    M lo = P1[i] & P2[j], hi = all & ~(P1[i] | P2[j]);
    if (!D && ((lo | hi) & mins)) continue;
    bool ok = true;
    for (M m = lo; m && ok; m &= m-1) { int x = CT(m);
      if (p.up[x] & hi) ok = false;
      else if ((D >> x & 1) && (l.U[x] & lo) != (p.up[x] & D)) ok = false; }
    // A minimal stage must not land above the new one.
    if (ok && D && (hi & mins)) ok = false;
    if (ok) return true;
  }
  return false;
}
int classify(const Order &q, Lists *l) {
  solved++;
  if (sol.solve(q, true)) {
    if (l) for (int v = 0; v < q.n; v++) {
      l->a[q.n-1-PC(sol.out[0][v])] = v; l->b[q.n-1-PC(sol.out[1][v])] = v; l->U[v] = sol.out[0][v] & sol.out[1][v]; }
    return 2;
  }
  if (sol.solve(q, false)) { print(q, "EXCEPTION"); return 1; }
  return 0;
}
void extend(const Order &p, const Lists &l);
struct Grow {
  const Order &p; const Lists &l; set<Form> kids; M mins = 0, maxi = 0; int n; uint64_t top[MX];
  Grow(const Order &p, const Lists &l) : p(p), l(l), n(p.n) {
    for (int i = 0; i < n; i++) { if (!p.dn[i]) mins |= 1 << i; if (!p.up[i]) maxi |= 1 << i; }
    downs(0, 0);
  }
  void downs(int i, M D) {             // labels are a linear extension
    if (i == n) { child(D); return; }
    if (!(p.dn[i] & ~D)) downs(i+1, D | 1 << i);
    downs(i+1, D);
  }
  void child(M D) {
    int big = PC(D);
    for (M m = maxi & ~D; m; m &= m-1) if (PC(p.dn[CT(m)]) > big) return;
    bool last = n+1 == N;
    if (last && quick) {
      // A smallest exception has no twin stages and is connected, so skip those.
      if (!D) { skipped++; return; }
      for (M m = maxi & ~D; m; m &= m-1) if (p.dn[CT(m)] == D) { skipped++; return; }
    }
    Order q; q.n = n+1;
    for (int i = 0; i < n; i++) q.up[i] = p.up[i] | ((D >> i & 1) << n), q.dn[i] = p.dn[i];
    q.up[n] = 0; q.dn[n] = D;
    uint64_t me = inv(q, n); int ties[MX], t = 0;
    for (M m = maxi & ~D; m; m &= m-1) { int v = CT(m); uint64_t o = inv(q, v); if (o > me) return; if (o == me) ties[t++] = v; }
    if (last && quick) {
      tot[N]++;
      if (fits(p, l, D, mins)) { fitted++; pla[N]++; return; }
      if (classify(q, nullptr)) pla[N]++;
      return;
    }
    Form f = can.run(q, n);
    for (int i = 0; i < t; i++) { if (q.dn[ties[i]] == D) continue; if (can.run(q, ties[i]) < f) return; }
    if (!kids.insert(f).second) return;
    if (q.n == splitAt && parts > 1 && serial++ % parts != part) return;
    tot[q.n]++;
    if (last) {
      if (fits(p, l, D, mins)) { fitted++; pla[N]++; return; }
      if (classify(q, nullptr)) pla[N]++;
      return;
    }
    Lists k; int c = classify(q, &k);
    if (c == 1) { puts("exception below the last size"); exit(1); }
    if (c == 2) { pla[q.n]++; Grow(q, k); }
  }
};
int main(int argc, char **argv) {
  N = atoi(argv[1]); quick = argc > 2 && !strcmp(argv[2], "quick");
  if (argc > 4) part = atol(argv[3]), parts = atol(argv[4]);
  splitAt = min(N-1, 7);
  Order p; p.n = 0; Lists l; Grow(p, l);
  for (int i = 1; i <= N; i++) printf("n=%d visited=%ld plane=%ld\n", i, tot[i], pla[i]);
  printf("fitted into the parent's lists %ld, searched %ld, skipped %ld\n", fitted, solved, skipped);
}
