// Fast evaluator for a box of floors and bars. One assembly = four floors from the top down and three bars by slot.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#define K 4
#define J 3
#define N 6
#define NB 27
#define NW 1296
#define NS (NW*NB)
#ifndef CAP
#define CAP 1500
#endif
#define ST 5            // 0 = in the roof hole, 1..4 = on floor at level 0..3, 5 = out
#define ENTRY 0
#define EXIT 1
typedef struct { uint8_t F, B, rim[6], pk[6], tee[4][4]; } Box;            // tee[bar][level]
typedef struct { uint8_t lv[4], sl[3]; } Asm;
typedef struct {
  int16_t H, clicks, size; int8_t why;                                       // H < 0: why = 1 start blocked, 2 no way out, 3 too many settings
  uint8_t mn[ST], mx[ST], use[7], shape[ST][7]; uint8_t word[64]; int8_t clk[64]; double ways;
} Card;
static const int P6[4] = {1, 6, 36, 216}, P3[3] = {1, 3, 9};
static uint8_t DIG[NW][4], BD[NB][3], BADW[64][3]; static uint32_t HOT[NW];
static int mod(int a, int n) { return ((a % n) + n) % n; }
static void init(void) {
  for (int c = 0; c < NW; c++) { HOT[c] = 0; for (int i = 0; i < 4; i++) { DIG[c][i] = c / P6[i] % 6; HOT[c] |= 1u << (6 * i + DIG[c][i]); } }
  for (int b = 0; b < NB; b++) for (int j = 0; j < 3; j++) BD[b][j] = b / P3[j] % 3;
  for (int g = 0; g < 64; g++) for (int j = 0; j < 3; j++) for (int w = 0; w < 6; w++) if (g >> mod(2 * j - w, 6) & 1) BADW[g][j] |= 1 << w;
}
// one assembly, connected settings numbered 0..size-1
static int16_t where[NS]; static int node[CAP]; static int16_t nx[CAP][14]; static uint8_t al[CAP + 1]; static int size;
static uint32_t wall[NB];
static int S0 = -1, K0 = 0; // S0: start setting given by the card; K0: start inside the component
static int start_setting(const Box *X, const Asm *A, int hole) { if (S0 >= 0) return S0; return hole ? 27 * mod(ENTRY - X->pk[A->lv[0]], 6) : 0; }
static int build(const Box *X, const Asm *A, int hole, int cap) { // returns why
  static int once = 0; if (!once) { memset(where, 255, sizeof where); once = 1; }
  for (int k = 0; k < size; k++) where[node[k]] = -1; size = 0;
  for (int b = 0; b < NB; b++) { uint32_t all = 0; for (int i = 0; i < 4; i++) { int bad = 0, g = X->rim[A->lv[i]]; for (int j = 0; j < 3; j++) if (X->tee[A->sl[j]][i] >> BD[b][j] & 1) bad |= BADW[g][j]; all |= (uint32_t)(63 & ~bad) << (6 * i); } wall[b] = all; }
  int s0 = start_setting(X, A, hole); if (HOT[s0 / 27] & ~wall[0]) return 1;
  int d[5]; d[0] = mod(ENTRY - X->pk[A->lv[0]], 6); for (int f = 1; f < 4; f++) d[f] = mod(X->pk[A->lv[f]] - X->pk[A->lv[f - 1]], 6); d[4] = mod(EXIT - X->pk[A->lv[3]], 6);
  size = 1; node[0] = s0; where[s0] = 0; int seen = 0;
  for (int q = 0; q < size; q++) {
    int t = node[q], c = t / 27, b = t - 27 * c; const uint8_t *w = DIG[c]; uint32_t W = wall[b];
    int a = (w[0] == d[0]) | (mod(w[0] - w[1], 6) == d[1]) << 1 | (mod(w[1] - w[2], 6) == d[2]) << 2 | (mod(w[2] - w[3], 6) == d[3]) << 3 | (w[3] == d[4]) << 4; al[q] = a; seen |= a;
    for (int i = 0; i < 4; i++) for (int e = 0; e < 2; e++) { int v = e ? (w[i] ? w[i] - 1 : 5) : (w[i] < 5 ? w[i] + 1 : 0); int id = -1;
      if (W >> (6 * i + v) & 1) { int u = t + (v - w[i]) * P6[i] * 27; id = where[u]; if (id < 0) { if (size >= cap) return 3; id = where[u] = size; node[size++] = u; } } nx[q][2 * i + e] = id; }
    for (int j = 0; j < 3; j++) for (int e = 0; e < 2; e++) { int h = BD[b][j] + (e ? -1 : 1), id = -1; if (h >= 0 && h < 3) { int b2 = b + (e ? -P3[j] : P3[j]); if (!(HOT[c] & ~wall[b2])) { int u = t + b2 - b; id = where[u]; if (id < 0) { if (size >= cap) return 3; id = where[u] = size; node[size++] = u; } } } nx[q][8 + 2 * j + e] = id; }
  }
  return seen == 31 ? 0 : 2;
}
#define SI(k, s) ((k) * ST + (s))
static uint8_t dist[CAP * ST + 1]; static int que[CAP * ST + 1]; static int eu[CAP * ST * 40], ev[CAP * ST * 40]; static uint8_t ek[CAP * ST * 40], ep[CAP * ST * 40];
static const uint8_t LIVE[ST][4] = {{1, 0, 0, 0}, {1, 1, 0, 0}, {0, 1, 1, 0}, {0, 0, 1, 1}, {0, 0, 0, 1}};
static inline int settle(int k, int s) { while (s < ST && al[k] >> s & 1) s++; return s; }
// shortest hand moves from setting 0. want: fill the whole card. below: stop (return 99) when not solved in fewer moves
static int hands(Card *C, int want, int below) {
  const int GOAL = size * ST; memset(dist, 255, GOAL + 1); int s0 = settle(K0, 0), h = 0, n = 0, ne = 0, H = 255; if (s0 == ST) return 0;
  dist[SI(K0, s0)] = 0; que[n++] = SI(K0, s0);
  for (; h < n; h++) { int u = que[h], d = dist[u] + 1, k0 = u / ST, f0 = u % ST; if (d > H || d >= below) break;
    for (int p = 0; p < 7; p++) for (int e = 0; e < 2; e++) { int k = k0, f = f0, live = p < 4 && LIVE[f0][p], lim = p < 4 ? (live ? 11 : 5) : 2;
      for (int q = 1; q <= lim; q++) { k = nx[k][2 * p + e]; if (k < 0) break; if (p < 4) { if (live || f != f0) f = settle(k, f); if (k == k0 && f == f0) break; }
        int v = f == ST ? GOAL : SI(k, f);
        if (dist[v] == 255) { dist[v] = d; if (v == GOAL) H = d; else que[n++] = v; }
        if (want && dist[v] == d) { eu[ne] = u; ev[ne] = v; ek[ne] = q; ep[ne++] = 2 * p + e; }
        if (v == GOAL) break; } } }
  if (H == 255) return 99; if (!want) return H;
  static uint8_t mark[CAP * ST + 1], lo[CAP * ST + 1], hi[CAP * ST + 1]; static double wy[CAP * ST + 1]; static uint16_t cl[CAP * ST + 1]; static int pe[CAP * ST + 1];
  memset(mark, 0, GOAL + 1); mark[GOAL] = 1; for (int i = ne - 1; i >= 0; i--) if (mark[ev[i]]) mark[eu[i]] = 1;
  for (int f = 0; f < ST; f++) { C->mn[f] = 99; C->mx[f] = 0; } for (int f = 0; f < s0; f++) C->mn[f] = 0;
  int st = SI(K0, s0); mark[st] = 2; lo[st] = hi[st] = 0; wy[st] = 1; cl[st] = 0; pe[st] = -1;
  for (int i = 0; i < ne; i++) { int u = eu[i], v = ev[i]; if (!mark[v] || !mark[u]) continue; int t = dist[v], f = u % ST, g = v == GOAL ? ST : v % ST, a = lo[u], z = hi[u];
    if (g != f) { if (t - z < C->mn[f]) C->mn[f] = t - z; if (t - a > C->mx[f]) C->mx[f] = t - a; for (int y = f + 1; y < g; y++) C->mn[y] = 0; a = z = t; }
    if (mark[v] == 1) { mark[v] = 2; lo[v] = a; hi[v] = z; wy[v] = wy[u]; cl[v] = cl[u] + ek[i]; pe[v] = i; }
    else { if (a < lo[v]) lo[v] = a; if (z > hi[v]) hi[v] = z; wy[v] += wy[u]; if (cl[u] + ek[i] < cl[v]) { cl[v] = cl[u] + ek[i]; pe[v] = i; } } }
  C->H = H; C->clicks = cl[GOAL]; C->ways = wy[GOAL]; memset(C->use, 0, 7); memset(C->shape, 0, sizeof C->shape);
  for (int v = GOAL; pe[v] >= 0;) { int i = pe[v], t = dist[v] - 1, p = ep[i] >> 1, f = eu[i] % ST; if (t < 64) { C->word[t] = p | f << 4; C->clk[t] = (ep[i] & 1) ? -ek[i] : ek[i]; } C->use[p]++; C->shape[f][p]++; v = eu[i]; }
  return H;
}
static int solve(const Box *X, const Asm *A, int hole, int cap, Card *C) { C->H = -1; C->why = build(X, A, hole, cap); C->size = size; if (C->why) return -1; return hands(C, 1, 255); }
// hand moves left from every setting and stage of the built component, 255 = none
static uint8_t left_[CAP * ST + 1];
static void backward(void) { const int GOAL = size * ST; static int at[CAP * ST + 2]; static int ad[CAP * ST * 40]; int ne = 0;
  for (int u = 0; u < GOAL; u++) { int k0 = u / ST, f0 = u % ST; if (al[k0] >> f0 & 1) continue; for (int p = 0; p < 7; p++) for (int e = 0; e < 2; e++) { int k = k0, f = f0, live = p < 4 && LIVE[f0][p], lim = p < 4 ? (live ? 11 : 5) : 2;
    for (int q = 1; q <= lim; q++) { k = nx[k][2 * p + e]; if (k < 0) break; if (p < 4) { if (live || f != f0) f = settle(k, f); if (k == k0 && f == f0) break; } int v = f == ST ? GOAL : SI(k, f); eu[ne] = u; ev[ne++] = v; if (v == GOAL) break; } } }
  memset(at, 0, sizeof(int) * (GOAL + 2)); for (int i = 0; i < ne; i++) at[ev[i] + 1]++; for (int i = 0; i <= GOAL; i++) at[i + 1] += at[i]; static int ps[CAP * ST + 2]; memcpy(ps, at, sizeof(int) * (GOAL + 2)); for (int i = 0; i < ne; i++) ad[ps[ev[i]]++] = eu[i];
  memset(left_, 255, GOAL + 1); int n = 0; left_[GOAL] = 0; que[n++] = GOAL; for (int h = 0; h < n; h++) { int v = que[h]; for (int i = at[v]; i < at[v + 1]; i++) if (left_[ad[i]] == 255) { left_[ad[i]] = left_[v] + 1; que[n++] = ad[i]; } } }
static uint64_t rs = 88172645463325252ull; static inline uint32_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs >> 32; } static inline int ri(int n) { return ((uint64_t)rnd() * n) >> 32; } static inline double rf(void) { return rnd() / 4294967296.0; }
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec * 1e-9; }
static int assemblies(const Box *X, Asm *L) { int n = 0; for (int a = 0; a < X->F; a++) for (int b = 0; b < X->F; b++) for (int c = 0; c < X->F; c++) for (int d = 0; d < X->F; d++) { if (a == b || a == c || a == d || b == c || b == d || c == d) continue;
  for (int x = 0; x < X->B; x++) for (int y = 0; y < X->B; y++) for (int z = 0; z < X->B; z++) if (x != y && x != z && y != z) L[n++] = (Asm){{a, b, c, d}, {x, y, z}}; } return n; }
static const int TOOTH[7] = {0, 1, 2, 4, 3, 5, 6};
static void random_box(Box *X, int F, int B) { X->F = F; X->B = B; for (int i = 0; i < F; i++) { int g; do g = 1 + ri(62); while (__builtin_popcount(g) < 2); X->rim[i] = g; X->pk[i] = ri(6); } for (int j = 0; j < B; j++) for (int l = 0; l < 4; l++) X->tee[j][l] = TOOTH[ri(7)]; }
static void show(const Box *X) { for (int i = 0; i < X->F; i++) printf("%02o%d ", X->rim[i], X->pk[i]); printf("| "); for (int j = 0; j < X->B; j++) { for (int l = 0; l < 4; l++) printf("%d", X->tee[j][l]); printf(" "); } }
