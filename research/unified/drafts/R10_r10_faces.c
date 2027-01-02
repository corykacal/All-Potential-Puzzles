/* R10: enumerate the cubical complex X(phi) of a CNF (all faces of the Boolean cube whose every
   corner satisfies phi), then perform greedy elementary collapses and print the surviving cells.
   Collapses preserve homotopy type; homology of the survivors is computed in Python.
   Up to 64 variables.  Reads stdin, writes stdout only.

   Input:  N M F
           order: N variable ids
           M lines: k v1 s1 ... vk sk      (literal (v,s) is true iff x_v == s; clauses normalized)
           F lines: v t                     (forced coordinate; t = 0, 1 or 2 = free)
   Output: "cells <count> survivors <count>" then one line "fm val" (hex) per survivor.
   With a second argument "count": only the number of legal faces in each dimension (Euler characteristic). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef uint64_t u64;
static int N, M, F;
static int order_[64], pos_[64];
static int *cl_len, **cl_v, **cl_s;
static int **chk, *nchk;             /* clauses whose last variable (in order) is at level i */
static int forced[64];               /* -1 or 0/1/2 */
static int assign_[64];

/* hash set of (fm,val) */
static u64 *HF, *HV; static unsigned char *CO, *AL; static u64 HCAP, HCNT;
static inline u64 hsh(u64 a, u64 b) { u64 h = a * 0x9E3779B97F4A7C15ULL ^ (b + 0x632BE59BD9B4E019ULL + (a << 6) + (a >> 2)); h ^= h >> 31; h *= 0xBF58476D1CE4E5B9ULL; h ^= h >> 29; return h; }
static void hinit(u64 cap) { HCAP = cap; HF = malloc(cap * 8); HV = malloc(cap * 8); CO = calloc(cap, 1); AL = calloc(cap, 1);
  if (!HF || !HV || !CO || !AL) { fprintf(stderr, "oom\n"); exit(2); } memset(HF, 0xff, cap * 8); HCNT = 0; }
static long long hfind(u64 fm, u64 val) { u64 i = hsh(fm, val) & (HCAP - 1);
  while (HF[i] != ~0ULL) { if (HF[i] == fm && HV[i] == val) return (long long)i; i = (i + 1) & (HCAP - 1); } return -1; }
static void hadd(u64 fm, u64 val) { u64 i = hsh(fm, val) & (HCAP - 1);
  while (HF[i] != ~0ULL) { if (HF[i] == fm && HV[i] == val) return; i = (i + 1) & (HCAP - 1); }
  HF[i] = fm; HV[i] = val; AL[i] = 1; HCNT++; if (HCNT * 10 > HCAP * 7) { fprintf(stderr, "hash full\n"); exit(3); } }

static int count_only = 0; static u64 dimcount[65];
static void rec(int i, u64 fm, u64 val) {
  if (i == N) { if (count_only) dimcount[__builtin_popcountll(fm)]++; else hadd(fm, val); return; }
  int v = order_[i];
  for (int t = 0; t < 3; t++) {
    if (forced[v] >= 0 && forced[v] != t) continue;
    assign_[v] = t;
    int ok = 1;
    for (int c = 0; c < nchk[i] && ok; c++) {
      int q = chk[i][c], sat = 0;
      for (int j = 0; j < cl_len[q]; j++) if (assign_[cl_v[q][j]] == cl_s[q][j]) { sat = 1; break; }
      ok = sat;
    }
    if (ok) {
      if (t == 2) rec(i + 1, fm | (1ULL << v), val);
      else rec(i + 1, fm, val | ((u64)t << v));
    }
  }
  assign_[v] = -1;
}

static u64 *stk; static u64 sp, scap;
static void push(u64 i) { if (sp == scap) { scap *= 2; stk = realloc(stk, scap * 8); } stk[sp++] = i; }
static int cofacets(u64 idx, long long *out) {          /* alive cofacets */
  u64 fm = HF[idx], val = HV[idx]; int k = 0;
  for (int b = 0; b < N; b++) { u64 m = 1ULL << b; if (fm & m) continue;
    long long j = hfind(fm | m, val & ~m); if (j >= 0 && AL[j]) out[k++] = j; }
  return k;
}
static void dec_facets(u64 idx) {
  u64 fm = HF[idx], val = HV[idx];
  for (int b = 0; b < N; b++) { u64 m = 1ULL << b; if (!(fm & m)) continue;
    for (int s = 0; s < 2; s++) {
      long long j = hfind(fm ^ m, s ? (val | m) : val);
      if (j < 0 || !AL[j]) continue;
      CO[j]--;
      if (CO[j] == 1) push((u64)j);
      else if (CO[j] == 0) {          /* j became maximal: its facets with one coface may now collapse */
        u64 fm2 = HF[j], val2 = HV[j];
        for (int b2 = 0; b2 < N; b2++) { u64 m2 = 1ULL << b2; if (!(fm2 & m2)) continue;
          for (int s2 = 0; s2 < 2; s2++) { long long g = hfind(fm2 ^ m2, s2 ? (val2 | m2) : val2);
            if (g >= 0 && AL[g] && CO[g] == 1) push((u64)g); } }
      }
    }
  }
}

int main(int argc, char **argv) {
  u64 cap = 1ULL << 26; if (argc > 1) cap = 1ULL << atoi(argv[1]);
  if (scanf("%d %d %d", &N, &M, &F) != 3) return 1;
  for (int i = 0; i < N; i++) { if (scanf("%d", &order_[i]) != 1) return 1; pos_[order_[i]] = i; }
  cl_len = malloc(M * sizeof(int)); cl_v = malloc(M * sizeof(int *)); cl_s = malloc(M * sizeof(int *));
  nchk = calloc(N, sizeof(int)); chk = malloc(N * sizeof(int *));
  int *last = malloc(M * sizeof(int));
  for (int q = 0; q < M; q++) { int k; if (scanf("%d", &k) != 1) return 1; cl_len[q] = k;
    cl_v[q] = malloc(k * sizeof(int)); cl_s[q] = malloc(k * sizeof(int)); int L = -1;
    for (int j = 0; j < k; j++) { if (scanf("%d %d", &cl_v[q][j], &cl_s[q][j]) != 2) return 1; if (pos_[cl_v[q][j]] > L) L = pos_[cl_v[q][j]]; }
    last[q] = L; nchk[L]++; }
  for (int i = 0; i < N; i++) { chk[i] = malloc((nchk[i] + 1) * sizeof(int)); nchk[i] = 0; }
  for (int q = 0; q < M; q++) chk[last[q]][nchk[last[q]]++] = q;
  for (int i = 0; i < 64; i++) { forced[i] = -1; assign_[i] = -1; }
  for (int f = 0; f < F; f++) { int v, t; if (scanf("%d %d", &v, &t) != 2) return 1; forced[v] = t; }
  if (argc > 2 && !strcmp(argv[2], "count")) {
    count_only = 1; rec(0, 0, 0);
    printf("dimcounts"); for (int d = 0; d <= N; d++) printf(" %llu", (unsigned long long)dimcount[d]); printf("\n");
    return 0;
  }
  hinit(cap);
  rec(0, 0, 0);
  u64 ncells = HCNT;
  /* cocounts */
  long long *buf = malloc(64 * sizeof(long long));
  scap = 1 << 20; stk = malloc(scap * 8); sp = 0;
  for (u64 i = 0; i < HCAP; i++) if (HF[i] != ~0ULL) { int k = cofacets(i, buf); CO[i] = (unsigned char)k; if (k == 1) push(i); }
  while (sp) {
    u64 s = stk[--sp];
    if (!AL[s] || CO[s] != 1) continue;
    int k = cofacets(s, buf); if (k != 1) continue;
    u64 t = (u64)buf[0];
    if (CO[t] != 0) continue;
    AL[s] = 0; AL[t] = 0;
    dec_facets(t);
    dec_facets(s);
  }
  u64 surv = 0; for (u64 i = 0; i < HCAP; i++) if (HF[i] != ~0ULL && AL[i]) surv++;
  printf("cells %llu survivors %llu\n", (unsigned long long)ncells, (unsigned long long)surv);
  for (u64 i = 0; i < HCAP; i++) if (HF[i] != ~0ULL && AL[i]) printf("%llx %llx\n", (unsigned long long)HF[i], (unsigned long long)HV[i]);
  return 0;
}
