#include "eval.h"
static const int ODD[7] = {2, 8, 32, 10, 34, 40, 42};
int main(int c, char **v) { init(); rs ^= atoi(v[1]) * 2654435761u; int sets = atoi(v[2]), hole = atoi(v[3]); Asm L[9000]; long why[4] = {0}, hist[64] = {0}, bysize[64] = {0}; double t0 = now(); long best = 0;
  for (int s = 0; s < sets; s++) { Box X; random_box(&X, 4, 3); for (int i = 0; i < 4; i++) X.rim[i] = ODD[ri(7)]; int n = assemblies(&X, L), good = 0; for (int i = 0; i < n; i++) { Card C; solve(&X, &L[i], hole, CAP, &C); if (C.H < 0) why[C.why]++; else { hist[C.H]++; bysize[C.H] += C.size; if (C.H >= 6) good++; } } if (good > best) { best = good; show(&X); printf("good %d\n", good); } }
  double t = now() - t0; printf("%.3f ms per set; start blocked %ld, no way out %ld, too many settings %ld\n", 1e3 * t / sets, why[1], why[2], why[3]); for (int h = 0; h < 64; h++) if (hist[h]) printf("H %d: %ld (mean settings %.0f)\n", h, hist[h], (double)bysize[h] / hist[h]); }
