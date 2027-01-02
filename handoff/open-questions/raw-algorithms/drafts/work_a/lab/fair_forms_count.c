/* Exact number of fair types whose smallest form has n positions, n at most 5.
   cc -O2 fair_forms_count.c -o /tmp/fair_forms_count && /tmp/fair_forms_count 5
   It repeats count_fair of fair_forms.py for larger n. The start is position 0. Goal sets that
   differ only by renaming the other positions are met once and counted with their number of names. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
static int n;

static int reduced(const unsigned *m, unsigned goals) {
    int c[8], d[8], k = 0, old;
    unsigned set[8];
    for (int p = 0; p < n; p++) c[p] = goals >> p & 1;
    old = (goals != 0) + (goals != (1u << n) - 1);
    for (;;) {
        for (int p = 0; p < n; p++) {
            unsigned s = 0;
            for (int q = 0; q < n; q++) if (m[p] >> q & 1) s |= 1u << c[q];
            set[p] = s;
        }
        k = 0;
        for (int p = 0; p < n; p++) {
            int q = 0;
            while (q < p && (c[q] != c[p] || set[q] != set[p])) q++;
            d[p] = q < p ? d[q] : k++;
        }
        if (k == n) return 1;
        if (k == old) return 0;
        old = k;
        memcpy(c, d, sizeof c);
    }
}

/* Shortest solution, n if there is none, -1 if some position is out of reach. */
static int shape(const unsigned *m, unsigned goals) {
    unsigned seen = 1, now = 1;
    int found = n;
    for (int k = 0; now; k++) {
        unsigned f = 0;
        if (found == n && (now & goals)) found = k;
        for (int p = 0; p < n; p++) if (now >> p & 1) f |= m[p];
        now = f & ~seen;
        seen |= f;
    }
    return seen == (1u << n) - 1 ? found : -1;
}

static u64 choose(int a, int b) { u64 r = 1; for (int i = 1; i <= b; i++) r = r * (a - b + i) / i; return r; }

int main(int argc, char **argv) {
    int top = argc > 1 ? atoi(argv[1]) : 4;
    for (n = 1; n <= top; n++) for (int stop = 1; stop >= 0; stop--) for (int undo = 0; undo < 2; undo++) {
        u64 tally[9] = {0}, order = 1, total = 0;
        for (int i = 2; i < n; i++) order *= i;
        for (int g0 = 0; g0 < 2; g0++) for (int others = 0; others < n; others++) {
            unsigned goals = g0 | ((1u << others) - 1) << (n - others);
            unsigned from[32], to[32]; int back[32], e = 0;
            u64 weight = choose(n - 1, others);
            for (int p = 0; p < n; p++) for (int q = undo ? p : 0; q < n; q++) {
                int a = p, b = q, ga = goals >> p & 1, gb = goals >> q & 1;
                if (stop && ga && (gb || !undo)) continue;
                if (stop && ga) { a = q; b = p; }
                from[e] = a; to[e] = b; back[e++] = undo && !(stop && (ga || gb));
            }
            for (u64 x = 0; x < 1ull << e; x++) {
                unsigned m[8] = {0};
                for (int i = 0; i < e; i++) if (x >> i & 1) { m[from[i]] |= 1u << to[i]; if (back[i]) m[to[i]] |= 1u << from[i]; }
                int s = shape(m, goals);
                if (s >= 0 && reduced(m, goals)) tally[s] += weight;
            }
        }
        printf("%s %s n=%d:", stop ? "stop " : "leave", undo ? "undo   " : "one-way", n);
        for (int s = 0; s <= n; s++) { total += tally[s]; if (tally[s] % order) return 1;
            if (tally[s]) { if (s < n) printf(" L%d=%llu", s, tally[s] / order); else printf(" none=%llu", tally[s] / order); } }
        printf(" total=%llu\n", total / order);
        fflush(stdout);
    }
    return 0;
}
