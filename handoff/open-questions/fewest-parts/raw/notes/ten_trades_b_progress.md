# ten_trades_b progress

**SETTLED, YES (computed, two independent programs).** Twelve numbered labels, four independent four-triangle (Pasch) trades, all sixteen corners
have a connected nonorientable resolved surface, every pair in exactly two triangles, and the ranks cover 1 to 12. Labels 0-9, a, b.

core: 01b 037 056 079 0ab 126 129 147 157 15a 168 235 24b 26a 278 29b 34a 35b 369 459 45a 467 48b 56b 589 67b 69a 8ab
T1: 039 046 368 489 -> 036 049 389 468
T2: 024 134 018 238 -> 014 234 028 138
T3: 19a 37a 13b 79b -> 13a 79a 19b 37b
T4: 02a 058 257 78a -> 025 08a 27a 578
ranks with bits (T1 T2 T3 T4) read as T1 + 2 T2 + 4 T3 + 8 T4 = 0..15: 8 11 7 12 3 6 4 9 6 8 5 10 1 3 2 7

Rank = 12 - s, s = number of extra link cycles; chi = -10 + s. Homology at every corner H1 = Z^11 + Z/2, H2 = 0.

What made the search fast: moves are short alternating trails between the links of two labels (4, 6 or up to 12 steps), not only Pasch switches;
score = sum over missing ranks of 1 + 0.35 (distance to nearest present rank - 1). A hit takes under a second. Program t.cpp (lab/ten_trades_b_search.cpp here).

Next (mine): an exact rule such as r = 1 + x + 2y + 3z + 5w, the largest single-trade jump on twelve labels (6?), then the note and checker.

## Interaction rule (written; tested by brute force) and what it excludes
Take a corner with all links full cycles (rank K, must occur). At label v let A_v be the symmetric F2 matrix on the trades touching v: diagonal 1 if the trade
alone keeps the link one cycle, off-diagonal 1 if the two pairs of removed link edges interlace around the cycle. After switching the set M of trades the
link of v has 1 + corank A_v[M] cycles. (Glue a band to a disc for each trade; cycles = boundary circles = 1 + dim radical of the mod-2 intersection form.)
So rank(M) = K - sum_v corank A_v[M], with each trade in exactly six matrices. Everything about which ranks t trades can give is this finite problem.
- **Four trades never give 15 ranks 1..15** (computed, CP-SAT infeasible over all 768 connected types, 15 s). So THIRTEEN LABELS NEED FIVE TRADES: companion note can stop
  the n=13, t=4 search (14 distinct values without 15 or with a gap is the best).
- Additive rules with weights at most 6 reach at most 6t-10 ranks (1,2,4,6,...,6,1): K=12 is tight to 4 trades up to 14.
- Next: largest K for five and six trades in this model (n=15 has K=22, n=16 K=26, n=18 K=35), a hand proof, then constructions for n=13 with five.
