# Twelve ranks from four trades

**Twelve numbered labels plus G, with four independent four-triangle trades, give all twelve nonorientable ranks with equal pair data and equal integral homology.** Status: **computed**. Two separate programs found different examples. The checker for the first one, [test_twelve_trades.py](../lab/test_twelve_trades.py), recomputes everything from the triangle lists in under a second. This answers the open row "Distinguishable designs with identical pair data".

## Certificate (a = ten, b = eleven)

~~~
core 017 01b 023 02a 046 04a 058 069 08b 124 136 13a 189 19a 239 247 26a 28b 348 349 35b 368 37b 457 46b 48a 567 5ab
X0 037 059 35a 79a    X1 035 079 37a 59a
Y0 156 178 258 267    Y1 158 167 256 278
Z0 12b 145 259 49b    Z1 125 14b 29b 459
W0 68a 69b 789 7ab    W1 689 6ab 78a 79b
~~~

The rank is exactly 1 + x + 2y + 3z + 5w. All sixteen corners pass: pair counts, links, connected resolved surface, nonorientable, homology of the board and of the surface by Smith reduction, cup rank by elimination. The same checker reproduces the tables for nine and ten labels.

Second example, found by another program with another move (**computed**, not in the checker):

~~~
core 01b 037 056 079 0ab 126 129 147 157 15a 168 235 24b 26a 278 29b 34a 35b 369 459 45a 467 48b 56b 589 67b 69a 8ab
T1 039 046 368 489 -> 036 049 389 468     T2 024 134 018 238 -> 014 234 028 138
T3 19a 37a 13b 79b -> 13a 79a 19b 37b     T4 02a 058 257 78a -> 025 08a 27a 578
ranks for T1 + 2 T2 + 4 T3 + 8 T4 = 0..15: 8 11 7 12 3 6 4 9 6 8 5 10 1 3 2 7
~~~

## How few trades can do it

* **Written, easy.** One trade changes six links, each by at most one cycle, so it changes the rank by at most 6. So t trades that give all K = (n−3)(n−4)/6 ranks need t ≥ log₂K and t ≥ (K−1)/6. Four is least for n = 12. A single jump of six exists at n = 12, from rank 9 to 3.
* **Written, tested by brute force.** *Interaction rule.* Take a corner where all links are full cycles. At label v let A_v be the symmetric matrix over two elements on the trades that touch v. The diagonal entry is 1 if the trade alone keeps the link one cycle. An off-diagonal entry is 1 if the two pairs of removed link edges interlace around the cycle. After switching the set M of trades the link of v has 1 + corank A_v[M] cycles. So rank(M) = K − Σ corank A_v[M], and every trade lies in exactly six matrices.
* **Computed once.** In this model four trades never give ranks 1 to 15 (a constraint solver found all 768 connected types infeasible in 15 seconds, `raw/ten_trades_b/absn.py`). So thirteen labels need five trades.
* Additive rules with weights at most 6 reach at most 6t − 10 ranks.

## Partial work: more labels

Annealing output is in `raw/ten_trades_b/`.

| Labels | Trades | Ranks wanted | Best found |
|---|---|---|---|
| 13 | 4 | 15 | 14, both 1..14 and 2..15 occur |
| 15 | 5 | 22 | 19 in a saved example, 20 reported without a saved example |

## Next

Write the note for `research/spaces/`. Then find thirteen labels with five trades, and the largest K for five and six trades in the matrix model (n = 15 has K = 22, n = 16 has 26, n = 18 has 35).
