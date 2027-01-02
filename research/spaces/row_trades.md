# How many travel limits can several puzzles share?

The [two-switch puzzle](third_row.md#one-loop-with-four-different-orders) needs **seven additive rows** to reproduce its four exact support complexes with one set of stage weights. If every row has at most two possible caps, the answer rises to **eight**, even with arbitrary coupling between switches. The [order-five construction](order_five.md) needs **five**. These counts exclude the separate horizontal control.

Fix the stage labels. A support records which stages participate. Under setting $t$, support $S$ passes a row when $\sum_{i\in S} w_i\le b_t$. Require all rows to pass, with nonnegative weights fixed across settings. Each target $K_t$ is a downward closed family including the empty support. This models the additive tests in the [weighted construction](stable_diagrams.md#a-weighted-construction). The marked-loop challenge and the allowed motions are unchanged. We optimize exact supports, with no retriangulation, relabeling between settings or replacement by homotopy equivalent complexes. No physical switch mechanism is assumed.

## A mixed trade criterion

Make one demand $(t,N)$ for each minimal nonface $N$ of $K_t$. A trade lists some demands with positive integer multiplicities and, for each occurrence, a competing face $F\in K_t$ **of that same setting**. Require that at every stage the total incidence in the competitors is at least that in the nonfaces. One can erase excess occurrences from the competitors by downward closure. A trade of length two gives a pair conflict.

**Theorem.** With freely adjustable caps, the minimum row count is the chromatic number of the hypergraph on demands whose edges are the sets of distinct demands occurring in trades. It suffices to keep trades with at most $n$ distinct demand-competitor pairs on $n$ stages. This bound is sharp. Caps can always be chosen monotone under inclusion of the targets. The all-simplex case uses zero rows.

**Proof.** Tighten each cap to the largest score of a facet in its setting. This preserves all legal supports and makes the caps monotone. Assign each demand to one rejecting row. To realize one color it is necessary and sufficient to have $w\ge0$ satisfying

$$
 w\cdot(\mathbf 1_N-\mathbf 1_F)>0
$$

for every demand of the color and every facet of its setting. Nonnegative weights then reject every superset of each assigned nonface. Summing the inequalities rules out a trade.

For the converse put one column $u=\mathbf 1+\mathbf 1_N-\mathbf 1_F$ into a matrix $U$ for each such comparison. Maximize $\mathbf 1^\top z$ subject to $Uz\le\mathbf 1$ and $z\ge0$. Every column has an entry 2 since $N$ cannot lie in $F$. Thus an optimal basic solution exists, is rational and has at most $n$ positive entries. At value at least one, clearing denominators gives a trade. Otherwise the dual gives $w\ge0$ with $U^\top w\ge\mathbf 1$ and $\mathbf 1^\top w<1$, which separates strictly. A rational dual solution scales to integer weights. This proves both the coloring rule and the support bound. Multiplicities need not be one.

**Sharpness across settings.** For $n\ge3$ use indices modulo $n$. Setting $i$ has all singletons and just the edge $\{i,i+2\}$, besides the empty face. Choose the demand $\{i+1,i+2\}$ there. All $n$ demands together form a trade against the respective edges. Any proper subcollection leaves only disjoint chains of strict inequalities $w_{i+1}>w_i$. A compatible ranking with weights in $[n,2n-1]$ makes the chosen pairs more expensive than every singleton as well. Thus an inclusion-minimal obstruction can need all $n$ distinct comparisons. In fact two rows suffice for all the targets. Use $w_i^\pm=3\cdot2^n\pm2^i$ and cap both at the desired edge score in each setting. Distinct pair sums force every other edge to fail one test, and every singleton fits. Each setting separately needs just one row, e.g. give the designated endpoints weight one and the rest two with cap two.

## Exact synthesis and independent verification

The [solver](../../lab/row_trades.py) starts with pair conflicts. For two nonfaces $X,Y$, try a legal facet $F$ of the first setting containing $X\cap Y$. Test whether $(X\cap Y)\cup((X\cup Y)\setminus F)$ is legal in the second. This is exactly the remaining requirement on the second competitor. Enlarging the first competitor to a facet only helps.

Search for a coloring starting at zero colors, introducing colors in order of first use. For each color solve the preceding program by exact integer tableau pivots, starting with slacks and using Bland's rule. The common denominator is the current basis determinant in absolute value. Cross multiplication at a pivot divides exactly by the previous denominator, since the new tableau times the new determinant has integer entries by Cramer's rule. A basic solution of value at least one already suffices for a cut. Insert the resulting forbidden hyperedge and recolor. Each such cut eliminates the current partition. There are finitely many partitions, and a separate row for each demand always works. The verifier recomputes all supports, checks each trade by integer incidence counts and rules out one fewer color by exhaustive branching without the linear program. This is a small-instance method.

For one setting this is the dimension of the voting game whose winning coalitions are complements of legal faces, or equivalently the codimension of the game whose winners are the illegal supports, apart from trivial conventions. See [Kober and Weltge, §§1–2](https://www.econstor.eu/bitstream/10419/288939/1/s11590-020-01637-5.pdf#page=3) on nonseparable sets and coloring, and [Kawana and Matsui](https://comsoc-community.org/assets/proceedings/comsoc-2018/KawanaMatsuiCOMSOC2018.pdf) on trading transforms. The extension used here shares stage weights while matching the setting of every competitor. Separate one-setting dimensions miss these cross-setting constraints.

For a regression where the pair graph misses everything, use the [Taylor–Zwicker magic square idea](https://doi.org/10.1016/0097-3165(95)90016-0). On a $k\times k$ grid, $k\ge3$, fill the upper left $(k-1)^2$ entries of a matrix $X$ with successive powers of three starting at one. Complete the last row and column so all line sums vanish. Price each cell at $M+X_{ij}$ with $M=1+\sum|X_{ij}|$. Allow scores below $kM$ and the tied rows. Only full rows and full columns tie. Indeed a tie must use $k$ cells, and the indicator $a$ then satisfies $a_{ij}-a_{ik}-a_{kj}+a_{kk}=0$ for $i,j<k$, since these coefficients lie between $-2$ and 2 and successive reduction modulo three forces zero. Two distinct indicator rows therefore differ by a constant one in absolute value, forcing entire rows. Identical indicator rows give a column. In any trade both sides must tie, so cellwise equality forces all columns and rows to occur equally often. The shortest trade has length $k$. Splitting the forbidden columns between two colors breaks every trade. The tests use $k=3$.

## Seven rows or eight on one marked loop

Write $A,B,H$ for the settings with A alone, B alone and both on. The bottom is $A\cap B$. Use these integers, taking the smaller of the two middle caps at the bottom.

| Weights on stages 0 through 7 | A | B | H |
|---|---:|---:|---:|
| 5 4 1 0 4 2 10 7 | 16 | 21 | 22 |
| 6 7 4 0 3 2 1 0 | 16 | 13 | 18 |
| 0 6 0 11 2 7 4 1 | 17 | 20 | 22 |
| 15 3 8 14 11 9 0 6 | 32 | 34 | 35 |
| 1 0 8 4 0 6 7 2 | 17 | 14 | 17 |
| 0 8 2 1 4 6 0 9 | 14 | 17 | 17 |
| 0 0 4 2 8 1 5 6 | 16 | 13 | 16 |

Exhausting all 256 supports verifies the four targets. Normalizing each row by its largest **stage weight** $M$ and using $(b+1/2)/M$ yields margin at least $1/30$. Seven are necessary already for the middle pair. The following seven demands form a clique by the pair test above, with digits naming stages.

| Setting | Demands |
|---|---|
| A | 023, 125, 136, 056 |
| B | 015, 26, 47 |

**Two cap positions per row.** Add a conflict whenever a nonface of A passes B and a nonface of B passes H. Sharing a row would require $b_A<b_B<b_H$. Likewise exchange A and B. This argument allows arbitrary dependence of the caps on both switches. The enlarged graph has this eight-clique.

| Setting | Demands |
|---|---|
| A | 012, 134, 046, 57 |
| B | 014, 136, 257 |
| H | 035 |

The original [eight-row table](third_row.md#one-loop-with-four-different-orders) attains this bound. In its more restrictive convention each switch controls separate rows. At least four must respond to B because A demands 012, 134, 046, 037 conflict pairwise and pass H. Likewise B demands 124, 025, 136, 067 force four rows responding to A. Thus the original four-four split is also optimal under that convention.

**How many rows need a third position?** Among seven-row solutions, the minimum is four. The table attains it. We raised the fifth row's A cap from the synthesizer's tight 16 to 17, merging two positions without changing a target.

For the lower bound, name the seven rows by the seven demands of the first clique. If at most three rows use more than two caps, designate three rows as unrestricted, allowing redundant designations. For each of the 35 choices, try assigning the remaining 71 demands in A, B and H. A row may take a demand only if no demand already assigned there forms a pair conflict with it. On the four restricted rows apply the additional two-position conflicts as well. Branch on the demand with the fewest available rows, trying each available row until some demand has none. The [exhaustive check](../../lab/test_row_trades.py) eliminates all 35 choices by these necessary conditions alone.

## Five rows for the nine-stage order-five complex

Use the two [disk images](../../lab/order_five.py) as generating faces. The 34 minimal nonfaces have 233 pair conflicts. Five demands 012, 034, 236, 146 and 57 conflict pairwise, giving a matching lower bound to these rows. The digits list weights in order from stage 0 to 8.

| Weights | Cap |
|---|---:|
| 603150420 | 11 |
| 352400102 | 9 |
| 321009746 | 12 |
| 054061132 | 11 |
| 002613244 | 9 |

Check all 512 supports. The same normalization yields margin at least $1/18$. The topology follows from the disk presentation. The lower bound concerns just these labelled faces.

Run **python -B lab/row_trades.py switch**, **python -B lab/row_trades.py middle** or **python -B lab/row_trades.py five** for synthesis. Run **python -B lab/test_row_trades.py** for the clique, obstruction and certificate checks. These are mathematical and finite computational results. There are no fabrication or player trials.
