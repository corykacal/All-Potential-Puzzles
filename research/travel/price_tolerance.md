# How much error can a reversible puzzle tolerate?

A player takes an entrance to a common room and picks an exit. Write down the two row IDs. The goal is to make exactly the following nine answers possible within a fixed total travel allowance. A one means that the pair is wanted.

~~~text
        exits
        A B C D
    1   1 0 1 1
    2   1 1 0 1
    3   0 1 1 0
    4   1 0 0 0
~~~

The designer can make copies of the middle room. A visitor can freely mix entrances and exits that meet there. An attempted return to the start is possible and consumes travel. The available travel is exact, but every row's travel cost can vary by a fraction $\rho$ in either direction.

| Required error tolerance | Fewest middle rooms for the same nine answers |
|---|---:|
| $0\le\rho<1/8$ | 2 |
| $1/8\le\rho<1/5$ | 3 |
| $1/5\le\rho<1/2$ | 4 |
| $\rho\ge1/2$ | Impossible in this model |

The discontinuities are real under the stated scoring rule. The player wins on equality, so a wrong answer just touching the allowance already disqualifies a design. Below we derive a general law for arbitrary nonempty Boolean tables and give an exact [offline compiler](../../lab/tolerance.py). No device has been fabricated or calibrated for this error model.

## Physical contract

Use one start S, one finish T and $d$ interchangeable-looking but disconnected middle stations. Every row runs between S and a middle station or between a middle station and T. Each row projects to one ID on its own side. Parallel rows and repeated IDs on different copies are allowed. Travel in either direction pays the positive nominal price of that row, subject to the error bound. Stop at the first hit of T. An affordable finish must use precisely two forward rows. Every requested pair needs exactly one affordable realization. Other pairs and all returns to S must fail. The player may select a physical copy. Requiring a unique choice *before* knowing the desired exit would be a different interface.

Every price may vary between $1-\rho$ and $1+\rho$ times nominal. Require correctness for every such assignment with the same cap, including the two uniform extremes. A price can vary between visits, or stay fixed per row. Either version gives the same answer. Calibration based on observing the realized prices before setting the cap is outside the model.

**The accepted physical encodings cannot switch.** Consider the assignment with all costs high. For each required pair its unique affordable route remains affordable under every other assignment. At the all-low assignment even one more affordable walk would break exactness. Hence we can partition physical first-hit walks once and for all into the intended records and the rest. Let $G$ be the largest nominal cost of an intended record and $H$ the least nominal cost of everything else. With a nonempty family a return and a finish always exist. A cap exists exactly when

$$(1+\rho)G < (1-\rho)H.$$

This one-sided comparison uses both worst cases, possibly realized on different days. It does not assume that their errors occur simultaneously in one trial.

## A combinatorial object for each room

A **Ferrers graph** is a bipartite graph in which the nonempty neighborhoods on one side are nested under inclusion. Its **height** here is the number of distinct nonempty neighborhoods on the entrance side. Counting on the exit side gives the same number by transposing the staircase. A rectangle has height one.

At a middle station, discard all rows used by no intended walk. Two live entrances with the same ID are impossible. Substituting the cheaper for the more expensive would duplicate an affordable pair. The same goes for exits. Sort the entrances by price. Every exit affordable after a dearer entrance is affordable after a cheaper one. Thus the accepted pairs at this station form a Ferrers graph. Different stations have disjoint accepted pairs by uniqueness. Together they partition all the ones in the table.

Write $P_R(M)$ for the fewest edge-disjoint Ferrers parts of height at most $R$ partitioning the ones of table $M$. The parts may share row and column IDs. They cannot share a one. At height one this is the rectangle partition problem. At unlimited height it is the ordinary [Ferrers partition number studied by András London](https://arxiv.org/abs/2603.00593). The connection between nested neighborhoods and additive thresholds is classical. See [Diaconis, Holmes and Janson on bipartite threshold graphs](https://pmc.ncbi.nlm.nih.gov/articles/PMC2930250/).

## Price separation theorem

Fix a nonempty partition with maximum height $R$. Let prices be positive integers and require $H-G\ge g$ for integer $g\ge1$. Then the smallest possible maximum intended price is

$$G_{\min}=\lceil Rg/2\rceil+(R-1)g+1.$$

The condition on all backward walks is essential to the first term. It couples the price of the cheapest entrance to the entire range of distinguishable levels.

### Necessity

Take a height-$R$ part. Choose one entrance from each strict level of decreasing neighborhoods. For each level $i=0,\ldots,R-1$ choose an exit lost at the next level, treating the next neighborhood after the last as empty. Write $a_i,b_i$ for the selected entrance and exit prices. In this station they form a triangular table, where $i,j$ is intended exactly for $i\le j$. The same pair may be intended elsewhere when it is forbidden here. This physical walk is still forbidden here.

Each diagonal satisfies $a_i+b_i\le G$. Each adjacent forbidden pair satisfies $a_{i+1}+b_i\ge G+g$, so $a_{i+1}-a_i\ge g$. In particular $a_{R-1}\ge a_0+(R-1)g$.

Enter by the first row, return through it, enter again by it, then take the last exit. This illegal record costs $3a_0+b_{R-1}\ge G+g$. Subtract the last diagonal inequality. It follows that $3a_0-a_{R-1}\ge g$, hence $2a_0\ge Rg$. Finally $G\ge a_{R-1}+1$. Together these prove the claim. The same reasoning for positive real prices yields the strict bound $G>(3R-2)g/2$.

### Construction

Use the same global $R$ even on shorter parts. Rank each nonempty entrance neighborhood from largest to smallest, starting at zero. Ties get the same rank. Let $j$ be the last rank that accepts a given exit. Give the two types of row prices

$$a_i=\lceil Rg/2\rceil+ig,\qquad b_j=1+(R-1-j)g.$$

A direct crossing costs $G_{\min}+(i-j)g$. Exactly the intended pairs qualify at cap $G_{\min}$. A backward move must return to S before any finish. Every such round trip adds at least $2\lceil Rg/2\rceil$, even if the return uses a different entrance or the final trip uses a different station. Any last pair costs at least $\lceil Rg/2\rceil+1$. Their sum is at least $G_{\min}+g$. More returns only increase the total. This proves the formula for every partition. ∎

## Robust station theorem

The supremum of the achievable relative tolerance for a fixed partition of height $R$ is

$$\rho_*=\frac{1}{3R-1}.$$

The endpoint is excluded. In fact set $g=H-G$ for any nominal design. The strict real lower bound implies $\rho<g/(2G+g)<1/(3R-1)$. Conversely take $g=2m$ in the construction. Then $G=(3R-2)m+1$ and the admissible tolerance approaches the stated limit from below as $m$ grows. This also proves that using arbitrarily precise real nominal prices cannot reduce the number of rooms.

For a rational request $\rho=p/q$ below this threshold, take any positive integer $m$ satisfying $m(q-(3R-1)p)>p$. Multiply all constructed prices by $q$ and set the integer cap to $(q+p)G$ using the pre-scaling $G$. This exhibits an exact integer implementation for the requested relative error. The numbers can grow near a threshold.

Consequently **the least number of middle stations is $P_R(M)$**, with $R$ the largest permitted height satisfying $(3R-1)\rho<1$. Clip $R$ to the smaller table dimension, also when $\rho=0$. At $\rho\ge1/2$ even a single nonempty room is impossible. For the [triangular family](../boards/spine_tradeoff.md) of size $k$ each part covers at most $R$ diagonal entries, since their representatives force strictly different neighborhoods. Consecutive groups of at most $R$ rows attain this, giving exactly $\lceil k/R\rceil$ rooms. Equivalently, with $d$ rooms the sharp threshold is $1/(3\lceil k/d\rceil-1)$.

## Replaying the experiment

~~~console
python -B lab/tolerance.py 1011 1101 0110 1000 --error 1/8
python -B lab/tolerance.py 111 011 001 --height 3 --gap 3
~~~

For the first command the compiler chooses three rooms, eleven rows and a cap of 45. Zeros mean an absent connection. Nonzero entries are nominal prices.

| Room | Entrance prices 1 to 4 | Exit prices A to D |
|---|---|---|
| I | 16, 32, 0, 0 | 8, 0, 24, 8 |
| II | 0, 32, 16, 0 | 0, 8, 24, 0 |
| III | 0, 0, 0, 16 | 24, 0, 0, 0 |

The dearest intended pair costs 40. At the high extreme that becomes 45. The cheapest forbidden finish costs 56. At the low extreme that becomes 49. With the same logic a physical cost represented by travel must include the entire paid segment. An unnoticed reversal, shortcut or displacement between rooms breaks the hypotheses. A separate tally can always be tested first.

### How to check minimality without trusting the optimizer

For a nonempty set of ones $A$, choose its first pair $e$. Try every subset $F$ containing $e$ whose row neighborhoods are nested with at most $R$ nonempty levels. Then $P_R(A)=1+\min_F P_R(A\setminus F)$ with $P_R(\varnothing)=0$. Every partition has one such part, and adjoining that part to a residual partition is valid. For the nine-pair example the values for heights one through four are $4,3,2,2$. This gives the table at the top.

The compiler uses this recurrence with at most 16 accepted pairs, then minimizes maximum height at the best station count, then minimizes physical row count at that height. The gap option refers to a nominal integer difference. The error option rescales for one fixed relative bound. The printed error supremum belongs to the partition under redesign. It is not an assertion that the displayed fixed cap works at every smaller tolerance than that supremum.

## Scope of the research claim

[Tolerance.lean](../../proofs/Tolerance.lean) checks the indexed triangular inequalities, rigidity of the selected prices at equality, attainment, and the rational threshold with one fixed cap. The file writes $d=R-1$. Extracting these levels from arbitrary rooms, handling cross-room returns, and proving the partition reduction are handwritten here.

Run `python -B lab/test_tolerance.py --full` for an [independent price search](../../lab/test_tolerance.py) on 18 triangular cases and exact arithmetic checks on all 673 nonempty binary tables with one through three rows and columns. These include 2,692 robust boards. The finite tests do not certify a particular physical device.

The Ferrers decomposition itself has prior art. The claims here are the extra price cost forced by physical returns, the sharp bounded-height translation under error, and the inverse procedure for designing the physical connections. No assertion of historical priority is needed for these tests. The underlying mechanical assumption is reversible access with positive additive costs. Latches that remember an entrance, one-way devices, observed errors, and extra visible markings that let a judge distinguish mistakes require a different analysis.
