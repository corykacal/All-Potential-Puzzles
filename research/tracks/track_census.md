# Six populations of synchronized tracks

**Finding.** The most prolonged escape in this study had exactly one path and no choices after excluding the immediate reverse. A designer who wants decisions should measure something besides distance. Size alone misleads too. In [Fogleman's Rush Hour database](https://www.michaelfogleman.com/rush/) the component with the most states, 541,934, needs only 15 moves. At height 6 with three tracks, a different set maximizes the contribution of the last track than the one that maximizes distance.

## Sampling frame and counting rules

Each track starts at height 0 and ends at H. Choose 2, 4, …, T turning heights in 1 through H−1. Require a strict descent from each peak to its following trough and a strict ascent from each trough to its following peak. Expand every monotone segment into unit height steps. For example, 32 denotes 0→3→2→H before expansion. Digits in this note are unambiguous because every H is below ten.

Choose an unordered set of n **distinct** tracks from this catalogue. Plain escape ignores which track is drawn on top. Joint states remember local indices, including which visit to a repeated height. Every step moves every index by one in either direction. All new heights must coincide. Each shared height change costs one. Turns within a single height are free. No optical or word rule applies here.

We keep time-reversed and height-reflected descriptions, which can become distinct when start and finish are assigned physical roles. We do not count permutations of the same set. Some populations overlap. A set in the T=4 catalogue also occurs at T=6 with the same H and n.

## Aggregate results

D is the minimum distance. G is D less the **largest** distance after dropping one track. Thus G>0 means every individual deletion makes the optimum strictly smaller. A zero gap says at least one deletion keeps D unchanged. It says nothing about the preservation of other solutions, observations or branch counts.

| H | T | n | Catalogue | Sets | G>0 | Max D | Ties at max D | Max G | Ties at max G |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 5 | 4 | 3 | 37 | 7,770 | 5,661 | 45 | 3 | 8 | 116 |
| 5 | 4 | 4 | 37 | 66,045 | 30,241 | 53 | 1 | 8 | 26 |
| 6 | 4 | 3 | 95 | 138,415 | 120,079 | 82 | 3 | 28 | 6 |
| 5 | 6 | 3 | 194 | 1,198,144 | 988,535 | 77 | 4 | 12 | 2,198 |
| 7 | 4 | 3 | 205 | 1,414,910 | 1,316,143 | 187 | 1 | 100 | 1 |
| 6 | 4 | 4 | 95 | 3,183,545 | 2,198,394 | 110 | 2 | 28 | 11 |

Across the six runs there were 6,008,829 evaluations and 4,659,053 strict results. Removing the duplicated H=5, n=3, T=4 subset gives 6,001,059 catalogue sets and 4,653,392 strict results before other equivalences. The [CSV](../track_census.csv) stores the two marginal histograms separately, omitting zero counts. Do not sum the two metrics into one population or infer their joint distribution.

## Representative maximizers

Each row gives one witness per objective. A slash separates tracks.

| H,T,n | Maximum distance | Maximum deletion gap |
|---|---|---|
| 5,4,3 | 3131 / 3232 / 4141 | 32 / 3131 / 4141 |
| 5,4,4 | 3131 / 3232 / 4141 / 4242 | 32 / 3131 / 4141 / 4242 |
| 6,4,3 | 3232 / 4242 / 5151 | 3232 / 4141 / 5141 |
| 5,6,3 | 313131 / 323232 / 414141 | 32 / 313131 / 414141 |
| 7,4,3 | 4343 / 5252 / 6161 | 4343 / 5252 / 6161 |
| 6,4,4 | 3232 / 4141 / 4242 / 5151 | 3232 / 4141 / 4232 / 5151 |

The 187-step case is a nested construction. Its distance follows from 2+5(2+5(2+5))=187. Restricting to unique shortest walks with a branch visited before the first goal is dequeued in the enumeration, 4243 / 5252 / 6161 gives 157 steps and G=70. The enumeration's branch counter is a diagnostic whose value depends on queue order in the goal layer. Use the full reachable graph or the shortest-path subgraph for intrinsic features.

## Discovery trail

An exploratory search drew 1,500 triples without duplicate tracks per draw at each H=5,6,7 with T=6. It rewarded D plus the smaller of D and the largest compulsory checkpoint detour. With dₛ and dₜ the two distance maps, that detour at v is dₛ(v)+dₜ(v)−D. This experiment was a source of candidates. It gives no global maximum claim.

| H | Turns | D | Max detour | Reachable tuples |
|--:|---|--:|--:|--:|
| 5 | 414143 / 323232 / 314131 | 57 | 34 | 265 |
| 5 | 413141 / 424131 / 323232 | 55 | 34 | 319 |
| 6 | 434353 / 215142 / 525252 | 78 | 92 | 290 |
| 7 | 615465 / 545453 / 625262 | 107 | 108 | 308 |

Use Python's Random(411) separately per H, catalogue ordered by turn count then lexicographically, sample three per draw. For the first example, a subsequent search sampled 200 heading schedules with Random(21), starting each at tooth 0, adding six independent integers from 2 to 5, redrawing each whole row until its end was at most 22. Enumerate all integer headings inside each turn interval. Group by relative phase, exclude start and finish, retain a phase only if it identifies a single reachable station and heading tuple. Favor larger detour, then larger minimum distance to either end, then fewer different gap sizes and a smaller sum of final headings. The retained schedule and the later optical, history and interaction tests are in [Crescent](crescent.md) and [interaction search](interaction_search.md).

## Verification recipe

1. For each track index precompute the adjacent indices that lead up and those that lead down. For each of the two directions, take the Cartesian product of those lists. Never mix directions.
2. Breadth-first search from all zeros. Record distances and add the counts of all predecessors one step nearer the start to count optimal paths. A goal may be dequeued once its predecessor layer is complete.
3. Repeat for every one-track deletion, caching by the remaining ordered catalogue IDs. Check that G is nonnegative and even. Projection preserves each common step, and every feasible distance has parity H.
4. Verify each population equals the binomial coefficient catalogue-choose-n. Sum each histogram separately. Both totals must match. The nonzero gap bins must sum to the strict count.
5. Use the [independent subset construction](../background/independent_checks.md) to cross-check the first two rows without enumerating joint index tuples. The [height theorem](../travel/height_bounds.md) checks nested cases and explains the difference between bend budgets.

These experiments used in-memory integer search. The CSV and these specifications preserve the aggregate evidence without storing millions of route dumps. No material properties or print settings enter the catalogue.
