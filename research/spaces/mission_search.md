# Two windows · finding a challenge inside a set of solutions

Put six paper tiles in a line. Swap neighbors to turn **12A | 3BC** into **13B | 2AC**. The divider just marks the middle. It does not block a swap. Try each row of the table separately, resetting to the same starting line.

1. Begin the line with a number and end it with a letter.
2. Keep exactly two numbers in the left half.
3. Check the first two tiles and the last two tiles. Two numbers or two letters always pass. A mixed pair must appear in its window, in the order shown.

Every swap must leave a valid line. Count swaps. Can you find the cheapest route, or show why there is none?

| Challenge | Left window | Right window |
|---|---|---|
| I | 1B, 3A, 3B | 1A, 1B, 2B, 3A, 3B |
| II | 1B, 3A, 3B | 1B, 2B, 3A, 3B, 3C |
| III | 3A, 3B, 3C | 1B, 2B, 3A, 3B, 3C |

For example, swapping A and 3 immediately gives 123 | ABC, which fails the middle count. Swapping 3 and B gives 12A | B3C, which passes II and III. The only materials needed to try the rules are the six labels and this table.

## The result

One entry changes between consecutive challenges. Each has exactly **72 valid arrangements**, with identical counts even after grouping by every number-versus-letter pattern. Their connectivity changes.

| Challenge | Sizes of connected groups under swaps | Minimum swaps | Shortest edit sequences |
|---|---|---:|---:|
| I | 72 | 12 | 7 |
| II | 30, 42 | 6 | 2 |
| III | 12, 24, 36 | Impossible | 0 |

### Solutions and a human lower bound

~~~text
I   12A3BC → 12A3CB → 12AC3B → 12CA3B → 12C3AB → 12C3BA → 12CB3A
           → 12BC3A → 1B2C3A → 1B23CA → 1B32CA → 13B2CA → 13B2AC

II  12A3BC → 12AB3C → 12BA3C → 1B2A3C → 1B23AC → 1B32AC → 13B2AC
~~~

To bring 3 into the left half for the first time, swap two numbers at the divider. Just beforehand the first two tiles must be a number and a letter, with 3 still on the right. On III every such pair begins with 3. That proves impossibility. On I and II only **1B** works. B therefore has to enter the second slot and leave it again. Both are swaps past a number, because there can be only one letter in the left half.

Before that first crossing of 3, changing the first letter requires swapping letters at the divider. At such an instant 3 is fifth. On II at least one letter swap, one number swap, the two movements of B through the second slot and two movements of 3 between slots four and five are necessary. This gives six.

On I, A and B cannot exchange at the divider before 3 crosses. That would leave 3C in the right window. The first letter must change from A through C to B. At successive required letter swaps the letter orders pass through ACB → CAB and CBA → BCA. Including the start ABC and finish BAC requires at least five letter swaps. The two divider swaps require different final letters. In between, 3 must leave the fifth slot to let that final letter change and then return. Including the entry and exit costs at least four swaps of 3 with letters. Add the two movements of B through slot two and one number swap to obtain twelve.

## One nine-control mechanism underneath

Use three stations numbered 1, 2 and 3, with respective control groups 123, 456 and 789. At a station exactly its three controls are on. Change one control per move. All singletons, all pairs and all three station triples are legal. For each row below also allow the listed mixed triples. No other position is legal.

| Station transfer | Extra triples in local labels |
|---|---|
| I, 1 to 2 | 12A, 12B, 1AC, 1BC, 23B, 2AC, 3AC, 3BC |
| II, 1 to 3 | 12A, 12B, 1AC, 23B, 2AC, 3AB, 3AC, 3BC |
| III, 2 to 3 | 12A, 12B, 12C, 1AC, 2AC, 3AB, 3AC, 3BC |

Read local 123 as the three departing controls in order, and ABC as the three arriving controls in order. For example, 12A on III means global 457. All three rows apply simultaneously. The board has 9 + 36 + 3 + 24 = 72 positions. Each transfer takes six flips because the six differing controls must each change and the displayed starting order works. An outside control can never occur in such an optimum.

**Why the windows work.** A shortest order is a permutation of the departing and arriving controls. A number removes its control, a letter inserts its control. The first flip must remove and the last must insert. After three flips the active count must be two, forcing two numbers in the first half. After one, three and five flips only pairs are present. After two flips a mixed start xY leaves the two numbers other than x together with Y. After four flips a mixed ending xY means x and both letters other than Y are on. Those two tests are exactly the two windows. All other intermediate cases have a single control on. This gives both directions of the translation.

The tile game changes **a solution** by editing its sequence. The underlying nine-control mechanism performs a sequence. This distinction is important for physical design. The [face compiler](face_lift.md) can realize the visible permission rules in its ideal guide model. On the default example it uses 18 bars and 70 plates. It does not enforce editing tiles. The six-tile version needs a player checking the windows. Neither version has had a physical drop test or human difficulty study. See also [clearance sensitivity](../universal/guided_robustness.md).

## How to discover more

The [search](../../lab/mission_search.py) first builds small catalogs of two-station missions. It then joins missions and searches for one edit request that behaves differently across all three. This avoids enumerating arbitrary nine-control boards.

**First, count without trying permutations.** A handoff cell records the last number removed and first letter inserted. On the three-by-three grid a mixed triple gives one edge joining its two cells. A vertical edge allows the last number to change. A horizontal edge allows the first letter to change. By the [swap classification](face_swaps.md) components of this grid correspond exactly to components of shortest words. In brief, a change of cell requires its connecting triple. Within a cell slide all earlier removals to the front and later insertions to the back, then freely reorder those two blocks. Any allowed connecting triple lets the corresponding pair of removals or insertions exchange.

Let $v_x,h_x$ be the two degrees at cell $x$, and $V,H$ the numbers of vertical and horizontal edges. With mixed faces limited to size three, every order visits its handoff pair. A cell contributes $(2+v_x)(2+h_x)$ orders. There are two orders of the other two removals, plus one early insertion possibility per vertical neighbor. The reverse calculation counts suffixes. Writing minus for removal and plus for insertion gives the complete schedule histogram.

| Pattern | Count |
|---|---:|
| $--+-++$ | $36$ |
| $-+--++$ | $4V$ |
| $--++-+$ | $4H$ |
| $-+-+-+$ | $\sum_x v_x h_x$ |

**Second, join compatible entries.** A connected grid needs at least eight edges. Search exactly eight out of eighteen possible triples, discard isolated cells to require every handoff to have an alternative, and keep $V\le H$ by common reversal before selecting challenges. Group by schedule histogram. Keep groups containing one-, two- and three-component missions. Join them in that order, requiring just one triple replacement between neighbors. Only two histograms survive these filters.

| Orders | Four pattern counts | Missions with 1, 2, 3 components | Ordered chains |
|---:|---|---|---:|
| 72 | 36, 12, 20, 4 | 72, 180, 18 | 288 |
| 74 | 36, 12, 20, 6 | 1,296, 774, 18 | 1,404 |

**Third, choose the actual puzzle.** Use the 36 universally legal orders in the first pattern. Fix one as start by independently relabeling numbers and letters. Test the other 35 as targets. Require I to take more swaps than II and III to be impossible. Maximize the finite gap, then minimize the easier cost and finally the sum of squared component sizes for balance. Break ties lexicographically. This gives 896 labeled chain-target choices in the first catalog and 1,344 in the second. The second catalog's top challenge uses the same two tile orders. It takes **18 swaps on I and 6 on II** and stays impossible on III. These are counts under declared filters. They include symmetries and imply no ranking of human enjoyment.

## Two size limits

**Nine controls are necessary** for three disjoint stations of equal pairwise transfer distance, each pair admitting some crossing pair, with equal shortest counts and three different numbers of strategies. The three distances are sums of station sizes, so the sizes coincide. At size one there is only one order. At size two the handoff graph is a subgraph of a square. For $k$ present cells, $e$ edges and $t$ adjacent edge pairs the number of orders is $k+2e+t$, by the same prefix and suffix calculation. A full four-control face instead gives 20 orders and one component. Enumerating the square gives just two counts with multiple possible component counts. Four orders allow one or four components, and eight orders allow one or two. Three distinct answers therefore require size at least three.

**Minimum orders for one connected strategy graph.** For $2\le a\le b$ departing and arriving controls with all cross pairs available, the exact minimum over downward-closed rules is

$$
(a-2)!(b-2)!
\left[(a-1)(b-1)(ab+2a+2)+\min\{2(a-1),a+1+2(b-a)\}\right].
$$

This gives 72 at three by three and 956 at four by four. It allows arbitrary higher-dimensional permissions. To prove a lower bound, keep a spanning tree of the handoff graph and drop every mixed permission above size three. This preserves connectivity and cannot increase the number of legal orders. At cell $x$ the prefix count is $(a-1)!+v_x(a-2)!$ and the analogous suffix uses $b,h_x$. After dividing the total by $(a-2)!(b-2)!$ and using $V+H=ab-1$, the excess over the first term in brackets is

$$
2(b-a)(V-a+1)+\sum_x v_x h_x.
$$

At least $a-1$ vertical edges connect the rows. At equality all rows are horizontal spanning trees. Every vertical edge then contributes at least two to the sum. Attain this by making each row a path starting in column one, and connecting those starts in a column path.

Otherwise the first term costs at least $2(b-a)$. To bound the sum, split the tree into maximal connected horizontal and vertical edge sets, ignoring isolated vertices in each direction. For $r$ such sets, their vertex counts sum to $ab-1+r$, so exactly $r-1$ cells meet both directions. Each contributes at least one. Either every row has a horizontal edge or every column has a vertical edge, since a missing row and column would isolate their intersection. Thus $r\ge a+1$. If $r=a+1$, the sets consist of full paths or trees on each parallel line and one perpendicular tree, possibly after transposition in the square case. Each parallel line must span since the $ab-1$ edges exhaust the capacities of these lines. The perpendicular tree contributes at least $2(a-1)$. Otherwise the sum is at least $a+1$. Together these bounds prove the minimum.

For the second construction, used when its term is smaller, make row one a path from column two through $b$, leaving cell $(1,1)$ out. Give all other rows spanning paths with endpoints in columns one and two. Join $(1,1)$ to every other cell in column one. Connect rows one and two in column two. This tree has $V=a$, with sum of degree products $(a-1)+2$. Both bounds are therefore attainable whenever selected by the formula.

## Reproduction and precedents

~~~console
python -B lab/mission_search.py
python -B lab/mission_search.py --orders 74 --rank 0
python -B lab/mission_search.py --mode catalog
python -B lab/mission_search.py --mode verify
python -B lab/mission_search.py --mode rules --pair 13
python -B lab/mission_search.py --mode bound --size 4 4
~~~

Verification enumerates all 720 permutations on each of the 2,358 retained missions. It checks the window test, counts all schedules, and partitions the words directly by swaps. It also searches the compiled nine-control rules for each top design and checks both bound constructions by direct state counting for $2\le a\le7$ and $a\le b\le8$.

[Bonsma](https://arxiv.org/abs/1009.3217) studies rerouting a shortest path one intermediate vertex at a time. On these permutation paths that edit is exactly a neighboring swap. [Smith, Butler and Popović](https://adamsmith.as/papers/fdg2013_shortcuts.pdf) search for puzzles by quantifying over possible plays. The local [station construction](face_atlas.md) prescribes separate solution spaces, and [gate editing](face_reroute.md) compares swap costs. Here the generator searches for a shared editing task across equal-count missions, with a minimum grid bound and a direct tile test. Historical priority remains open.
