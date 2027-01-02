# The damaged tilt card

A bead crosses a tray in 28 tilts. There are five shortest routes. Someone recorded the turns and the pads visited, then changed two entries. **Find the route and repair the record.** Neither column alone identifies the demonstration.

A second challenge uses the same tray. This time someone actually made one wrong turn. Get the bead home from wherever it stopped. The short solutions alone do not determine how hard that will be. Among 1,024 ways to wire the other moves while preserving all five solutions, only two keep recovery within sixteen extra tilts in every case.

## Try the seven turns

Start at pad 0. Finish at pad 13. Let the bead come to rest before each new tilt. A turn beginning upward is **0**, spelled **URDL**. A turn beginning downward is **1**, spelled **DRUL**. The other three directions finish the turn. Stops in the middle are legal and every shortest solution uses only whole turns.

The original demonstration took exactly seven turns. At most two entries below are wrong. The final pad is known and is outside the damage allowance.

| Turn | Reported bit | Reported next pad |
| ---: | ---: | ---: |
| 1 | 0 | 1 |
| 2 | 1 | 4 |
| 3 | 1 | 5 |
| 4 | 0 | 7 |
| 5 | 1 | 10 |
| 6 | 1 | 12 |
| 7 | 1 | 13, fixed |

Here is the complete board at the pads. The [flat tray construction](tilt_bound.md#decoding-every-attempted-move) gives the actual open cells.

| From | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Up first, 0 | 1 | 3 | 0 | 5 | 2 | 7 | 6 | 9 | 8 | 11 | 10 | 13 | 12 | 4 |
| Down first, 1 | 2 | 1 | 4 | 6 | 5 | 3 | 8 | 10 | 9 | 7 | 12 | 11 | 13 | 0 |

**Solution.** Both errors are in row one. Begin downward and land on pad 2. The correct bits are **1110111**. Another valid demonstration, **0000111**, differs from the damaged record in two bits and one pad. Thus it fits either column separately and fails the joint test. The bound below proves uniqueness.

**If the wrong bit was actually played**, following 0110111 puts the bead at 9. Two upward turns, 9 to 11 to 13, finish the puzzle. This is optimal even among unrestricted tilt sequences.

## The trade between repair and the number of solutions

Consider any deterministic binary machine with a start, one goal, minimum winning length $d\ge1$ and $S$ states. Count different shortest words. A card records all $d$ bits and the $d-1$ intermediate states, with one symbol per state regardless of its printed length. Damage changes any $q\ge1$ symbols or fewer, without moving or deleting positions. Every original card must be uniquely recoverable. This means pairwise Hamming distance at least $2q+1$. Smaller distance allows a damaged card midway between two originals.

Let
$$
H=S-d-1,\qquad h=\lfloor H/q\rfloor.
$$

**Theorem.** The number $K$ of shortest solutions satisfies $K\le2^h$. If $K$ is odd there is a sharper bound

$$
K\le M(h)=
\begin{cases}
1&h=0,1,\\
3^{h/2}&h\ge2\text{ even},\\
5\cdot3^{(h-3)/2}&h\ge3\text{ odd}.
\end{cases}
$$

Both bounds are attainable separately within the state allowance whenever $d\ge qh+1$. The attaining moves can be permutations. At the minimum overhead $H=qh$, reaching $2^h$ requires $d\ge qh+1$ as well. The result gives upper bounds for shorter lengths without asserting they are tight there.

For the seven-turn challenge $S=14,d=7,q=2$. The ordinary maximum is eight. The largest odd count is five. With the same length and state allowance, here is the effect of requiring more repair.

| Correctable entries | Most shortest wins | Most if odd |
| ---: | ---: | ---: |
| 1 | 64 | 27 |
| 2 | 8 | 5 |
| 3 | 4 | 3 |
| 4, 5 or 6 | 2 | 1 |
| 7 or more | 1 | 1 |

The restriction to odd counts is useful in inverse design. It excludes every nontrivial power of two. See the [unprotected state-count problem](../universal/solution_size.md#the-largest-odd-number-of-wins) for the effect without a repair requirement.

### Why sampling the path works

Keep only states and edges on shortest wins. As in the [minimum state argument](../universal/solution_size.md#minimum-state-theorem), each state belongs to a unique depth, its distance from the start. Let $w_i$ count the states at depth $i$. Both endpoint widths are one and $\sum_{0<i<d}(w_i-1)\le H$.

Between fixed states at depths at most $q$ apart there is at most one shortest-path segment. Two segments of length $j\le q$ could be spliced to the same prefix and suffix. Their cards would differ in at most $j$ turns and $j-1$ intermediate states, too few.

Now sample the intermediate states at depths in **any one residue class modulo $q$**. Include the fixed endpoints. All gaps are at most $q$. The sampled states determine the entire winning word, even if this class has no internal sample. Join two successive sampled states by a single edge if the intervening segment exists. This makes a simple layered graph with exactly $K$ paths. Every path expands to a shortest win by splicing.

Across the $q$ classes the sums of excess widths add to at most $H$. Choose one costing at most $h$. Its path count is at most the product of its widths, bounded by $2^h$ since $w\le2^{w-1}$. If $H=qh$ and $K=2^h$, all classes spend exactly $h$ and can only use widths one and two. Each has $h$ width-two layers. Those $qh$ distinct depths require $d\ge qh+1$.

### The sharp odd bound for a simple layered graph

Suppose a simple layered graph with one start and one end has odd path count and total excess width $b$. Delete states lying on no path. Cuts through a singleton or between layers with all possible joining edges split the count into independent factors. The remaining blocks have widths at least two with a missing edge at every internal join. Each block contributes an odd factor. In particular a block consisting solely of a layer of width two is impossible.

A block of cost $b\ge2$ contributes at most $M(b)$, even without imposing oddness inside the block once the single two is excluded. Bound the number of possible state tuples by partitioning the block into groups and ignoring joins between groups.

* If the first width is $u\ge3$, take it alone, giving $u\le M(u-1)$ possibilities. If that would leave exactly one layer of width two as the entire remainder, take the pair instead. A missing edge gives at most $2u-1\le M(u)$.
* If the first width is two, take the next width $v$ with it. This gives at most $2v-1\le M(v)$. If the entire remainder would be one more two, take all three. Among the $4v$ tuples at least two are missing at each join and the two chosen exclusions overlap in at most one tuple. Thus at most $4v-3\le M(v+1)$ survive.

Repeat. The inequalities follow by checking the first two values in each range and then increasing the argument by two, which triples $M$ from argument two onward. Group bounds multiply to at most the bound for their total cost. Combining two odd costs uses $5^2\le3^3$, and the other combinations give equality for costs at least two. This also combines the independent block factors. Costs zero or one allow only the odd count one. Since $M$ is nondecreasing the sampled graph proves the claimed bound.

## Building either optimum

Choose a hidden binary string $x_1,\ldots,x_h$. For the full count allow every string. For the odd count split the string into pairs, with one triple first if $h$ is odd. Within each group forbid consecutive ones. Each pair has three choices and the triple has five. The case $h=1$ for the odd count just uses a forced word.

Set $x_0=0$. For each $i=1,\ldots,h$ emit

1. the change bit $x_{i-1}\mathbin{\mathrm{xor}}x_i$,
2. then $q-1$ copies of $x_i$.

Finally emit $x_h$, using zero if $h=0$. Pad with forced zeros to reach $d$.

Use two states remembering $x_i$ at each of its $q$ internal depths. At a change bit the old state and the emitted bit determine the new state, so the local ban on consecutive ones is enforceable. All other layers use one state. The total is $d+1+qh$. In the forced odd case $h=1$ use only $d+1$.

Take two different hidden strings. Let $a$ be the number of positions where they differ and $b$ the number of runs of these disagreements. The binary words differ in $(q-1)a+2b$ positions. The change bits, including the final return to zero, mark the two ends of each run. The pads differ in $qa$ positions. Thus the bit distance is at least $q+1$, the pad distance at least $q$ and the joint distance at least $2q+1$. The guarantees cover three different tasks.

* Up to $q$ erroneous entries anywhere on the combined card are correctable.
* Up to $\lfloor q/2\rfloor$ wrong turn bits are correctable with **no** pad reports.
* Each nonempty set of at most $q$ wrong turn bits actually played must miss the goal. Fixing that physical mistake is a separate movement problem.

The [decoder](../../lab/repair_puzzle.py) keeps the smallest cost to each reachable state at each depth, charging one per disagreement with the damaged card. It tracks ties and a predecessor. This is ordinary shortest-path decoding on a layered graph. With two states per layer it takes linear time. Known erasures are free to ignore. The same proof gives recovery for $e$ changes and $s$ known erasures whenever $2e+s\le2q$.

### A stronger state bound for one wrong turn

Suppose **the turn bits alone** must correct one change, so their minimum distance is at least three. Even if the solution length is free, any binary deterministic puzzle of this kind requires

$$
S\ge 2+4\log_2 K.
$$

For $K=2^h$ the construction with $q=2$ attains this using $2h+1$ turns. Equality forces that length.

Indeed apply the sampling argument with step two. Parallel segments of length at most two are forbidden by bit distance. Between fixed endpoints at most four turns apart there can be at most **two** segments. Three binary strings of length at most four give sum of pairwise distances at most eight because each position contributes at most two. Three distances of at least three would need nine.

In either sampled graph write $v_1,\ldots,v_l$ for its internal widths and $C=\sum v_i$. Keep alternate layers of that graph, together with both endpoints. Given the kept states there are at most two possibilities for each omitted state by the four-turn argument. Multiplying the bounds for the two choices of kept layers gives

$$
K^2\le\prod_{i=1}^l(2v_i)\le2^C.
$$

The two original samples partition all internal layers, giving $4\log_2 K\le S-2$. Equality forces each $v_i$ to be one or two. For $K=2^h$, the bound $K\le\prod v_i$ forces at least $h$ twos in each sample. This spends all $4h$ internal states and fixes the length.

With fourteen pads even varying the length cannot reach **seven** such wins. The smaller sample uses at most six internal states. The only width lists of total at most six with product at least seven are $(2,2,2),(3,3),(2,4),(4,2)$. With two layers the four-turn argument bounds the count by twice the smaller width, at most six. With three twos there are either eight paths or at most six, since one missing adjacency eliminates at least two assignments. This proves the five-win odd optimum for turn-only single correction even without a length restriction.

## How the physical tray handles mistakes

For either bit the specified forward edges form a partial injection. A fixed change bit maps the two old values to different new values, and repeats or the final return use at most one predecessor per bit and target. Complete each bit to a permutation by matching its unused sources and targets in increasing depth order.

No added edge advances. At every depth prefix, the existing forward edges have at least as many sources as targets there. Thus unused targets accumulate at least as fast as unused sources. Consequently a length-$d$ win must use only the original edges. The two permutations allow recovery from every pad because inverses are positive powers on a finite set and every pad lies on a forward path from the start.

Order indices by depth. Each prescribed forward edge jumps at most three indices. An added edge within a depth moves at most one index forward. Total positive displacement per permutation is thus linear in $S$, and total negative displacement has the same magnitude. The [sparse planar construction](tilt_bound.md#a-matching-flat-construction-with-a-smaller-option-for-local-actions) consequently uses $O(S)$ open cells. This measures open area, without bounding the whole enclosing rectangle linearly.

The physical shortest solutions are exactly the two spells per bit concatenated according to shortest words. Each has $4d$ tilts, including exactly $d$ of each direction. In contrast to [fixing the weight of the binary word](../spaces/solution_prior.md), the uniform direction counts here follow from the physical spells. The spells differ in two positions, so the full aligned tilt transcript alone has distance at least $2q+2$ and corrects $q$ direction substitutions. This concerns recorded commands. A single executed direction change can interrupt a turn, which is outside the whole-turn recovery test below.

### Choosing the best unused moves

For the five-route example, fix the exact forward graph and vary only the unused permutation edges, allowing only nonadvancing completions. A wrong turn means toggling one bit of a shortest word and carrying out the entire resulting word. Recovery is measured **after** those seven turns. From a pad at depth $i$ the exact remaining minimum is $7-i$ turns. Each move advances at most one level and a shortest suffix always exists.

The [search](../../lab/repair_puzzle.py) tries all such permutations. The first bit has 64 completions and the second has 16. These counts can also be obtained by visiting unused sources in increasing depth order and multiplying the numbers of still available nonadvancing targets. Evaluate all 35 combinations of demonstrated solution and error location.

| Worst additional turns | Number of completions |
| ---: | ---: |
| 4 | 2 |
| 5 | 12 |
| 6 | 175 |
| 7 | 835 |

Break the tie at four by minimizing total additional turns over the 35 cases. The table at the start needs 80 turns in total. Its cases take one, two, three and four extra turns with frequencies 8, 16, 4 and 7. This finite optimum fixes the forward graph and allows arbitrary raw tilts during recovery.

### Why no other seven-turn encoding improves recovery

There is a stronger finite optimum. Among **all** machines on at most fourteen pads with two permutation turns, exactly five shortest wins of length seven and single-change correction from the bit record alone, the best worst recovery is four turns. Among those matching four, the least total over all 35 slips is 80. We can exhaust this class by first proving the shape of its shortest paths.

Each of the two parity samples has three internal layers. Their widths sum to at most twelve together. A sample with sum at most five has product at most four, so both sums equal six. Three positive widths summing to six with product at least five can only be three twos or a permutation of $1,2,3$. In the latter case a central singleton gives exactly six paths since all states are live. With an outer singleton, only two other layers remain and the four-turn bound gives at most twice the smaller width, namely four. Therefore all six live layers have width two and all fourteen pads are used.

In each parity sample the five tuples form a subset of the eight binary triples. Both internal joins must each miss exactly one adjacency. A missing adjacency excludes two tuples, two missing at the same join exclude four, and a single missing one leaves six. To exclude exactly three, the two missing adjacencies must agree on their middle state.

Now look at the five joins between internal layers in the original graph. The first and last are matchings by uniqueness of two-step paths from the start or to the goal. Every consecutive pair of joins has exactly three two-step paths by the sampled description. Next to a matching we thus need a three-edge join. Next to a three-edge join we need a matching, since another join with at least three edges would give at least four paths by liveness. The five joins alternate. After renumbering along the three matchings, the two missing adjacencies both forbid 11 as in our construction.

On a three-edge join, determinism and injectivity of each turn force the two labels up to interchange. This also holds at the start and finish. Each matching has to use both labels too. Compare the hidden string 000 with the one changing just that matched pair to ones. Only three bits can differ and distance three forces all three to differ. Hence all remaining freedom consists of interchanging labels independently at each step. A global interchange is immaterial, leaving 64 choices of labeling.

The [exhaustive audit](../../lab/repair_puzzle.py) enumerates all nonadvancing completions for each labeling and replays every slip. It finds 65,536 candidates before identifying any remaining symmetries. Of these, 55,374 need seven turns in the worst case, 9,978 need six, 176 need five and eight need four. The minimum total at four is 80. This proves the optimum within the stated class by finite enumeration. It makes no claim about mechanisms with different observations, move counts or numbers of pads.

## Prior results and checks

[Kiely, Dolinar, McEliece, Ekroot and Lin, Theorems 6–8](https://doi.org/10.1109/18.556665) relate span length, distance and the number of trellis vertices for linear codes. Their [shifted runs of ones](https://scispace.com/pdf/trellis-decoding-complexity-of-linear-block-codes-w2gqkdwu4r.pdf#page=5) include the unrestricted construction here for $q\ge2$. Each hidden bit toggles a run of $q+1$ output positions with shift $q$. Minimum-disagreement decoding follows the established [Viterbi approach](https://doi.org/10.1109/TIT.1967.1054010). The questions addressed here allow nonlinear sets of shortest words, count pad reports in the damaged card, optimize odd counts and require a physical implementation with invertible pad actions. No historical priority is claimed.

The tray uses the free-tilt decoder shared with [Three Clocks](../travel/three_clocks.md#eleven-rows-of-cells). Here a bad card entry may occur at any depth. One could also use [eight-tilt routing](tilt_router.md) if several marked balls need to follow these permutations. The example uses a single bead. For distinguishing all observations after mistaken commands see [the checkpoint comparison](attempt_transfer.md).

~~~console
python -B lab/repair_puzzle.py --table --turns 0110111 --pads 1 4 5 7 10 12
python -B lab/repair_puzzle.py --h 3 --errors 2 --all
python -B lab/repair_puzzle.py --h 8 --errors 3
python -B lab/repair_puzzle.py --audit
python -B lab/test_repair_puzzle.py
~~~

The [tests](../../lab/test_repair_puzzle.py) enumerate simple-layer path counts through excess eight. They compare all shortest words and direct moves on 30 generated trays. The tuned example has 1,826 open cells. The checks include every corruption of at most two card symbols using the fourteen pad labels and two turn labels, and a fresh search on actual open cells after each of the 35 one-turn execution mistakes. The math uses deterministic actions and aligned recordings. The physical evidence is discrete full-tilt simulation. There has been no Lean proof, friction study, physical build or player test.
