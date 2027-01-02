# Move the gate one slot later

Write **24G5136** on seven tiles. A turn swaps two neighboring tiles. Every new order must still solve the puzzle. The challenge is to put G in the fourth slot, with the other tiles in any legal order.

The answer is **one turn on Even and four on Odd**. Both puzzles have 1,728 shortest solutions. If you tabulate how often G and any two named numbers occupy any three slots, every count matches. Even the histogram of distances between solutions matches. What the player can accomplish from this particular order still changes.

## Play the seven-switch comparison

Use the [gate rules](face_gate.md). Begin with G alone on and finish with all six numbers on and G off. Flip each switch once in the indicated order. Nothing may leave all seven off. With G off, any nonempty selection of numbers works. With G on, any selection of at most two numbers works. Three numbers require a listed triple, and four or more are forbidden.

| Board | Shared triples | Additional triples |
|---|---|---|
| Even | 123, 125, 134, 345 | 135, 146, 236, 245 |
| Odd | 123, 125, 134, 345 | 136, 145, 235, 246 |

These are the [matched seven-switch boards](face_trade.md). Each tile order is legal precisely when the numbers before G form a nonempty allowed set. The order within that set is free. Count **adjacent swaps of a complete solution**. The seven flips used to play it are a separate score.

On Even, exchange G and 5 to get **245G136**. On Odd, bring 6 to the gate.

~~~text
24G5136 → 24G5163 → 24G5613 → 24G6513 → 246G513
~~~

To keep 2 and 4 before G on Odd, the only possible addition is 6. Moving it from seventh to third or earlier costs at least four swaps. Dropping either original number would require at least three swaps with G, one out and two in. The departing number would also have to pass both newcomers. That costs at least five.

## A sharp delay bound for every observation order

Suppose two boards on $n$ numbers have the same joint timing counts for G and any $k$ numbers. Start from the same word with exactly $k$ numbers preceding G. If one board can delay G one slot in one swap, the other can do so in at most **$n-k$ swaps**.

Indeed, let $P$ be the set before G. The first board has an allowed size-$(k+1)$ extension of $P$. Counts with G in slot $k+2$ and all of $P$ before it force an extension on the other board as well. Move one extending number left through the free suffix and across G. Even from the last slot this takes at most $n-k$ swaps.

**The bound is attained for all $k\ge2$ and $n\ge2k+2$.** Use the [tight construction](face_trade.md) with $d=k+1$ pairs $(a_i,b_i)=(2i-1,2i)$. While G is on, allow all selections of size at most $k$. At size $d$ allow exactly the following.

* Choose one member from each pair. Even accepts an even number of second members and Odd an odd number.
* On both boards also accept $F-\{a_j\}+\{b_i\}$ for $F=\{a_1,\ldots,a_d\}$, $i\in\{1,2\}$ and $j\ne i$. Here minus and plus mean removing and adjoining a member.

If there are $m=n-2d$ extra numbers, none belongs to an allowed size-$d$ selection. No larger selection works before G. The extras preserve the timing proof. The only differing faces are the full choices, and any $k$ tracked labels leave a pair untouched. Switching that pair exchanges the parities without changing the tracked membership.

For the starting order rename the two choices $x_i,y_i$. Use $(b_i,a_i)$ on pairs 1 and 2 and $(a_i,b_i)$ elsewhere. Put the extra numbers in a block $D$ in any fixed order. Start with

$$
x_1\,x_2\,\cdots\,x_k\ G\ x_d\ D\ y_1\,y_2\,\cdots\,y_d.
$$

On Even, G can pass $x_d$ immediately. On Odd, bringing $y_d$ all the way left to pass G works in $n-k$ swaps. To see why nothing shorter works, consider any Odd destination with $d$ numbers before G.

1. If $y_d$ precedes G, it traveled from slot $n+1$ to slot $k+1$ or earlier.
2. Otherwise some $y_i$ with $i\le k$ enters and some $x_j$ with $j\le i+1$ leaves. For a full choice use $j=i$ because the all-$x$ choice has even parity. For a shared face use its added $b_\ell$ with $\ell=1$ or $2$. It contains $a_\ell=y_\ell$ and omits the other one of $x_1,x_2$. Thus $i=\ell$ and $j=3-\ell$ work.

In case 2, $y_i$ moves left at least $m+i+1$ positions and $x_j$ right at least $k+3-j$. Each displacement requires that many distinct pair orders to change. At most one pair, their mutual comparison, was counted twice. This gives at least $m+k+3+i-j\ge m+k+2=n-k$ swaps. Thus even with all pair permissions present, the difference between the two optima can grow without bound.

## Why fixing both words changes the answer

For the ordinary swap rule, **two gate boards with the same allowed numbered pairs have exactly the same distances between any two words they share**, including infinite distances. This holds for arbitrary downward-closed gate rules with every singleton allowed. In particular, matched timing counts for $k\ge2$ already imply it, by reading off each pair with G third.

### Removing an interior maximum

Call the number of labels before G the height of a word. Choose a shortest swap route, breaking ties by minimizing the sum of its heights. Suppose G moves right to height $r\ge3$, stays there through some numbered swaps, then moves left. Label the segment endpoints

$$
U\ G\ x\ S\quad\longrightarrow\quad V\ G\ y\ T.
$$

During the high part the prefix consists of $U$ together with $x$, equivalently $V$ together with $y$. The suffix changes from $S$ to a permutation $T$. If $x=y$, just sort $U$ into $V$ and $S$ into $T$ directly. The gate crossings were unnecessary.

Otherwise let $P$ be $U$ with $y$ removed, keeping its order. Move $y$ to the end of $U$. Replace the excursion with

$$
P\,y\,G\,x \ \to\ P\,G\,y\,x\ \to\ P\,G\,x\,y\ \to\ P\,x\,G\,y.
$$

Sort $P\,x$ into $V$ and $S$ into $T$ by adjacent inverted pairs. The shortened prefix $P$ is nonempty because $r\ge3$. It is a subset of the initial prefix. All other prefixes are unchanged as sets or are the final prefix. The replacement is legal. It exchanges only pairs whose final order differs from their initial order, each once. Every route must exchange all those pairs, so length cannot increase. At equal length the sum of heights strictly decreases, contradicting the choice of route.

Consequently every prefix larger than a pair is a subset of the starting or ending prefix. Indeed, before the first increase G can only shed labels, and after its last decrease it can only collect them. Any larger height in between would force an interior maximum of at least three. This route therefore works on the other board. Reversing the roles of the boards proves the distance claim, including reachability.

### Complete pair permissions

When every numbered pair is allowed before G, the swap distance equals the **Kendall distance** of the two words, the number of unordered pairs of symbols in opposite orders. The count includes G. Each swap changes one comparison. To attain the lower bound, write $A,B$ for the initial and final prefix sets.

* **Overlap.** Move the common part to the front of the initial prefix, preserving the order within each part. Move G left across the departing labels. Sort the suffix in its target order ignoring G. Move G right across the arriving labels, then sort the final prefix. Every exchange fixes a comparison that was wrong.
* **Disjoint.** Keep the initial first number $x$ and move G left to its right. Sort the suffix in target order ignoring $x$ and G. It now starts with the target's first number $y$. Change $x\,G\,y$ to $y\,G\,x$ through $x\,y\,G$ and $y\,x\,G$. The pair $xy$ is allowed. Move $x$ right to its place in the numbered order, then move G right over the rest of $B$. Again no comparison changes twice.

This gives connectivity and an optimal route without listing all solutions. The [shortest path graph](https://arxiv.org/abs/1705.09385) and [Kendall distance on an unrestricted Boolean hypercube, Gajjar et al.](https://cdn.aaai.org/ojs/21211/21211-13-25224-1-2-20220628.pdf#page=2) have direct precedents. Here some permutations are forbidden. The construction shows when the unrestricted distance survives those omissions. Compare the [classification of connected strategies](face_swaps.md).

## Equal distance histograms still allow different challenges

Suppose the pre-gate pairs are complete, the maximum prefix size is at most $k+1$, and timing counts match through $k$. Even the **ordered-pair distance histograms grouped by the two gate slots** agree.

Let $M_{s,t,r}$ count ordered pairs of prefix sets of sizes $s,t$ with intersection size $r$. Let $c_s(D)$ count size-$s$ prefix sets containing $D$, as in the [timing proof](face_trade.md). Counting choices of $j$ common elements gives

$$
\sum_r \binom rj M_{s,t,r}=\sum_{|D|=j}c_s(D)c_t(D).
$$

For $j\le k$ the right side is known. At $j=k+1$ only a pair of identical top sets can contribute, and their number is known from G's slot. Solve from largest $j$ downward to recover every $M_{s,t,r}$. Any two set pairs of the same type differ only by relabeling. Their internally ordered words therefore contribute the same Kendall distance histogram.

Yet a particular starting word can distinguish the boards in several ways.

**Farthest destination.** From **24G5136**, the maximum distance is 19 on Even and 20 on Odd. Reversal would give all 21 inversions, but **6315G42** has G fifth. Its only neighbor with G fourth is **631G542**, legal just on Odd. Moving G left once more gives **63G1542**, legal on both. Both graphs have diameter 20. No legal word can have a legal reverse, since the two pre-gate triples would have to be complements on the same board. The lists show no such pair. On Even the start **24G6135** reaches distance 20 at **531G642**.

**Number of best routes.** From **24G5136** to **25G4136** the minimum is three swaps on both boards. Just the middle block **4G5** reverses. Its two shortest reorderings pass through **G45** or **45G** respectively. The second requires 245, so Even has two best routes and Odd one.

**Fixed destinations with a gate constraint.** Keep at least two numbers before G throughout the rerouting. Transform **13G5246** into **15G3246**. Now the optima are **three and nine**.

~~~text
Even   13G5246 → 135G246 → 153G246 → 15G3246

Odd    13G5246 → 13G2546 → 132G546 → 123G546 → 12G3546
       → 12G5346 → 125G346 → 152G346 → 15G3246
~~~

Three is the inversion lower bound. On Odd, changing the prefix pair from 13 to 15 in one visit to a triple would require 135. Thus at least two visits and four gate swaps are necessary. The first visit that changes the pair brings in some $z$ outside 135. It must pass 5 and at least one of 1,3, then undo both comparisons because it follows all three in both endpoint words. The order of 3 and 5 must also reverse. These five numbered swaps give the lower bound of nine. The rule keeping G third or later matters. Without it both distances are three.

## Checks and limits

~~~console
python -B lab/test_face_reroute.py
python -B lab/test_face_reroute.py --full
~~~

The [independent check](../../lab/test_face_reroute.py) builds word graphs from the generated restrictions and searches them directly. It checks the delay formula through $k=6$ with zero, two and nine extra labels by testing every destination prefix. For all 114 labeled boards on four numbers it compares all word distances to those in the completion allowing every clique of the same pair graph. The full run checks all $1,728^2=2,985,984$ ordered pairs on **each** seven-switch board against the inversion formula and compares the two histograms.

These claims concern visible shortest words, uniformly counted for observations. Tile swaps edit a solution. No claim about simultaneous physical motion, manufacturing tolerance, hidden helper effort or human difficulty follows from their cost.
