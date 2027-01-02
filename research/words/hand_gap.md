# The third peg

Wind a single cord around five pegs. Any **three** pegs must hold it. Any **two** must let go. You get 22 turns.

In [Tom Verhoeff's May 2026 preprint, Section 8, second question](https://arxiv.org/pdf/2605.27617#page=17), this is the first open case after four pegs. We obtain the following minima in the free-group model, with a small exhaustive certificate.

| Pegs $n$ | Removals triggering release | Shortest winding |
|---:|---:|---:|
| 3 | 1 | 10 |
| 4 | 2 | 16 |
| 5 | 3 | **22** |
| 6 | 4 | **28** |
| 7 | 5 | **36** |

The first two lengths are known. The indexed abstract of [Machina Mathematica](https://lean.up.railway.app/), “Minimum winding lengths for k-out-of-n picture hanging, and the open case 3-out-of-5”, also reports 22 for five pegs using projections and a different enumeration. Treat our five-peg result as an independent replication. We have not checked their proof files or established priority for any of the larger cases.

[A sharper schedule](peg_orders.md) now gives upper coefficient two. The following standalone construction gives coefficient four with a simpler block rule.

More generally, writing $L(n)$ for the minimum when three survivors are required and using base-two logarithms, we obtain

$$
n(\log\log n-O(1))\ \le\ L(n)\ \le\ 4n\lceil\log\log n\rceil .
$$

Thus the order of growth is **$\Theta(n\log\log n)$**. The upper bound uses only whole passes through the pegs. The lower bound allows arbitrary schedules, unequal numbers of turns and either winding direction at every step. The leading constant is open. These are proposed results for review.

## Try five pegs

Use five upright pegs in a line, a long thread and a common home mark in front. Keep the start fixed at home. Use a separate winding for each trial, or record the turns on paper.

1. Take the other end from home around one peg and back, using the same approach each time. Lay later thread higher. Write a lowercase letter for clockwise and a capital for counterclockwise.
2. Finish at home above the start. Pick any two pegs to leave standing. The thread must straighten between its ends while staying below the tips. Try all ten pairs.
3. Repeat for all ten choices of three survivors. Every triple must catch. Pull all pegs to reset.

**Hint.** One peg needs six turns. Each of the others gets four. Try hiding the six turns in the gaps of a four-peg solution.

### Answers

Read each line left to right. Spaces between groups of turns would have no effect.

~~~text
3   abABcbaBAC
4   abAcBdbaDCdBcACD
5   ebAcBdEbeaDECdBcAeCEDa
6   aefbAcBdFEbfeaDFECdBcAefCEFD
7   afgdeAbcaGFCDEgfBGFcbAdeBfgEDedEDCFG
~~~

To test a choice, cross out all missing pegs and erase neighboring inverse turns until stuck. An empty result means free. For five pegs, deleting the six e turns and starting at the last a gives the four-peg answer. The choice of **where** to place the extra turns matters. A sixth peg can use the same six gaps. A seventh cannot simply join them.

### Which physical model?

This uses the [monotone-height thread](../puzzles/hand_thread.md#which-motion-is-scored) and the [picture-hanging word model of Demaine et al.](https://erikdemaine.org/papers/PictureHanging_TOCS/paper.pdf#page=7). The ideal cord is a graph over height with slack supplied at the ends. Its projection is a based loop in the plane punctured by the standing pegs. Standard disjoint approaches give the free generators, and a planar contraction lifts by keeping each point's own height. The cost counts the original trips from home. Peg removal, testing and reset are separate.

Restricting to a subset of labels is a homomorphism. If a projection vanishes, every smaller projection vanishes too. Thus checking pairs and triples suffices. This is $(n-2)$-out-of-$n$ when the first argument counts **removed** pegs. Uncontrolled overcrossings, an end slipping over a post, insufficient slack and friction invalidate a naive tug test. See [Verhoeff, Section 7](https://arxiv.org/pdf/2605.27617#page=16). No physical trial or fabrication is claimed.

## A short recipe for any number of pegs

Verhoeff's [Theorem 14](https://arxiv.org/pdf/2605.27617#page=12) gives $6n\log(n/2)$ turns for powers of two. We use a different ingredient from the [simply 3-suitable permutation problem](https://www.sciencedirect.com/science/article/pii/S0012365X11002627). We need a list of orders in which every triple is at some point neither increasing nor decreasing relative to the base order.

Number the pegs $0,\ldots,n-1$ temporarily. Write them as $d=\lceil\log n\rceil$-bit strings. Give the $d$ bit positions distinct binary tags of $t=\lceil\log d\rceil$ bits each. For tag coordinate $i$ let $J_i$ be lexicographic order after flipping the bits whose tags have a one at $i$. Keep the original peg names. These orders can be streamed by enumerating all $2^d$ bit strings in order, applying the same flips and skipping outputs at least $n$.

For $a<b<c$, the first differing bit of $a,b$ cannot equal the first differing bit of $b,c$. Otherwise the middle string's bit would have to be both one and zero. A coordinate distinguishing those two tags reverses exactly one of the comparisons.

**The four-pass detector.** For each $J_i$ in succession wind these four passes.

| Pass | Order | Direction |
|---:|---|---|
| 1 | Base | Clockwise |
| 2 | Reverse of $J_i$ | Counterclockwise |
| 3 | Reverse of base | Clockwise |
| 4 | $J_i$ | Counterclockwise |

On two pegs $J_i$ agrees with either the base or its reverse. Accordingly passes 1 and 2 cancel, or passes 2 and 3 cancel, and the rest clears. Here is the full triple check with the three survivors renamed in base order.

| $J_i$ on the triple | Freely reduced detector |
|---|---|
| abc or cba | empty |
| acb | abcBCAcbCB |
| bac | abABcbaBAC |
| bca | abcACBcbaBCA |
| cab | abcBAbaCAB |

Every nonempty result starts with ab. At a join only the ending A can cancel the next a. That leaves C beside b. These one-letter losses at either end of a block cannot meet. Since every triple has a nonmonotone order, its full projection survives. This proves the upper bound.

For instance, 256 pegs need just three detectors, a total of 3,072 turns before cancellations. This construction is for scale. Use the shorter answers above on the small boards.

## Why no bounded turns per peg can work

The occurrence positions of distinct pegs are disjoint subsets of a line. Call three equally frequent pegs **homogeneous** when they have the same sequence of winding signs and every pair has the same unsigned interleaving, naming the earlier-starting peg first. Order them $x,y,z$ by first appearance.

**Cancellation lemma.** For homogeneous pegs, if a pair clears then the triple clears.

Here is a proof including the order structure. The relevant pattern decomposition is also studied for [ordered matchings by Dudek, Grytczuk and Ruciński](https://arxiv.org/pdf/2301.02936#page=5). Let each peg occur $r$ times. For each ordinal $i$ draw the interval spanning the three $i$th occurrences. Say two ordinals overlap if their intervals intersect.

For $i<j$ an overlap means some peg's $j$th turn precedes another's $i$th. By homogeneity this comparison holds for **every** ordered pair of pegs in one of the two name orders. In that order the whole range of turns $i$ through $j$ of each peg precedes the next peg's range. If $i,j$ and $j,k$ overlap for $i<j<k$, these orders agree by the order of the $j$th turns. Then the first peg's $k$th turn precedes the middle peg's $j$th, which precedes the last peg's $i$th. Thus $i,k$ overlap too.

Consequently the connected groups of overlapping intervals are consecutive ranges with every pair overlapping. For a single ordinal the three names are also in forward or reverse order by homogeneity. Each group therefore contributes three runs in forward or reverse name order. The common signs give a common signed sum $s$ on all three runs. Discard groups of sum zero.

On two names each group now reads $P_s=x^s y^s$ or $y^s x^s=P_{-s}^{-1}$. Regard the $P_s$ for **all signed nonzero** $s$ as separate letters. A reduced nonempty string in these letters cannot vanish after expansion. At a boundary of equal generator names the two powers can combine, but complete cancellation would require inverse letters. Each packet has different first and last names, so distinct seams combine disjoint pairs of powers. No other cancellation is possible.

It follows that a vanishing pair must already reduce away at the packet level. The corresponding triple is obtained by the substitution $P_s\mapsto x^s y^s z^s$, respecting inverses. It too vanishes. This proves the lemma. The same proof works with any homogeneous set of at least three names.

**Counting rare pegs.** Every peg participates since deleting it from a triple must change the result. Every one balances since a singleton clears. For a fixed multiplicity $r\ge2$ and fixed sign sequence, the position sets form an ordered $r$-uniform matching. No three sets have the same pair pattern throughout, by the lemma. Apply [Sauermann and Zakharov, Theorem 1.1](https://arxiv.org/pdf/2309.04813#page=3) with maximum homogeneous size two. After allowing all sign sequences the number of pegs of multiplicity $r$ is at most

$$
2^r \cdot 2^{r-1}(r-1)!\cdot 2^{\,2^r-1}.
$$

For $R=\lfloor\log\log n\rfloor-1$ the total number with at most $R$ turns is at most $n^{1/2+o(1)}$, by summing at most $R$ terms and using $2^R\le(\log n)/2$. The rest require at least $R+1$ turns each. This proves the stated lower bound, with no hypothesis about using permutations or complete passes.

The same lower bound holds if catching instead requires any **fixed** $k\ge3$ survivors. A homogeneous set of $k$ is impossible by the same lemma. Replace the last base 2 in the counting bound by $k-1$ and subtract a sufficiently large constant depending on $k$ in the choice of $R$. Our upper construction here is specific to three survivors.

## Exact small minima by extending gaps

The following finite argument keeps the letters that survive deletion in their **raw order**, even if the projection contains cancelling neighbors. This avoids enumerating arbitrary words up to the target length.

Call a peg thin if it occurs twice. At most one peg is thin. Otherwise in a triple with two thin pegs their two chords cannot cross, since the pair clears. One thin chord has a side free of the other thin peg. On this side the third peg has signed sum zero, by the two-peg test with the chosen thin peg. This permits that thin peg to cancel, leaving a vanishing pair. Circular cuts are legitimate because rotation conjugates every projected word. This already forces ten turns on three pegs.

### The finite prefix certificate

In a correct word retain any chosen labels, **without** reducing. All pair and triple tests on the retained labels still hold. Up to relabeling, independent sign changes, cyclic rotation and reversal, build these projections by adding one peg at a time. A new peg of multiplicity $s$ in a word of length $m$ has precisely the following cases to try before further symmetry and validity checks.

* Choose a nondecreasing list of $s$ gaps from $0,\ldots,m-1$, with repetition. Gap 0 is before the first letter. Choose the cut immediately after the final old letter.
* Normalize the first new turn positive. Choose $s/2$ negatives among the remaining $s-1$ turns.
* Test all new pairs and triples. Reduce **only the test copies**. Keep one representative of each passing raw word under the symmetries.

Each symmetry of the old projection extends to the whole word. Conversely deleting the new peg from any passing word leaves a valid prefix of this enumeration. Here are the class counts from the [executable certificate](../../lab/test_hand_gap.py). A profile lists multiplicities, not peg names.

| Profile | Classes | Profile | Classes |
|---|---:|---|---:|
| 4 | 2 | 2 | 1 |
| 4,4 | 18 | 2,4 | 5 |
| 4,4,4 | 7 | 2,4,4 | 1 |
| 4,4,4,4 | 2 | 2,4,4,4 | 0 |
| 4,4,4,4,4 | 0 | 2,4,4,6 | 0 |

The two representatives of profile 4,4,4,4 agree with [Verhoeff, Section 6](https://arxiv.org/pdf/2605.27617#page=16).

~~~text
I    abABcdbaDCdcBACD
II   abAcBdbaDCdBcACD
~~~

**First bound.** Without a thin peg at most four pegs can have multiplicity four, so the total is at least $6n-8$. With a thin peg at most two others have multiplicity four. If exactly two do, every remaining peg needs at least eight turns by the last table entry, giving at least $8n-14$. With at most one four the total is at least $6n-6$. For $n\ge4$ equality at $6n-8$ thus requires four fours and all other pegs sixes. The given windings attain this for $n=4,5,6$.

### Why seven pegs cost two more

Fix the four fours. Inserting a six into I gives no passing word. Inserting it into II gives just two raw options after fixing its first sign. Both have signs $+,-,+,-,+,-$.

| Option | Six gaps of II |
|---|---|
| Left | 1, 6, 7, 9, 14, 15 |
| Right | 2, 3, 5, 10, 11, 13 |

Two additional sixes cannot use different options. With the same option they have six shared gaps, and only these orders pass, writing 0 when the first peg comes first and 1 when the second does.

| Options | Passing order strings |
|---|---|
| Left and left | 011100, 100011 |
| Right and right | 000111, 111000 |
| Left and right | none |

This last test needs just $64+64+1$ merges. In particular the optimal five- and six-peg examples each have one class under the stated symmetries.

If three new pegs fit, they all use the same option. Let $G$ be their positive order in the first shared gap and $H$ its reversal with signs still positive. The pair table forces **every** later gap to repeat this order or reverse it. Keeping only those three pegs yields one of

$$
G G^{-1} H G^{-1} G H^{-1},
\qquad
G H^{-1} G G^{-1} H G^{-1}.
$$

Both vanish. Hence $6n-8$ is impossible for $n\ge7$. Even length raises the bound to $6n-6$, and the 36-turn example attains it at seven.

## Reproduce and limits

~~~text
python -B lab/test_hand_gap.py --show 5
python -B lab/test_hand_gap.py --show 16
python -B lab/test_hand_gap.py --audit
python -B -m unittest lab.test_hand_gap
~~~

The constructor prints signed one-based peg numbers, one pass per line. The tests check all subsets of the five small examples using a second cancellation implementation. They recompute the projection classes and templates, compare selected four-turn extensions to direct position enumeration, verify the six triple orders and test generated sizes through 33 pegs. A further check constructs homogeneous triples directly from all possible common pair orders at multiplicities 2, 4 and 6.

The optional audit independently inserts the fifth peg at all $2\binom{21}{6}\binom53=1{,}085{,}280$ signed placements in the two four-peg representatives. It chooses absolute positions in the output, fixing the last old turn at the end. The run recovered the same zero and two passing words without the gap search's cached pair tests.

The finite certificates are ordinary code. The asymptotic argument is mathematical and uses the cited matching theorem. No proof assistant or external review has verified the results. The comparison is with the cited preprints and papers. Historical priority is unconfirmed.
