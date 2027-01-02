# Two Clips

**Trade the first two jewels. Trade the last two. Close every box and get your own stone back.**

You can keep two box lids open. The fastest solution takes **ten visits**. Find a third clip and the job takes **eight**. The extra clip also cuts the number of shortest programs in half.

## Try four boxes

Use four small clear boxes with hinged lids, two clips and five distinct stones or beads. Give the boxes permanent numbers. A clip holds an open lid. Put the numbered stones in their matching boxes, close the lids and hold the plain stone in your palm.

~~~text
             Palm     Box 1   Box 2   Box 3   Box 4
Start          ·        1       2       3       4
Finish         ·        2       1       4       3
~~~

1. Pick **any** box. If closed, open it using a free clip, exchange its stone with the one in your palm and leave it open.
2. If already open, exchange stones, close it and take the clip back. A visit always involves one exchange and one lid change.
3. Finish with the pictured stones, all boxes closed and both clips free. Count visits. To reset, visit the same boxes in reverse order.

No clip may be moved from one open box to another. The two clips are interchangeable. With full clips you may still close either open lid. Nothing limits how often you may visit a box.

**Hint.** Open one box. Then repeatedly open a new box before closing the old one. Watch what happens when the first box comes around again.

### Solutions

~~~text
Two clips       1 3 1 4 3 1 4 2 1 2
Three clips     1 3 2 1 4 3 2 4
~~~

The two-clip solution reaches the following checkpoints. The plain stone is 0.

| After visit | Palm | Box contents in order | Open boxes |
|---:|---:|---|---|
| 0 | 0 | 1 2 3 4 | none |
| 3 | 0 | 3 2 1 4 | 3 |
| 6 | 3 | 1 2 4 0 | 1, 4 |
| 7 | 0 | 1 2 4 3 | 1 |
| 9 | 1 | 2 0 4 3 | 2 |
| 10 | 0 | 2 1 4 3 | none |

There are 16 ten-visit solutions with two clips and 8 eight-visit solutions with three. Trying the second solution on the original kit fails on the third visit. Trying to swap only 1 and 2 while restoring everything else is impossible even with unlimited clips.

### A fifth box that should stay put

Keep two clips. Add a fifth box containing a fifth jewel. Leave that jewel in its own box at the finish. Charge four points for each visit to boxes 1 through 4 and one point for a visit to box 5. Can you beat 40 points?

~~~text
5 1 5 2 1 5 2 3 5 4 3 5 4 5
~~~

This costs **38**, the minimum. It takes 14 visits. The cheapest solution has to borrow the already correct jewel and restore it. Changing the board's prices can make an extra box valuable even when it is forbidden to change the final picture.

## Exact cost of restoring the lids

Name the palm 0. A visit to $i$ swaps the contents of positions $0,i$ and independently exchanges the two states of lid $i$. Equivalently it is a fixed permutation with one transposition on the jewel slots and a second on two private auxiliary slots. The latter represent the two faces of a lid. Closing every lid restores both slots of every auxiliary pair. A clip limit $B$ bounds how many pairs can be reversed at any intermediate step.

Describe a goal by the permutation **box to desired initial stone**. Thus the cycle $(a,b,c)$ puts stone $b$ into $a$, stone $c$ into $b$ and stone $a$ into $c$. The plain stone must finish in the palm. Let $m$ be the number of moved boxes and $e$ the number of cycles of even length.

Each box is visited an even number of times. The jewel permutation must be even, equivalently $e$ must be even. With zero or one clip only the identity works. With two or more clips every even goal is attainable. The minimum number of visits is

$$
\boxed{
\begin{cases}
2m+e & B=2,\\
2m & B\ge3 .
\end{cases}}
$$

The two-clip penalty measures the number of even cycles, independently of their lengths. For instance, rotating seven jewels costs 14 visits. A swap and a five-cycle together would be odd and impossible. A swap and a four-cycle together also cost 14 although they move only six jewels.

### Follow the openings

Remove consecutive visits to the same box. They undo one another without affecting subsequent legality. Cut the program whenever every lid is closed. Call each nonempty piece an excursion. With two clips a reduced excursion is completely determined by the list of boxes it **opens**, in order, say $x_1,\ldots,x_L$.

Open the first. For every next label open it and close the preceding box. Close the last. Indeed when both clips are busy, closing the newest box would immediately undo the last visit. At one open box you can either continue or finish.

On the jewels alone this excursion has the same effect as walking along the list, **swapping consecutive positions** in traversal order. If $L$ is even append position 0 to the walk. For example the opening list **1 3 4 1 2** gives the ten-visit answer. Its effective swaps are

$$
(1,3),\ (3,4),\ (4,1),\ (1,2).
$$

To prove the walk rule write $s_i=(0,i)$. For a list of length one the two visits cancel. Appending $y$ after $x$ replaces the final closing $s_x$ by $s_y s_x s_y$. Equivalently append $s_x s_y s_x s_y$ to the old product. If the old list was odd, the first three new factors give $(x,y)$, leaving $s_y$ for the final step to 0. If the old list was even, its final $s_x$ cancels the first new factor and the remaining three give $(x,y)$. Adjacent labels differ throughout.

An odd cycle is now easy. Open its labels in cycle order, following the rule. To serve two even cycles write one as $(a,A)$, where $A$ lists its other members, and call the other list $D$. Use the opening list

$$
a,\ D,\ a,\ A.
$$

Walking around $a,D,a$ puts the stone at $a$ back and performs exactly cycle $D$. The rest performs $(a,A)$. The list length is odd and costs just one extra opening and closing of $a$. Pair all even cycles arbitrarily. This attains $2m+e$.

### A lower bound that allows all detours

Draw an edge for every effective swap in the walks, including edges to the palm when called for. In one connected component let

* $t$ count touched boxes and $\delta$ indicate whether the palm is present,
* $L$ total the openings and $o$ count excursions with an odd number of openings,
* $c$ count final box cycles in the component, including touched boxes that finish fixed.

Each excursion belongs to one component and contributes an even number of effective swaps. Thus the number $f$ of even cycles in this component is even. There are $L-o$ effective swaps on $t+\delta$ positions with $c+\delta$ final cycles, since the palm finishes fixed.

Use the classical transitive transposition bound. On $N$ positions the first edges connecting previously separate components account for at least $N-1$ cycle merges. Those positions belong to different permutation cycles just before each connecting edge. Every other swap joins two cycles or splits one. Thus finishing with $C$ cycles costs at least $N+C-2$ swaps. Here

$$
L-t\ \ge\ c+2\delta+o-2\ \ge\ c-1 .
$$

If the palm is absent then every excursion here is odd in openings and $o\ge1$. If present, the second inequality is strict.

For $f>0$, at least $f-1\ge f/2$ extra openings are required beyond touching every box once. Summing over components proves the lower bound. Equality forbids touching any fixed box or using any effective palm edge. Each component must then be **one** odd-length opening list serving either one odd cycle or exactly two even cycles. In the latter case just one label occurs twice and the rest once.

### Three clips always suffice for the absolute minimum

Each moved box requires at least two visits. Keep the odd-cycle construction. For each pair of even cycles begin with

~~~text
a   b c a d b c   d
~~~

This closes all boxes and performs $(a,c)$ and $(b,d)$. At the gap after the first visit the palm carries $a$. At the gap before the last it carries $b$. Only one clip is busy at either gap.

At such a gap insert **u v u v** on fresh boxes. If the palm carried $x$, it now carries $u$, box $u$ contains $v$ and box $v$ contains $x$. Wherever $x$ would have finished now gets $u$. Thus the cycle of the goal acquires $u,v$ immediately before $x$. The two new clips come back. Repeating at the same gap with successive fresh pairs in reverse pair order grows either cycle to any desired even length. The two original carrier stones are distinct, so the insertions do not interfere. This attains $2m$ and also minimizes cost for arbitrary positive prices per box.

## Counting every shortest two-clip program

For an even goal let $2r=e$, let $A$ be the number of nontrivial odd cycles plus $r$, and let $\ell_i$ range over all nontrivial cycle lengths. The exact number of shortest two-clip programs at unit prices is

$$
\boxed{A!\left(\prod_i\ell_i\right)r!\,[z^r]
\prod_{i:\,\ell_i\ {\rm even}}(1+\ell_i z).}
$$

This counts ordered box choices. The clips have no identities. The empty goal has one shortest program.

The equality description above leaves $A$ excursions, orderable arbitrarily. A single odd cycle gives $\ell_i$ choices of starting point. For a pair of even cycles of lengths $p,q$, consider the repeated label $a$. The part between its two occurrences forms one full cycle. Deleting this interior and the second $a$ leaves the other cycle. This follows even if the opening list starts before the first $a$, since the closed portion acts only on its interior labels.

With the $p$-cycle inside there are $p$ choices of its starting point, $q$ choices of starting point of the outside list and $q$ choices of $a$ within that list. Interchanging roles gives $pq(p+q)$ programs altogether. The interior length is at least two, so every counted list produces a reduced excursion. Recovery from the opening list makes the count exact.

After factoring out the cycle lengths, sum the products of $p+q$ over pairings. Expanding a product selects one member of each pair. Choose the $r$ selected cycles by the coefficient in the formula, then match them bijectively with the others in $r!$ ways. For four disjoint swaps the count is **1,536**.

## When borrowing a correct jewel pays

Let $w_i>0$ be the price per visit. With two clips begin with twice the sum of prices on moved boxes. Compute the **extra openings** below and double their cost to include closures. If there are no even cycles the extra cost is zero.

Let $E$ be the set of even cycles. A group of $k$ even cycles, with $k$ positive and even, can use one box $a$ as its repeated label. There are three cases.

| Source of $a$ | Extra opening cost |
|---|---:|
| In one of those even cycles | $(k-1)w_a$ |
| In a nontrivial odd cycle | $kw_a$ |
| A fixed box | $(k+1)w_a$ |

Start with $a$. For every even cycle besides the cycle containing $a$, append its list then $a$. Finish with the rest of $a$'s own cycle, possibly empty. This odd-length list realizes the table. A fixed box costs one extra opening just to touch it.

Conversely, in a connected component with $k$ even cycles, take a cheapest touched box as $a$. The lower bound $L-t\ge c-1$ gives at least $k-1$ repeat openings, or at least $k$ if $a$ belongs to an odd cycle including a singleton. A fixed $a$ also costs its first opening. Thus the table bounds the price of every such component from below. Other odd cycles can be served separately at baseline.

**Optimization after sorting.** Keep a group whose repeated label is cheapest among the chosen groups. Move all even cycles from any other group using an odd or fixed helper into this cheapest group. Each transferred cycle costs at most its old helper price. From each other group using an even-cycle label, keep just that cycle and one partner there and transfer the rest. These changes preserve parity and cannot increase cost.

Consequently it suffices to try a single main group plus $j$ separate pairs, for $0\le j<|E|/2$. For the main group try the cheapest label among the even cycles, the cheapest among the nontrivial odd cycles and the cheapest fixed box, omitting absent types. In the even case one can use the cheapest even-cycle label since each cycle belongs to a group and could itself furnish the repeated label there. For the other two cases unused helpers of the same type can replace more expensive ones.

For each choice the main group has $k=|E|-2j$ even cycles and pays the indicated table entry. Sort the even cycles by their cheapest label price, excluding the main label's own cycle if applicable. The $j$ separate pairs cost exactly the sum of the first $j$ prices on this list. They need $j$ distinct repeated labels, and matching the first $j$ cycles to the last $j$ attains that bound. Put the remainder into the main group. Prefix sums give all prices in linear time after sorting.

For the fifth-box challenge the comparison is $32+2\min(4,3)$ points. More generally, if visiting any of the four moved boxes costs $w$ and visiting the spare costs $u$, borrowing wins exactly when $3u<w$.

## A table whose controls stay fixed

For a table row $p$ on $d$ jewels, play a program with action $p$ on two copies as in the [two-move tape](../words/power_tape.md). The doubled permutation is even. If $p$ moves $s$ jewels and has $f$ even cycles, the minimum visit counts on these boxes are

$$
4s+2f\quad\text{with two clips},\qquad 4s\quad\text{with three}.
$$

The controls here are visits to individual boxes, fixed for every table of that size. Players are free to discover different programs. The table specifies the desired actions. There is no prescribed arithmetic address, power expression or fixed number of scans. The [single three-scan classification](../words/power_single.md) concerns fixed expressions at all consecutive addresses. The [drum construction](mask_bank.md) mechanically enforces two prescribed permutations through complete sweeps.

If one designated copy suffices, there is a smaller faithful action. When every row is even use only that copy. Otherwise add two **visible output** boxes. Swap their jewels exactly on odd rows. The sign rule respects all products and the designated copy reflects every equality. The palm and all lid positions are still restored. Let $\epsilon=1$ for an odd row and 0 otherwise. The respective minima become

$$
2s+f+5\epsilon,\qquad 2s+4\epsilon .
$$

This simultaneously minimizes the number of output boxes and each row length among actions preserving the designated copy and acting on it as requested. An odd row requires odd action on the other output boxes, moving at least two and contributing at least one even cycle. If every other box must be restored instead, an odd row on a single copy remains impossible.

The [compiler](../../lab/hand_echo.py) takes box-to-content goals in **solve**. For **table** give each initial jewel's destination instead. It reverses the visit list to implement that action. For example **table([(2,1,3), (2,3,1)], compact=True)** uses five output boxes. Programs compose freely at their closed boundaries. Different rows can be combined and the resulting target solved afresh for a shorter route.

## Evidence and scope

[Irving and Rattan](https://arxiv.org/abs/math/0610640) enumerate minimal star transposition factorizations. [Goulden and Jackson](https://uwaterloo.ca/math/sites/default/files/uploads/documents/gjjalg2009.pdf#page=3) study transitive star factorizations of general length and recall the transitive lower bound used here. Those results are important precedents for the palm exchanges. The restrictions here track the parity of visits to **each** box, cap the number of odd parities at **every prefix**, and require complete restoration. Compare the different restoration mechanism in [periodic lookup](../words/power_period.md) and the borrowing problem in [One Necklace](weave_puzzle.md). Historical priority has not been established.

~~~text
python -B lab/hand_echo.py --trace
python -B lab/hand_echo.py --clips 3
python -B lab/hand_echo.py 2 1 4 3 5 --prices 4 4 4 4 1
python -B -m unittest lab.test_hand_echo
~~~

The [tests](../../lab/test_hand_echo.py) independently search jewel placements and open-lid masks for every goal through six boxes with two and three clips. They check the count formula with two clips, weighted instances, the eight-box count by enumeration up to renaming, long pairs of even cycles and table products on three letters. Prices in the implementation are positive integers.

The clips are a visible limit enforced by the player. The model assumes a fixed box order, room to exchange stones and no extra moves such as closing a lid without trading. Interchangeable jewels would change the goal. Physical handling, player difficulty, mechanical enforcement and Lean verification remain untested.
