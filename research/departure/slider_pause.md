# What a hidden pause must accomplish

Can extra motion behind the panel let a fixed collection of line sliders trace every diagonal segment of a square? With a continuous choice of the hidden positions the [countability obstruction](slider_menu.md#freezing-coordinates) applies. Here even the hidden positions at repeated visits to one point may be different. A play may stop, reverse and make infinitely many hidden moves.

## Six hidden sliders are necessary

Use finitely many scalar interval coordinates with fixed unary and binary legality tests, for example closed collision constraints. Pin one coordinate $t$ for the play. Observe two others $x,y$. A hidden slider is any remaining unpinned coordinate. For an offset $c$, suppose **all** legal readings at the chosen setting satisfy $y=x+c$. The goal is a continuous play at that setting with nonconstant $x$. There is no charge for time or motion. Merely choosing a trajectory on that line in a larger legal square would not meet the hypothesis.

For a fixed device, outside a countable set of offsets, **every** such play has the following property in every time interval with visible progress. There is a smaller closed interval $H$ of visible progress with at least six distinct hidden sliders playing two roles. Write $S$ for the times at which $x$ is not locally constant.

* At least four hidden sliders each have a fixed baseline on $S\cap H$. Each stays on one side of its baseline on $H$ and makes excursions away from it and back during visible pauses in every open subinterval of $H$ with visible progress. Among them are two disjoint groups of at least two sliders each. At every instant at least one slider in **each** group remains at its baseline.
* At least two other hidden sliders vary on every relatively open patch of $S$ inside $H$, yet their sets of values there are nowhere dense in the line. These sliders must also move during pauses to bridge the missing values.

In particular at most five hidden sliders cannot suffice, even for a menu consisting only of all the segments $y=x+c$, $0\le x\le1/2$, $0\le c\le1/2$. The result does not prove that six suffice.

## Choosing a moving interval

Start in any interval of progress. Among its closed subintervals with nonconstant $x$, choose one minimizing the number of coordinates that vary. Call those indices $V$. On every further subinterval of progress exactly $V$ vary. Coordinates outside $V$, including the setting, will stay frozen.

Every open interval $U$ meeting $S$ has nonconstant $x$, and $x(S\cap U)$ contains a nontrivial interval. Indeed, choose two times in $U$ with different readings. The first crossing between them of each strictly intermediate level is in $S$. The same holds for $y$. In particular $S$ has no isolated interior points. Use only open intervals inside the chosen time interval.

Shrink $U$ while keeping $S\cap U$ nonempty. For each of the finitely many coordinates in $V$, if its restriction to $S\cap U$ is constant on a nonempty relatively open piece, shrink to such a piece. At the end split $V$ into $E$, constant on the remaining support, and $J$, nowhere locally constant there. Both visible indices lie in $J$. Choose a closed interval $H_0$ inside this patch whose interior meets $S$, and for $j\in J$ write $R_j$ for the compact set of its values on $S\cap H_0$.

Shrink once more inside $\operatorname{int} H_0$. For each $j\in J$ choose a patch where its support values lie in $\operatorname{int}R_j$ if possible. Otherwise they lie in $\partial R_j$, which is nowhere dense. Call the latter indices $D$. The visible indices are never in $D$ by the crossing argument. Take a closed interval $H$ within the final patch whose interior meets $S$.

We show that only countably many offsets can admit **any** choices as above with either too few extreme coordinates or $|D|<2$. In each countability argument, suppose there are uncountably many exceptions and take one witness per offset. We may fix any finite or countable list of possible records by passing to an uncountable subfamily with the same record. All groupings below use only finitely many entries, each from a countable set.

## Four one-sided excursions

For $i\in V$ write $[a_i,b_i]$ for the full range on $H$, a nondegenerate interval. Let $F\subseteq E$ consist of the indices whose baseline is an endpoint of that range. We show that on a smaller moving interval there must be two disjoint groups in $F$ as asserted. Suppose uncountably many offsets admit witnesses failing this. Fix $V,E,F$ and the low or high choice for every index in $F$ across the subfamily.

Choose $p\in S\cap\operatorname{int}H$ where each coordinate outside $F$ in $V$ is strictly inside its range. This is automatic for $E\setminus F$. For $J$, each endpoint level set is relatively closed with empty relative interior on the support, and there are finitely many to avoid. On a small closed time interval $H'$ about $p$ inside $H$, keep every such coordinate a positive distance from both endpoints and keep the $F$ coordinates a positive distance from their opposite endpoints.

Record the family $\mathcal M$ of subsets of $F$ whose members are all off their baselines at some common time in $H'$. It contains the empty set and every singleton by minimality of $V$. For each nonempty member choose a witnessing time. Choose a rational $\epsilon>0$ smaller than all the previous margins and all inward displacements of members at their witnessing times. There are finitely many recorded displacements. Fix $\mathcal M$ and $\epsilon$ across an uncountable subfamily.

Take two witnesses $A,B$ with all corresponding range endpoints differing by less than $\epsilon/2$, by partitioning endpoint space into small boxes. Compare the pose at $p_A$ to the ranges of $B$, and conversely. Each index in $F$ can fail in at most one direction, since the same endpoint side was chosen for both. No other index in $V$ fails. Thus the two sets of failing indices are disjoint. If both lie outside $\mathcal M$, they supply the required groups on $H'$ for both witnesses, a contradiction. Each has at least two indices because all singletons belong to $\mathcal M$.

So in one direction, say $A$ to $B$, the failing set belongs to $\mathcal M$. If it is nonempty, move to its witnessing time in $H'_A$, when every failing slider has moved inward by more than $\epsilon$. Every other index remains admitted. Indeed a low-end coordinate that passed already can only increase from its baseline and stays away from the opposite end. The high-end argument is symmetric. Thus some pose of $A$ has all its $V$ coordinates individually in the ranges of $B$.

Apply [freezing](slider_menu.md#freezing-coordinates) on $H$ of $B$. Use that tuple from $A$ on $V$ and take everything else from $B$. Every test internal to $V$ passes because it passed in $A$. Each mixed test passes because the varying coordinate's value occurred somewhere in $B$ with the other coordinate fixed. We have put a reading of $A$ at the setting of $B$, impossible for distinct offsets.

## Two more sliders must vary on the support

Suppose instead that $|D|\le1$. Fix $V,E,J,D$. Pick an interior support time of $H$. For every $j\in J\setminus D$ choose an open interval with rational endpoints containing its value and contained in $R_j$. On some smaller open time neighborhood $W$ all these coordinates stay in their chosen intervals, including during pauses.

If $D=\{d\}$, the $d$ coordinate takes at least three distinct values on $S\cap W$, since it is continuous and nowhere locally constant there. Choose a further rational open interval containing the middle value and lying strictly between the two outer values. Its entirety is attained on $W$ by continuity. Fix all the rational intervals across the subfamily.

Choose witnesses $A,B$ for distinct offsets. When $d$ exists, take its middle value from $A$ and choose a time in $W_B$ realizing that value in $B$. Otherwise take any time in $W_B$. Copy the entire $J$ tuple at this time from $B$. Each copied value occurs individually on $S\cap H_0$ of $A$, by the rational intervals and the choice of middle value. Freeze everything outside $J$ to its constant value on that support of $A$. The same pairwise argument gives a legal pose at the setting of $A$ with both readings of $B$, again impossible.

## What counts as a pause

Outside the two countable exceptional sets, $|F|\ge4$ and $|D|\ge2$. Use the smaller moving interval with both groups as the interval promised in the theorem. In any open subinterval of progress there, take two distinct interior support times with different readings. Each $F$ coordinate must vary between them by minimality of $V$ and return to its baseline on the support. Every departure therefore occurs in an open interval with constant visible reading. Each $D$ coordinate takes distinct support values in the patch and must pass between them through values outside its nowhere dense support image, also during a pause.

Thus the pause **readings** with nontrivial hidden motion are dense in the visible range, by applying the theorem to a progressing portion within any open band of readings. The four returning sliders cannot each be piecewise monotone with finitely many pieces. A nonconstant continuously differentiable visible motion is impossible since it would have an interval with nonzero derivative. Arbitrary continuous paths with dense pauses remain open at larger slider counts.

The distinction between support and interval ranges matters. For the Cantor staircase $x(s)$ a hidden coordinate equal to $s$ has the whole interval as its range but only Cantor values on the moving support. A second coordinate equal to the distance to the Cantor set is constant on that support and makes excursions in the gaps. This example illustrates the issue with freezing during pauses. It supplies no mechanism for selecting the lines.

[Ghrist and LaValle](https://lavalle.pl/papers/GhrLav06.pdf#page=4) study pairwise coordination constraints on prescribed tracks. The [guide obstruction](../universal/guide_limit.md) concerns the topology of configuration spaces. Here each requested reading set is just an interval, and the obstruction uses disjoint readings across settings. The argument is mathematical. It uses no metric regularity, Lean proof or fabrication test.
