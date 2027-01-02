# The price of keeping the cut fixed

*Draft mathematical result.* For every band braid $V_m$ with $m\ge2$, allowing cyclic shifts strictly lowers the minimum **peak** under elementary moves. One extra inverse pair at a time suffices if the cut can move. Keeping it fixed requires at least two pairs of surplus crossings at once.

| Elementary rule set | Minimum peak above $16m^2$ | Minimum number of inverse pairs inserted in total |
|---|---:|---:|
| Free cyclic shifts, any $m\ge1$ | $2$ | $m^2$ |
| Fixed cut, $m=1$ | $2$ | $1$ |
| Fixed cut, $m=2$ | $4$ | $4$ |
| Fixed cut, $m\ge3$ | [$2m$](band_locked.md) | $m^2$ |

The initial length is $16m^2$. Both upper bounds in each row are attained together. For example, with eight cords the cyclic solution never exceeds 66 crossings. With both ends fixed at the printed cut, even a budget of 67 fails and 68 works.

We use the diagrams of [Vernitski, Section 6](https://arxiv.org/pdf/2611.27472#page=16) and the notation of [One spare loop](band_loops.md). Use the three elementary moves of [Definition 1](https://arxiv.org/pdf/2611.27472#page=1), together with insertion inverse to deletion. These allow a triangle move precisely when the three overpasses are acyclic. Commutations of disjoint events are allowed. In the cyclic game, a prefix may be moved to the end. On a pure braid we can keep the same physical labels by reading the new cut in the order reached after the prefix. The reversed inverse of the whole word may be allowed in either game, since this operation is a symmetry of the rules and can be pushed to the end.

[Question 3](https://arxiv.org/pdf/2611.27472#page=29) asks about the bands with moves on at most $2m$ strands. The [width result](band_loops.md) allows arbitrary equal, non-lengthening replacements in such windows. Here only the elementary moves above and inverse insertions are used. A change of cut is a real extra permission, for instance when clips on the ends of cords cannot be moved during play. These are prices for changing diagrams. No hardware enforcement or hands-on validation is claimed.

## One trip around the circle

Start in order $A,P,Q,B$, with $m$ strands in each band. A clasp crosses two bands and then crosses them back, each time with the left band over the right. Let $K$ clasp $P,Q$ and let $T$ clasp $A,B$ when adjacent. In $E$ move $P$ left over $A$, and in $F$ move $Q$ right over $B$. Put

$$
H=E F T F^{-1} E^{-1},\qquad V_m=K H K^{-1}H^{-1}.
$$

An inverse reads the events in reverse while keeping the same physical strand on top at each event. Within a single pass between two groups of strands, the order of crossings along any individual strand is forced by the order of the opposite group. Thus we can use either group one strand at a time, changing schedule by commutations. This follows from [Vernitski's itinerary lemma 27](https://arxiv.org/pdf/2611.27472#page=20). In brief, the first event in the desired order can be commuted to the front because every preceding event avoids both its strands. Repeat on the suffix.

Cut just after the first pass of $K$. The order there is $A,Q,W$ with $W=P B$. Commute $F$ before $E$ and $E^{-1}$ before $F^{-1}$ in both occurrences of the lower clasp construction. We obtain eight passes across $W$. An inequality in the table names the overstrand, independent of direction.

| Pass | Traveler across $W$ | With $P$ | With $B$ |
|---:|---|---|---|
| 1 | $Q$ right | $Q>P$ | $Q>B$ |
| 2 | $A$ right | $P>A$ | $A>B$ |
| 3 | $A$ left | $P>A$ | $B>A$ |
| 4 | $Q$ left | $Q>P$ | $Q>B$ |
| 5 | $Q$ right | $P>Q$ | $Q>B$ |
| 6 | $A$ right | $P>A$ | $B>A$ |
| 7 | $A$ left | $P>A$ | $A>B$ |
| 8 | $Q$ left | $P>Q$ | $Q>B$ |

For example, pass 1 consists of the second half of $K$ and the first $F$. Pass 2 is $E$ followed by the first half of $T$. Pass 8 ends with the original first half of $K$.

**Exchange two neighboring members of $W$.** Suppose $p\in P$ is immediately followed by $b\in B$. At the cut, insert two crossings between them, both with $p$ above $b$. The first reverses their order and the second restores it. Advance the second crossing through all eight passes, leaving the first where it is.

Arrange each pass one traveling strand at a time. The advancing crossing commutes past all unrelated crossings of a traveler $x$. When $x$ meets $p,b$ they are consecutive, so the moving crossing and those two encounters form a triangle. The only possible cycle with $p>b$ would require $b>x>p$. This is excluded by $P>A$ if $x\in A$, and by $Q>B$ if $x\in Q$. Reverse the three events. The traveler now crosses the exchanged order, and the advancing crossing is ready for the next traveler. There are $8m$ triangles.

The advanced crossing ends last, next to the first one around the cut. **Recut immediately after the stationary crossing** by moving the first event to the end. Delete the adjacent inverse pair there. The new diagram is the very same table with $p,b$ exchanged in $W$. The order at the new cut records the exchange. No permanent crossing between these two strands remains.

Repeat $m^2$ times, always exchanging adjacent $p,b$, to get $W=B P$ with both internal orders unchanged. Now cancel whole groups of events.

* At the turns from passes 2 to 3 and 6 to 7 the passages of $A$ under $P$ cancel with their returns.
* From 4 to 5 and cyclically from 8 to 1 the passages of $Q$ over $B$ cancel with their returns.

For these cancellations schedule each pass by the two successive parts of $W$ and choose reverse schedules on the outgoing and returning portions. The remaining events use only the disjoint pairs of bands $A,B$ and $P,Q$. On $A,B$ the two clasps are inverse. On $P,Q$ the passes of $K$ and $K^{-1}$ cancel after cutting appropriately. Commute the disjoint parts apart and erase them.

This solution inserts $m^2$ pairs, deletes $9m^2$ pairs and uses $8m^3$ triangles. No two inserted pairs need coexist. All three total counts and the peak are minimum. Indeed each choice of one strand per band gives $V_1$. Elementary moves project to elementary moves or disappear, and moving the cut projects to a cyclic shift. By [One bight](../puzzles/hand_bight.md) each of the $m^4$ projections needs an insertion and at least eight triangles, even with cyclic shifts. One insertion is seen by at most $m^2$ choices, a triangle by at most $m$. The deletion count follows by length balance. Before the first increase no shortening is possible, again by projection onto any transversal containing the pair to be deleted. No assertion of optimal commutation count is needed.

## With the cut fixed each excursion of height two preserves all itineraries

Assume $m\ge2$ and forbid cyclic shifts. Call a word **baseline** if it differs from the printed $V_m$ only by commutations. We prove a stronger invariant for any play staying at length at most $16m^2+2$.

> Every visit to length $16m^2$ is a baseline word. No shorter length is reached.

Strand labels are fixed at the top of the diagram. Divide them into two lists in their initial orders,

$$U=A Q,\qquad V=P B.$$

Each strand meets each member of the opposite list four times and never meets a member of its own list. No triangle is possible at baseline, since a triangle requires all three pairs. No deletion is possible either, since a transversal containing its pair would then shorten $V_1$ after commutations alone.

Thus a first departure from baseline requires inserting two crossings between some $y,z$. Until the next deletion no further insertion fits. Without a next deletion the puzzle cannot be solved.

**The next deletion uses the very same pair of labels.** Otherwise it must use an original interacting pair. Choose a transversal containing that pair but omitting at least one inserted endpoint. This works even if $y,z$ belong to the same band. Some inserted endpoint differs from both deleted endpoints, and its band either already has a different representative or offers a choice because $m\ge2$. Projection would give a deletion from $V_1$ after non-increasing elementary moves, contradicting [Vernitski's Theorem 6](https://arxiv.org/pdf/2611.27472#page=5).

### Insertion on an interacting pair

If $y,z$ belong to different lists, triangles are still impossible. The new events are consecutive in the itineraries of $y,z$. Deleting two old events would already have been possible before insertion, since these events must be consecutive along both strands and intervening unrelated crossings can be commuted away. Deleting both new ones restores all itineraries. If one old and one new event cancel, the surviving new event takes the place and sign of the old one along both strands. Again the signed itineraries are restored.

### Insertion within one list, including within a single band

Take $y,z$ in $V$ for definiteness. They had no mutual crossings. Every triangle until the next deletion must involve $y,z$ and a strand $x\in U$. After the deletion both inserted crossings are gone. The itinerary along $y$ is restored, since any triangle there merely exchanged one meeting with $z$ and another meeting. Likewise for $z$. All other strands in $V$ have unchanged itineraries.

Along any $x\in U$ the only possible edits were swaps of neighboring occurrences of $y,z$. Thus the positions occupied by those two labels are fixed, and within each maximal consecutive block on them the multiplicities of both are fixed. We show there is only one possible order in each such block when the length returns to $16m^2$.

**The walk test.** Project onto $x$ and all $2m$ strands of $V$. Both before the insertion and after the deletion, these latter strands never cross each other and have the same fixed order. Count how many of them lie to the left of $x$. This is a walk on the path of vertices $0,1,\ldots,2m$. A meeting with the $i$th strand traverses the edge between $i-1$ and $i$ in one direction or the other. Once the earlier letters are fixed we know the vertex at which each block starts.

The old walk runs monotonically from end to end, turning only at an end. Write $h=2m$. The table gives endpoints and turns through the first half of $V_m$. The second half repeats the same walk, and commutations do not change it.

| Strand | Opposite list | Walk through $KH$ |
|---|---|---|
| $A$ | $P B$ | $0,h,0$ |
| $P$ | $A Q$ | $m,h,0,m$ |
| $Q$ | $P B$ | $m,0,h,m$ |
| $B$ | $A Q$ | $h,0,h$ |

For instance $P$ crosses $Q$ and returns, then continues across $A$ and returns. Its return through the midpoint involves no turn. There is also no turn at the join between the two halves for $P,Q$.

* Nonadjacent edges cannot occur together in a block using only those two edges.
* For adjacent edges away from the ends, a mixed block contains just one of each. Its starting vertex forces the order, since crossing both once must go from one outside vertex to the other.
* For adjacent edges at an end, call the terminal edge $b$ and its neighbor $a$. Because $h\ge4$, the two edges cannot reach both ends. A mixed block in the original walk is a factor of $abba$. Two letters are handled as before. With three letters the old possibilities are $abb$ and $bba$. The permutation $bab$ is not a walk, and the other two start at different vertices. With four letters the walk starts outside the two edges on the $a$ side. It must take $a$ and then $b$, since turning back immediately would exhaust both copies of $a$ before reaching $b$. The last two letters are forced.

These checks use the **old** walk to bound the multiplicities and starting position. They allow arbitrary turns in the new walk. Reading from the fixed start restores every letter along $x$. The same proof works with the two lists interchanged. In particular, two neighboring members of a single band at the very end of a list are covered by the four-letter check.

The signs and order of repeated events of each original pair survive, since a triangle never swaps two events of the same pair. Thus all the signed itineraries agree. The itinerary lemma puts the word back at baseline, up to commutations. Induction over visits proves the invariant. The cyclic procedure escapes precisely because the order of $y,z$ at the cut can change.

Lengths have fixed parity, so at least four extra crossings are necessary. The [fixed-cut construction](band_loops.md#intermediate-widths-and-elementary-moves) uses at most $2m$ extra crossings and exactly $m^2$ insertions. At $m=2$ the peak bounds coincide. At $m=1$ two edges cover the whole path and the walk argument fails. [One bight](../puzzles/hand_bight.md) gives the exact peak there.

## Verification and remaining questions

These are mathematical arguments in the specified diagram model, pending independent review. There is no Lean verification. The [cyclic replay](../../lab/test_band_peak.py) checks the construction for $1\le m\le6$, including every triangle, shift and cancellation, and rejects a cyclic overpass order. Run `python -B lab/test_band_peak.py` and `python -B lab/test_band_loops.py` for the two constructions. The [first-deficit argument](band_locked.md) gives the exact fixed-cut peak for every band size. The least number of commutations at the stated resources remains open here.
