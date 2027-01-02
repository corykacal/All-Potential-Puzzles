# Exact crossing peak for bands with fixed ends

**For four equal bands of width $m$, an elementary untangling needs exactly $2m$ extra crossings when the cut is fixed.** With free cyclic shifts it needs only two. The difference grows without bound. In both games $m^2$ inverse pairs must be inserted over the whole solution, and that minimum can be attained together with the minimum peak.

For instance, for twelve cords in four bands of three, the printed diagram has 144 crossings. To untangle it between fixed clips, allow 150. With a movable cut, 146 suffices. In either game the number of new crossings counted cumulatively is 18.

This extends [the one-pair obstruction](band_peak.md) and closes its fixed-cut gap. The key is to choose four physical strands far enough apart that no triangle can survive on them anywhere in a low-peak history. Their reduced crossing record forces a length bound on the entire diagram.

## Moves and the general result

Use [Vernitski's band diagram](https://arxiv.org/pdf/2611.27472#page=16), allowing unequal sizes. Start with four ordered groups $A,P,Q,B$ of positive sizes $a,p,q,b$ in this order. A clasp exchanges neighboring groups, left over right, then exchanges them back, again left over right. There are no crossings within a group. Let $K$ clasp $P,Q$ and let $T$ clasp $A,B$ when placed together. Let $E$ move $P$ left over $A$ and $F$ move $Q$ right over $B$. Apply operations in reading order and write

$$
G=E F,\qquad H=G T G^{-1},\qquad V=K H K^{-1}H^{-1}.
$$

Work on exactly these strands. Use [elementary moves](https://arxiv.org/pdf/2611.27472#page=1) and inverse insertions. Commute independent crossings, reverse a legal three-crossing triangle, delete a consecutive inverse pair, or insert such a pair. A triangle involves three strands that cross each other pairwise with a consistent over-to-under ordering. The goal is the empty word. Keep the printed endpoints of the word fixed throughout, except when explicitly allowing cyclic shifts. Reversed inversion of the whole diagram can be allowed for free in both rules, since it can be pushed past every play to the end.

This is a sharper restriction on local moves than in the band part of [Question 3](https://arxiv.org/pdf/2611.27472#page=29). The [width theorem](band_loops.md) permits arbitrary non-lengthening replacements on a bounded number of adjacent strands. Here a long replacement has to be implemented by elementary moves, and every intermediate length counts. All claims concern diagram moves, with no claim about the force, slack or clearance of actual cords.

Write $d=\min(a,p,q,b)$. The length at the start is $N=4(a+q)(p+b)$. The peak price is the maximum length seen minus $N$. The insertion price is the number of inverse pairs added, even if later removed.

| Minimum price | Fixed cut | Cyclic shifts allowed |
|---|---:|---:|
| Peak in extra crossings | $2d$ | $2$ |
| Pairs inserted in total | $\min(pb,aq)$ | $\min(pb,aq)$ |

With a fixed cut, a single solution attains both minima if and only if some pair of sizes attaining the smaller product also contains a smallest size. With cyclic shifts the two minima can always be attained together.

## What a four-strand record remembers

Call $U=A Q$ and $W=P B$ the two lists, with orders inherited from the initial line of strands. Each pair with one label from each list meets four times in $V$. No pair from the same list meets at all. This gives $N$.

Keep one physical strand per band and erase the others throughout a solution. Call this choice a transversal. Every starting projection is the same four-strand diagram up to commutation. An insertion or deletion projects to one of the same kind or disappears. A triangle is unchanged if all three strands are retained. With fewer strands it has identical projections on its two sides. A commutation projects to a commutation or no change. These observations also apply under cyclic shifts because every complete diagram induces the identity permutation.

**If no triangle survives on a fixed transversal through some time, then at that time every one of its four original interacting pairs still has at least four meetings.** If they all have exactly four and there are no other events, its diagram still has the original signed itineraries when the cut is fixed. Here an itinerary lists, along a strand, its successive partners and which strand goes over.

To prove this, record each crossing by the ordered pair (overstrand, understrand). An inverse pair consists of two identical records. Work modulo exchanges of neighboring records on disjoint sets of labels. Cancel two identical records whenever every record between them is disjoint from their labels.

Reduction has a unique outcome up to those exchanges. Indeed deletability of two specified occurrences is unchanged by exchanges of independent records. Two available cancellations with no shared occurrence remain possible after either one. If they share an occurrence, the three occurrences are identical, and everything between them commutes past that record. Either cancellation therefore gives the same result up to exchanges. Induction on length proves uniqueness. An insertion leaves this reduced record unchanged because it can be canceled immediately.

On the transversal write a band letter for its single retained strand and $xy$ for $x$ over $y$. The initial list is

~~~text
PQ QP   PA QB AB BA QB PA   QP PQ   PA QB BA AB QB PA
~~~

It is already reduced. Between every consecutive pair of identical records there is another record sharing a strand. Thus even after arbitrarily many insertions and cancellations, a triangle-free projected history retains all sixteen original records in its reduced form. This proves the assertion for a fixed cut. For the count assertion with free cyclic shifts, use the same reduction on a circle. The very same test holds across the join. Disjoint cancellations still commute and three overlapping equal records still reduce to one, up to commuting unrelated events and rotating. If two identical events can cancel on either side of the circle, either deletion leaves exactly the same remaining events.

## The first pair to lose a meeting

Consider a fixed-cut solution and stop just before the first diagram where some pair $x\in U,y\in W$ meets fewer than four times. The step into that diagram must be a deletion on $x,y$. Every earlier diagram has at least the original four meetings on each interacting pair. All remaining crossings are surplus.

For any $x'$ from the other band of $U$ and any $y'$ from the other band of $W$, the transversal $x,x',y,y'$ must have seen a triangle by that step. Otherwise its reduced record would forbid the deficit. Every such triangle uses either a meeting of $x,x'$ or a meeting of $y,y'$. It follows that at least one of the following holds.

* By this time $x$ has met **every** member of the other band of $U$.
* By this time $y$ has met **every** member of the other band of $W$.

Indeed, missing one in each list would give a transversal with no possible triangle. This reasoning uses the entire history. We now turn it into a bound at a single instant.

**Distance in a list.** If two members at initial index distance $D$ in the same list meet in a diagram, that diagram contains at least $D$ distinct crossing pairs within the list. Project onto the list and read from its fixed start up to their first meeting. For each of the $D-1$ labels initially between them, at least one of them must have crossed that label to become adjacent. Include their own meeting as well. Since the whole diagram has identity permutation, every pair appearing in it crosses an even number of times. These $D$ pairs cost at least $2D$ crossings.

In the first alternative choose the farthest member of the other band from $x$. Its distance is at least that band's size. Use the same choice for $y$ in the second alternative. In either case one diagram before the deficit has at least $2d$ crossings within one list **in addition** to all $N$ crossings still required between the lists. This proves the lower bound. A changing cut invalidates the argument because index distances are then measured from changing initial orders.

**A forced intermediate configuration.** For equal widths, suppose both minima are attained. By the insertion argument below, the only meetings within lists are then between the two bands of just one list. The endpoint that has met its entire opposite band before the first deficit must be at their common boundary in the initial order. Otherwise its farthest meeting would cost more than $2m$. In a diagram containing that meeting, every intervening member of the far band has crossed this one endpoint, since members of the same band never cross. Precisely $m$ pairs within the list are present, all sharing this endpoint, each appearing twice. No other surplus is affordable. Thus an optimal solution has to exhibit such a configuration, even if it bears little resemblance to the constructions below.

### All returns below the threshold

In fact, during any fixed-cut play with peak below $2d$, every return to length $N$ gives exactly the printed word up to commutations. The first-deficit argument still applies to a partial play. Therefore each original pair has exactly its four meetings at the return and there are no others. Throughout such a play, no two members of a list at distance at least $d$ can have crossed, by the distance argument.

Each interacting pair belongs to a transversal made by choosing the farthest partners in the two other bands. Neither same-list pair of this transversal could cross. The projected record was therefore unchanged after reduction, and its length at the return is exactly sixteen. In particular, the order of overpasses for each repeated interacting pair is fixed.

Fix one strand $x$ and let $h$ be the size of the opposite list. Choose both extremes of that list together with $x$ and the farthest member of its other band in its own list. Again the projection has the original itineraries at the return. Now count the members of the opposite list to the left of $x$ while reading that returned diagram. They never cross each other, so we get a walk on $0,\ldots,h$. Contact with the first or last label traverses respectively the first or last edge. The projected itinerary gives the following forced visits, including the fixed start and end.

| Strand | $h$ | Required vertices in order |
|---|---:|---|
| $A$ | $p+b$ | $0,h,0,h,0$ |
| $P$ | $a+q$ | $a,h,0,h,0,a$ |
| $Q$ | $p+b$ | $p,0,h,0,h,p$ |
| $B$ | $a+q$ | $h,0,h,0,h$ |

For example a strand of $P$ first meets the last $Q$ twice, then the first $A$ twice, and repeats. It has to reach both ends in this order. In each row the required travel sums to $4h$, exactly the number of crossings on $x$. All runs between required vertices are monotone. This restores every partner in order and hence the signed itineraries. [Vernitski's Lemma 27](https://arxiv.org/pdf/2611.27472#page=20) now gives commutation equivalence. Equivalently, bring the desired first event forward by exchanges past events avoiding both its strands, then repeat.

## Which insertions are unavoidable?

For either cut rule every transversal must see a triangle before it clears, by the reduced record. Its first triangle requires a same-list meeting. On that transversal the only same-list pairs are its $P,B$ pair and its $A,Q$ pair. Those meetings were absent at the start and must first be created by insertion.

If one specific $P,B$ pair never receives an insertion and one specific $A,Q$ pair never receives an insertion, those four labels give an impossible transversal. Thus **all $pb$ pairs or all $aq$ pairs must receive insertions**. This proves the cumulative lower bound, including when some same-band pairs also get inserted.

## Four fixed-cut constructions

The only ingredients are the [single-traveler switch](band_loops.md#switch-one-detour), its recursion to an empty group, and passage through a whole group of strands. We give the details relevant to unequal sizes.

A traveler starts between a left and a right group. It goes over the left group to get out of the way of their clasp, then comes back. To replace this by a trip over the right group and back, let the left size be $l$ and the right size be $r$.

1. Separate the first right strand $z$. Up to disjoint commutations the clasp consists of $z$ passing left through the left group, a clasp with the remaining right strands, and $z$ passing back. Within each bundle exchange either group can be moved one strand at a time, since this preserves the itinerary on every strand.
2. After the first pass of $z$, insert an inverse pair between traveler and $z$ with the traveler over it. Commute the second event past the smaller clasp. At each end use a triangle per left strand and disjoint commutations to move the traveler across the pass of $z$. Concretely, the two passes across the left group can be interleaved, one pair of meetings per left strand. Slide the new traveler-$z$ crossing across those pairs in succession. Each triangle is legal because the traveler is highest.
3. The traveler now passes over $z$ first and returns over it last. Inside remains the left trip around the smaller clasp. Repeat until no right strand is left. Cancel the original left trip with its reverse. The new trips over the remaining right strands commute past the separate passes of $z$ on the way back out of the recursion.

This spends $r$ pairs and deletes $l$ pairs, with peak increase $2r$. The construction works with the traveler lowest by making every new crossing under. It works unchanged for an inverse clasp, since the triangle condition uses the traveler's extreme height. Reflecting the positions exchanges left and right.

Here are four choices. Use a row when its last column holds, so the length after each traveler never exceeds the length before it.

| Travelers | Leave this trip | Make this trip instead | Pairs inserted | Peak increase | Condition |
|---|---|---|---:|---:|---|
| $P$ | over $A$ | over $B$ | $pb$ | $2b$ | $b\le a$ |
| $Q$ | over $B$ | over $A$ | $aq$ | $2a$ | $a\le b$ |
| $A$ | under $P$ | under $Q$ | $aq$ | $2q$ | $q\le p$ |
| $B$ | under $Q$ | under $P$ | $pb$ | $2p$ | $p\le q$ |

**First row.** In the first $H$ switch $P$ strands starting at the right. At each step the unswitched prefix of $P$ uses $A$ and the remaining travelers use $B$, with disjoint supports for these two groups of trips. Commute them to put the next individual left trip immediately around the clasp. The resulting $H$ becomes $M T M^{-1}$, with $M$ passing $P Q$ right over $B$.

Move $K$ through $M$, past the disjoint $T$, and back through $M^{-1}$, then cancel it with $K^{-1}$. To pass a clasp through a sweep, take the sweeping strands one at a time. Each goes uniformly above or below both participants in every clasp crossing, so each encounter with a crossing uses a legal triangle and disjoint commutations. It remains to erase

$$M T M^{-1} G T^{-1} G^{-1}.$$

Schedule $M$ as $F$ then $P$ over $B$, and $G$ as $F E$. In $M^{-1}G$ cancel $F^{-1}F$. The result sweeps $P$ left over $B$ then $A$. Pass $T$ through this sweep, cancel $T T^{-1}$ and erase the remaining inverse passes. The second row reflects this construction.

**Third row.** Expose a different conjugate without changing the cut. The printed word is literally

$$
K G \big[T\, (G^{-1} K^{-1} G)\, T^{-1}\big] G^{-1}.
$$

Inside the brackets the starting order is $P,A,B,Q$. This time $A,B$ are the travelers and the inner clasp is on $P,Q$. Switch $A$ strands from their left trips under $P$ to right trips under $Q$, starting from the rightmost $A$. This changes the inner conjugate to $J K^{-1} J^{-1}$, with $J$ moving $A B$ right under $Q$. Move $T$ through $J$, past $K^{-1}$, then through $J^{-1}$ and cancel $T T^{-1}$. The result is

$$K (G J) K^{-1} (G J)^{-1}.$$

Schedule $G$ as $E F$ and $J$ as $F^{-1}$ then $A$ under $Q$. Thus $G J$ reduces to $A$ going right under $P$ and $Q$. Move $K$ through, cancel the inverse clasps, then the inverse sweeps. Reflection gives the fourth row.

## Choosing a resource

Choosing a smallest target band gives peak $2d$. If $pb\le aq$ then $b\le a$ or $p\le q$, so one of the two rows with insertion count $pb$ is available. The reflected statement holds if $aq\le pb$. Thus the two lower bounds are separately sharp.

If a minimum product contains a smallest size, aim the corresponding switch at that size to attain both minima at once. Conversely suppose, for instance, that $pb<aq$ but $d<\min(p,b)$. A solution with exactly $pb$ insertions must spend them all on the $P,B$ pairs, once each. No $A,Q$ meeting is possible. The first-deficit argument must therefore use the list $P B$ and forces a fixed-cut peak of at least $2\min(p,b)>2d$. The opposite case is symmetric. Equal products always allow joint attainment.

**Example.** At $(a,p,q,b)=(1,2,5,2)$ the peak minimum is two and the insertion minimum is four. A solution with four insertions needs peak at least four, achieved by the fourth row. A solution with peak two must spend at least five insertions, achieved by the second row. These are exactly the two undominated price pairs.

With cyclic shifts, the [eight passes](band_peak.md#one-trip-around-the-circle) apply at arbitrary widths. Each pass still takes an entire group across $P B$. Exchanging adjacent $P,B$ strands by one circulating inverse pair works without any equality of group sizes. The same turns cancel, using $pb$ insertions at peak two. To get $aq$ insertions reflect the positions and swap the names $A,B$ and $P,Q$. The clasp orientations then reverse. The triangle check still works because $P$ always passes over $A$ and $Q$ always passes over $B$ in the renamed diagram. Reflection back gives the desired play.

## Exact triangle count

For either rule on cuts, the minimum number of triangle moves is

$$
4\min\{pb(a+q),\, aq(p+b)\}.
$$

The first and fourth rows use $4pb(a+q)$ triangles. In the first row the switches use $2apb$, the two sweeps through $K$ use $4pqb$ together, and the sweep through $T$ uses $2abp$. Exchanging upper and lower roles or reflecting gives the counts for the other rows. The second and third rows use $4aq(p+b)$. A row with the smaller count is available. For example $pb(a+q)\le aq(p+b)$ gives $1/a+1/q\le1/p+1/b$, so $b\le a$ or $p\le q$.

For the lower bound fix a transversal and use its four band letters as strand labels. Write $t_{APQ}$ for its number of triangles on the three indicated labels, and similarly for the other triples. Follow its [crossing tracks](../puzzles/hand_bight.md#why-no-move-count-can-improve). In the diagram of the history, join the two events of each insertion or deletion and follow each physical pair through swaps and triangles. The result is a collection of tracks in a disk, capping the empty end of a cylinder if cuts move. Initial events are paired into arcs with the same physical pair and opposite signs, since each reversal in time reverses the sign and arcs connecting two initial events reverse time an odd number of times.

The two $P,Q$ arcs each join the first clasp to its inverse. The two $A,B$ arcs similarly join the other two clasps. Each arc of one kind has alternating boundary ends with each arc of the other kind and must meet it in a swap. Choose one swap for each of the four arc pairs. Let $z$ count those chosen swaps where $P,Q$ occupy the two left positions and $A,B$ the two right positions.

At both ends of a $P,Q$ arc, strand $A$ lies to its left and $B$ to its right. Each outsider's side relative to the arc can change only at a triangle with that outsider. In a swap the outsiders can exchange with one another but stay on the same side of the pair. In a pull or insertion they have the same positions at both joined events. Recutting retains the labelled order at the tracked crossing.

Thus a $P,Q$ arc used on the left needs two $A,P,Q$ triangles to transfer $A$ to its right and back. The accompanying $A,B$ arc on the right needs two $A,B,Q$ triangles to transfer $Q$ to its left and back, because the initial $A,B$ meetings have $P$ to their left and $Q$ to their right. Each arc serves at most two chosen swaps, and each triangle involves only one of the arcs being counted. Applying the same argument to the other orientation gives

$$
t_{APQ},\,t_{ABQ}\ \ge z,\qquad
t_{BPQ},\,t_{ABP}\ \ge 4-z.
$$

Sum over transversals, dividing each triple's count by the size of the omitted band. Every triangle on three distinct bands then contributes once. Triangles using fewer bands can only raise the actual cost. Hence the triangle count is at least

$$
\sum_{\text{transversals}}\left[
z(1/b+1/p)+(4-z)(1/a+1/q)
\right]
\ \ge\ 4apqb\min\{1/b+1/p,1/a+1/q\},
$$

as claimed.

If $pb<aq$ and exactly $pb$ insertions are allowed, then $A,Q$ never meet. This forces $z=0$ on every transversal, giving the possibly larger minimum $4pb(a+q)$ under this constraint. At sizes $(1,2,5,2)$ the fixed-cut example above therefore has exactly two undominated triples of prices **(peak, insertions, triangles)**, namely $(2,5,80)$ and $(4,4,96)$. Every solution with at least five insertions is matched or improved on all three prices by the first triple, and the second does the same for solutions using four insertions.

## Checks and scope

The [independent checker](../../lab/test_band_locked.py) tests the projection for every possible first deficient pair on 83 choices of sizes and equal sizes through 16. It checks the four switch constructions on all 83 choices, the reduced event test with nested insertions, and distances in small permutation layers. Run `python -B lab/test_band_locked.py`. The tests are finite. The proofs above cover all positive sizes. Priority and physical trials remain unverified.

## Lean coverage of the lower bounds

[BandBarrier.lean](../../proofs/BandBarrier.lean) verifies the two-list projection argument. For closed adjacent-swap replays it proves the first deficient pair obstruction, the scheduled peak lower bound, concentration at an endpoint for equal widths, and the insertion cover and price inequalities. The proof allows a relaxation of the elementary mixed edits. The passage from braid syntax to the projections and charging each insertion once is a written argument. The upper schedules, cyclic shifts, exact triangle counts and full itinerary recovery are outside this formalization.
