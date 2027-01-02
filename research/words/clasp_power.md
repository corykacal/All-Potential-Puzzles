# Parallel copies of the entire hard four-strand family

**Proposed answer to the band part of [Vernitski's Question 5](https://arxiv.org/pdf/2611.27472#page=29).** The three properties of [Theorem 24](https://arxiv.org/pdf/2611.27472#page=17) persist for every $w_\epsilon(p,q)$ in Theorem 6, including odd exponents. Naturally its length changes with the exponents. A move on $2m$ strands still cannot change anything beyond commutations. A move allowance of $2m+1$ still suffices to unravel the whole word without increasing its length. This addresses the extension proposed in [Remark 37](https://arxiv.org/pdf/2611.27472#page=26). The key to odd exponents is local. Three successive exchanges force any interval reaching through them to include both complete bands.

There are also exact elementary prices. The total number of new inverse pairs needed is independent of the powers. The number of triangles grows linearly in their sum. In contrast, the leading term of the number of swaps of independent crossings grows as their product.

## Game and results

Use four ordered bands $A,P,Q,B$ of $m$ parallel cords each, with no internal crossings. Pick nonzero integers $u,v$ with $U=|u|\ge2,V=|v|\ge2$. One exchange is a crossing of adjacent whole bands, left over right for a positive exponent and left under right for a negative exponent. Write $D_i(n)$ for $|n|$ such exchanges on band positions $i,i+1$, using the sign of $n$. In reading order put

$$
K=D_2(u),\qquad T=D_2(v),\qquad G=D_1(-1)D_3(1),
\qquad W=KGTG^{-1}K^{-1}GT^{-1}G^{-1}.
$$

Each symbol names positions, even when the occupant changes. The inner cords $P,Q$ always travel above the outer cords $A,B$ in the mixed passes $G^{\pm1}$. This is the parallel replacement of [the Section 2 word](https://arxiv.org/pdf/2611.27472#page=4) with $u=-p,v=q,\epsilon=-1$. Flipping every crossing covers the other lift with signs of the powers reversed. The twist blocks of the same type restore their original physical bands by the end, so the whole permutation is the identity. The initial length is $N=(2U+2V+8)m^2$.

Allow commutations, cyclic shifts and reversed inversion as in the paper. The goal is the empty diagram. The rules below differ in what can happen inside one move.

* A **window** replaces any contiguous subword on at most $k$ consecutive positions by an equal braid there of no greater length, as in [Definition 21](https://arxiv.org/pdf/2611.27472#page=14). On $k\le2m$, every window on every commuted, shifted or reversed-inverted start simply reorders disjoint crossings of that subword. On $k=2m+1$ there is a solution without insertions. These statements allow extra unused outer strands.
* **Elementary** play uses commutations, legal triangle moves and inverse-pair deletions, with the added option of inserting one adjacent inverse pair. Every intermediate length counts. With or without cyclic shifts the minimum cumulative insertions are $m^2$ pairs and the minimum triangle count is $2(U+V)m^3$. One play attains both with peak length $N+2m$. For even $u,v$ and a fixed cut this peak is optimal.
* For elementary play count a commutation as one swap of neighboring independent events. With the standard block input above, its minimum lies between $UVm^4$ and $UVm^4+O((U+V)m^4)$, with an absolute constant. The upper bound works at the two exact minima just given, and the lower bound has no budget restriction.

Thus at $m=3,u=3,v=-5$, a 216-crossing diagram is rigid on six strands but clears on seven. Elementary play needs nine added pairs and 432 triangles in total, and at least 1,215 independent swaps. The results concern diagram manipulation. They assume access to the specified crossing edits and make no claim about physical slack or reach.

## First prove window rigidity for even powers

This part adapts the [three-strand projection lemma](band_width.md#what-a-projected-three-strand-move-preserves). An ordered event records its physical overstrand and understrand. Equal subbraids on three labels avoiding contact of a given pair on both sides have the same reduced event record, canceling consecutive identical events. On two labels use the signed sum. Independent events can be commuted. In particular, if a projection to four labels sees at most three in a window and a pair of those three never crosses on either side, the whole projected reduced record survives. Use a linear cut for this comparison, even if a cyclic shift produced the input. Reversed inversion can be undone on both sides of a proposed move.

With even powers the two lists $A Q$ and $P B$ retain their internal orders in the input. A transversal takes one label from each band. On it the only meetings are

* the two $P,Q$ blocks of $U$ meetings each, with opposite block signs,
* the two $A,B$ blocks of $V$ meetings each, also with opposite block signs,
* four $P,A$ and four $Q,B$ meetings, one per mixed pass.

The projected list of events is reduced even across the join. Within a twist the physical overstrand alternates. Between successive blocks of that twist each participant meets another partner. Between identical pass events at least one of the two participants meets a twist partner. These facts persist under commutations and recutting.

### No pair can lose crossings

Take a proposed non-lengthening replacement on at most $2m$ positions. The physical labels in the block are the same on the two sides. Denote the more numerous list in that block by $X$ and the other by $Y$, and let $s$ be the count from $Y$, so $s\le m$. Ignore idle outer labels. Call a pair deficient if its total meeting count drops.

Suppose $x\in X,y\in Y$ become deficient. Choose $y'$ from the other band of $Y$ outside the block, possible since $s\le m$ and $y$ is inside. The interval on $x$ avoids $y'$. In the original cyclic itinerary on $x$, its meetings with $y$ and $y'$ alternate in groups, one group a twist of constant sign and the other two pass meetings. Hence the interval contains at most one group of $x,y$ meetings. The two-strand signed sum rules out losing any twist meetings. Only a pass pair can be deficient, by at most two.

For **every** $x'$ in the other band of $X$, the replacement must make $x,x'$ cross. Otherwise the transversal $x,x',y,y'$ would have its original reduced record by the projection lemma, precluding this deficit. This forces $m+1$ members of $X$ inside, so $s\le m-1$. All labels $x$ of deficient pairs come from one band, since activating both requires all $2m$ labels of $X$ as well as $y$. Thus each such $x$ forces $m$ distinct new pairs, each meeting at least twice by purity, while losing at most $2s$ crossings. This contradicts the length budget.

Every pair therefore keeps its count. There are still no within-list meetings, or contacts with idle cords. For each interacting pair choose both opposite-band alternatives at the far ends of their lists. The four labels cannot all fit, since each list would require at least $m+1$ positions. The projection lemma and equality of counts preserve the full ordered sequence of overstrands for that pair.

### No strand can change the order of its partners

Fix a label $x$ in the window. Read its crossings as a walk on the ordered opposite list, with vertex equal to the number of those labels to its left. An edge crosses the corresponding label. The initial and final vertices and every edge count in the interval are fixed. The boundary vertex $m$ separates the two bands. In the printed circular itinerary, the visits to either band come in runs from this boundary back to it. A pass run goes straight to the extreme and back once. A twist run goes to the other extreme and back repeatedly, with constant crossing sign.

If both bands are visited in the interval, at least one of them is visited only partially, since $x$ leaves room for at most $2m-1$ other labels. No complete excursion in that partial band occurs. Its events therefore consist only of a possible initial straight trip to the boundary and a possible final straight trip from it. These use the minimum number of steps in that band compatible with the endpoints and visiting the other band. The new walk must make exactly those same trips. This leaves a contiguous interval on just one band. When only one band was visited to begin with, use the original interval directly.

This remaining part is a segment of one run. In a pass run its path is forced by the two endpoints and edge counts. It is monotone or goes to a single farthest vertex and back, using exactly the distance needed to visit that vertex. In a twist run every crossing has the same sign. The signed sums and counts force that sign in the replacement too. For any two partners in this run project the window onto them and $x$. The partners never meet. All projected crossings have one sign, so no cancellation is possible in the three-strand lemma. This fixes their relative order on $x$, for every pair of partners.

Hence every signed itinerary is fixed. A desired first event may now be commuted to the front, since all events preceding it are disjoint from its labels. Repeat to recover the exact subword. This proves rigidity at even powers without assuming a twist visits its extreme only once.

## Why odd powers inherit the same obstruction

Read bi-infinite periodic copies of the word. A recut just changes where we read one period. Lift each commutation to every copy, and undo any reversed inversion on both sides of the proposed replacement. Regard crossings as individual occurrences. The order along every physical cord is unchanged by commutations. Any contiguous interval after commuting is **convex** in this order. If two selected events are joined by a forward chain along cords, switching cords at crossings, every intermediate event is selected as well.

**Three exchanges.** Suppose an interval reaches from before a twist of at least three exchanges to after it, with the entering event on a twisting cord $x$ and the leaving event on a twisting cord $y$. The interval contains all $2m$ twisting labels. If $x,y$ belong to opposite bands, their first and third mutual crossings enclose, along each of the two cords, contacts with every member of the opposite band. Indeed consecutive exchange sweeps traverse the partners in opposite orders, so the two intervening turns cover both ends. If they belong to the same band, possibly $x=y$, take any cord $z$ of the opposite band. Its meeting with $x$ in the first sweep and with $y$ in the third enclose the whole second sweep on $z$. Convexity forces those events for every $z$.

Consider now any odd twist. A selected event strictly before its block and another strictly after it would force the situation just described. Follow the earlier event forward along a cord to the mixed pass immediately before the twist, using the event itself if already in that pass. Follow the later event backwards similarly. Each mixed event has a twisting participant, and the preceding argument gives a chain between them. Thus the selected interval includes all twisting labels and at least one outsider at a mixed event, exceeding $2m$.

Consequently in the original periodic block order an interval can touch an odd twist only at an end of its span, or lie entirely inside it. Odd twists occur at least twice per period when either exponent is odd, with at most one intervening twist. The span fits within one period, possibly starting at an odd block and ending at the next odd block. Lengthen each odd block to the next even power by adjoining one exchange of the same sign, **outside** the selected span. For a touched first block prepend it, and for a touched last block append it. For a single touched block containing the entire interval either side works.

This embeds the exact same window word in a commuted cyclic cut of an even-power instance. To see why, work with generator indices and signs. Each exchange is specified by its positions, independently of which physical bands arrive. Keep the full blocks from the first touched block through the last, including intervening mixed passes. Restrict the commuted order to those occurrences. It is obtainable by commutations within that finite segment, since any two occurrences whose order changed have independent generator indices. The selected interval stays contiguous in this restriction. Added exchanges lie outside the segment, and the second copy of each twist receives the matching length adjustment. Thus its proposed replacement would also be a window in the even case. Rigidity there proves the assertion here.

## Upper schedules with the cut fixed

After $K$ call the two inner bands on the left and right $I,J$. They may be $Q,P$. Inside $GTG^{-1}$ the members of $I$ travel left over $A$, then return over the band ending on the left after $T$. Switch them, from rightmost to leftmost, to trips on the right. At any step the remaining left trips and already chosen right trips use disjoint labels, so commute these to expose one traveler immediately around $T$.

**Window schedule.** Change that one traveler's detour from left to right in a single window on $2m+1$ positions. Both versions have the same endpoints and length and leave precisely $T$ upon forgetting the traveler. It is above every strand it meets, so equality follows from [the layers lemma](https://arxiv.org/pdf/2611.27472#page=18). This works whether or not the bands exchange places.

**Elementary schedule.** Let $L$ take the traveler left across $A$ and $J_0$ take it right across $B$. Write $C$ for one exchange from order $A,B$ to $B,A$ and $D$ for one back, using the sign of $v$. We use

$$
L C J_0\longrightarrow J_0 C L,\qquad
J_0^{-1}D L^{-1}\longrightarrow L^{-1}D J_0^{-1}.
$$

Each uses $m^2$ triangles. Take the $B$ strands one at a time. Interleave the traveler's pass across $A$ with the next strand's pass across $A$, in identical partner order. Move their mutual crossing through this row of pairs by one triangle per partner, and separate the passes again. Reverse the procedure for the other end. All triangles are legal because the traveler is highest. Similarly a complete sweep of a traveler across both bands moves through any intervening twist at one triangle per twist crossing. Slide it past one crossing at a time, commuting the unrelated letters of the sweep away and reversing the three meetings of the traveler and the two participants. The order of the traveling cord's partners changes with that exchange.

For $V=2s$ start with $L C(DC)^{s-1}D L^{-1}$. Insert $J_0 J_0^{-1}$ immediately before the last $D$, built outwards along the trip by $m$ nested inverse pairs. Apply the second change above. The sweep $J_0 L^{-1}$ now goes right over $B,A$. Bring it leftward in the word across $(DC)^{s-1}$. This gives

$$
L C J_0 L^{-1}(DC)^{s-1}D J_0^{-1}.
$$

Apply the first change and erase $L L^{-1}$. The result is $J_0 T J_0^{-1}$.

For $V=2s+1$ the return from the original left trip crosses $B$. Start with $L(CD)^s C J_0$. Insert $L^{-1}L$ immediately before the last $C$. Apply the first change at the end, giving

$$
L(CD)^s L^{-1}J_0 C L.
$$

Move the sweep $L^{-1}J_0$ across $(CD)^s$ and erase $L L^{-1}$. The result is $J_0 T L$ as required, since the right band is now $A$. Thus either parity costs $m$ insertions followed by $m$ refunds and $Vm^2$ triangles per traveler.

**Common finish.** Write $M$ for passing both inner bands together right over the right outer band. This is a positional instruction, as are $G,K,T$. After the switches the start of the word reads $K M T M^{-1} K^{-1}$. Move $K$ across $M$, past the disjoint $T$, and across $M^{-1}$, then erase $K K^{-1}$. Passing through either sweep takes $Um^3$ triangles, one per crossing of $K$ and sweeping cord. This leaves

$$
M T M^{-1} G T^{-1} G^{-1}.
$$

In $M^{-1}G$ erase the inverse trips of the right inner band across the right outer band. What remains sweeps the left inner band left over both outer bands. Move $T$ through this sweep in $Vm^3$ triangles, cancel $T T^{-1}$ and cancel the inverse trips. Equivalently this last sweep represents $M^{-1}G$ both before and after passing the twist, so the remaining $M(M^{-1}G)G^{-1}$ erases by reversing the same schedule. These instructions require only triangle moves, commutations and deletions, hence also work in the stated wide windows.

**Exactly the schedule size of Theorem 24(iii).** For window play compress each complete single-cord sweep through a twist into one length-preserving replacement. The entire subword uses the twist's $2m$ positions and the sweeping cord immediately beside them. The triangles prove equality, also when a twist interchanges bands. This costs $m$ windows for the initial detours, $m$ to pass $K$ through each side, and $m$ to pass $T$ through the cleanup sweep. Thus **$4m$ windows** of width $2m+1$ suffice, together with commutations and deletions. No minimality in this count is claimed.

## Lower prices and independent commutations

Every choice of one physical label from each band projects the start onto the four-strand $w_\epsilon$ with the given powers. This holds also when bands change sides. By [Theorem 6](https://arxiv.org/pdf/2611.27472#page=5) each projection requires an insertion under elementary moves, even allowing free recuts. A projected triangle losing a participant keeps the identical remaining crossing. Each insertion reaches at most $m^2$ of the $m^4$ choices, proving the $m^2$ bound.

For triangles and swaps use the [crossing tracks argument](band_locked.md#exact-triangle-count) on one such transversal. Cap the empty end of the history, join inverse events at insertions and deletions, and continue each crossing through triangles and commutations. This gives arcs pairing initial events of the same physical pair and opposite crossing signs, since the time direction reverses an odd number of times between two initial endpoints. Reversed inversion can be pushed to the end of the play. Cyclic shifting is just a change of cut.

Each of the $U$ arcs for $P,Q$ joins the first inner twist to the second. Likewise each of the $V$ arcs for $A,B$ joins the two outer twists. Every inner arc and every outer arc alternate at the boundary. They must meet, necessarily at a commutation of their two disjoint events. Such a swap can pay for just one choice of four labels and one arc pair. This gives $UVm^4$ swaps.

At both ends of an inner arc the two outsiders are on opposite sides of it, one on the left and one on the right. At the chosen swap they are on the same side. The side of an outsider can change only in a triangle on it and the tracked pair. Thus the arc needs a triangle before this encounter and another after it **along the arc**. They may involve different outsiders when an exponent is odd. The same applies to every outer arc. Each triangle on the transversal charges at most one such arc. This gives $2(U+V)$ triangles per transversal, each charge shared by at most $m$ transversals. The two lower bounds for insertions and triangles match the elementary schedule.

### Why the leading swap term is sharp

Count each disjoint swap once. In the common finish, moving $K$ past $T$ costs exactly $UVm^4$. Commutations are free in the paper’s window model. Here we charge for them separately in elementary play. The remaining work admits a uniform bound of order $(U+V)m^4$.

* Use a row schedule for each exchange, taking one member of the right band at a time. When a reversed schedule is needed at a flank, arrange it once before starting the traveler switches and keep it throughout. A change of exchange schedule needs at most $\binom{m^2}{2}$ disjoint swaps by putting each next event in place. There are $O(U+V)$ exchanges, including the two inverse blocks. Each entire mixed pass also needs at most $O(m^4)$ swaps to choose its initial or final schedule.
* Maintain the unswitched left trips followed by the right trips, and reverse this order on return. The next single trip crosses at most $2m^2$ events of disjoint right trips to reach its place, costing $O(m^3)$ swaps per traveler. Its new right trip appends in order. Within a flank, group each of the $m$ individual traveler contacts with its row of the exchange at cost $O(m^3)$ in all. Interleaving and separating two rows of length $m$ costs $O(m^2)$ per row pair. The exchange itself retains its row schedule.
* Passing any single sweep across one crossing takes $O(m)$ swaps, since its length is at most $2m$. The total number of those passages is at most the triangle count. The final exposed inverse blocks cancel consecutively, with only a constant number of reorderings of the remaining mixed passes.

This proves the claimed asymptotic as $\min(U,V)$ tends to infinity, uniformly in $m$. It does not determine the exact swap price for fixed small powers.

### An explicit swap count for the replay

Use the input order in the [checker](../../lab/test_clasp_power.py). For a forward exchange take the right band's cords from left to right, crossing each through the left band from right to left. Inverse blocks use the reversed schedules. Put $c=\binom m2$. The elementary replay spends exactly

$$
UVm^4+4(U+V)m^3(m-1)+m^2(3m-1)^2
+2\,\mathbf1_{\{V\ \mathrm{even}\}} c^2
$$

swaps. This counts a particular implementation, giving an upper bound on the optimum. For example the [single-strand calculation](../puzzles/hand_bight.md) can save swaps at $m=1$.

1. Besides the $UVm^4$ swaps of the twists, passing a sweep of length $2m$ through one crossing costs $2m-2$ swaps, one for each uninvolved sweep letter. A flank exchange also averages $2m-2$ swaps per triangle. Grouping the traveler contacts with their rows and separating them afterwards costs $mc$ each way. Interleaving and separating two passes costs $c$ each way on each of $m$ rows. Thus the flank costs $4mc$ swaps for $m^2$ triangles. Applying this rate to all $2(U+V)m^3$ triangles gives the second term.
2. After $j$ travelers have switched, exposing the next one at the twist costs $m^2(m+j)$ swaps on each side. Inserting its new right trip into the row schedule costs $(m+j)c$ on each side, as each contact passes the later rows of length $m+j$. Summing from $j=0$ to $m-1$ gives $2(m^2+c)^2$ swaps. In the cleanup, separating the two inner bands' trips costs $m^2c$, commuting the two mixed passes costs $m^4$, and assembling the sweep across the outer bands costs $m^2c+c^2$ for interleaving trips and transposing one exchange schedule. The other end has the reverse costs. This adds $2(m^2+c)^2$ more. Together these give $m^2(3m-1)^2$.
3. When $V$ is even the last exchange and its inverse must each change to the reversed flank schedule. This costs $c^2$ per exchange, since each choice of two labels from each of its bands reverses one independent pair of events. Keep the changed schedule throughout all switches. Restoring the old order after every traveler and then changing back would waste $2(m-1)c^2$ swaps.

## Additional peak results for even powers

With both powers even, [the fixed-cut distance argument](band_locked.md#the-first-pair-to-lose-a-meeting) applies verbatim with baseline multiplicities $2U,2V,4,4$ for $PQ,AB,AP,QB$. In brief, stop at the first pair to fall below its baseline. Every transversal containing that pair must already have seen a triangle, by its reduced record. Hence at least one endpoint must have met **every** member of the opposite band in its own list. Otherwise one missed label for each endpoint gives a triangle-free transversal. Reaching the farthest such member requires $m$ distinct within-list pairs in a single diagram, since each intervening label must cross an endpoint. Each pair costs two crossings above baseline by purity. Thus elementary peak $N+2m$ is sharp with a fixed cut.

For a fixed cut and non-lengthening windows of width $k\ge3$ plus inverse-pair insertions, the following sharper interval holds for even powers. Write $h=\max(0,m-\lfloor(k-1)/2\rfloor)$. Both peak excess divided by two and cumulative insertions are at least $h$ and at most $m$. For $k\ge2m+1$ both vanish. Whenever **either** $U=2$ **or** $V=2$ both minima equal $h$ at every width. In particular doubling just one clasp leaves these fixed-cut prices unchanged.

For the lower bound follow [the protected transversal proof](band_width.md#keeping-four-labels-under-observation). Here are the changes needed to track the longer records. Before the first deficit, with fewer than $h$ available pairs, the two distance tests for a same-list meeting and for inclusion in a window use only nonnegative excess over the new baseline. Thus the same transversals have unchanged reduced records. When the chosen fourth label is outside the first deficit window, the surviving $x,y$ events inside are again confined to one group. For baseline $n$, with $c$ survivors inside of signed sum $S$, the count afterwards is at least $n-c+|S|$. Indeed each canceled inside event matched outside can decrease the inside absolute sum by at most one and contributes a spare outside event. For a twist now $c$ may exceed two, but $|S|=c$. For a pass $c\le2$. Thus deficits are still confined to passes and cost at most two each. All [subsequent counting](band_width.md#which-new-crossings-have-to-appear) uses only that fact, distances and the new within-list pairs. The contradiction is unchanged.

For the upper bound use the elementary schedule with [pair parking](band_width.md#switching-two-equal-groups) in width three, paying only for the first traveler. When $V=2$, use the equal-portion window switch from that same proof instead. It needs only $h$ parked pairs, and the other twist enters only the common finish. When $U=2$, expose the literal subword $T(G^{-1}K^{-1}G)T^{-1}$ and apply the [dual traveler construction](band_locked.md#four-fixed-cut-constructions), so the short twist is again the one being switched. This does not require changing the cut.

These last fixed-cut bounds leave intermediate window peaks when both magnitudes exceed two unresolved, as well as the general positive peak with cyclic cuts. The equality at width $2m+1$ and the zero-budget obstruction below that width hold for **all** parities.

## Unequal widths and even powers

For even $u,v$ one can widen the bands independently to positive sizes $a,p,q,b$. These letters now denote sizes, not Vernitski's exponents. The baseline is $2Upq+2Vab+4(ap+qb)$. Let $d=\min(a,p,q,b)$. The elementary minima, optimized separately, are

| Price | Minimum |
|---|---:|
| Fixed-cut peak excess | $2d$ |
| Inserted pairs, either cut rule | $\min(pb,aq)$ |
| Triangles, either cut rule | $2\min\{pb(Va+Uq),aq(Up+Vb)\}$ |

For the first, replace $m$ by $d$ in the fixed-cut distance proof. For the second, every transversal needs a triangle or its reduced record would survive. Such a triangle requires a meeting of its $P,B$ pair or its $A,Q$ pair. Both are initially absent. If one pair of each type missed insertion they would together give a forbidden transversal.

For the third, choose one swap for each inner and outer arc pair on a transversal. Let $z$ of its $UV$ swaps have the inner arc on the left. Each inner arc serving at least one such swap needs two $A,P,Q$ triangles since $A$ starts and ends on its left. Each outer arc involved needs two $A,B,Q$ triangles since $Q$ starts and ends on its right. An inner arc serves at most $V$ swaps and an outer arc at most $U$. The other orientation gives the analogous needs for $B,P,Q$ and $A,B,P$. After dividing each triple by the size of its omitted band, this transversal contributes at least

$$
2z\left(\frac1{Vb}+\frac1{Up}\right)
+2(UV-z)\left(\frac1{Va}+\frac1{Uq}\right).
$$

The sum over all $apqb$ choices is bounded below by taking the smaller endpoint value everywhere. This gives the displayed minimum.

For attainment use the [four orientations](band_locked.md#four-fixed-cut-constructions) of the elementary switch, with the even-power schedule above. A $P$ traveler switching to $B$ inserts $b$ pairs and refunds $a$. Its switch uses $Vab$ triangles. The two sweeps through $K$ cost $2Upqb$ in all and the cleanup through $T$ costs $Vabp$. This gives $pb$ insertions and $2pb(Va+Uq)$ triangles. The dual reflected choice of $B$ travelers switching to $P$ gives the same totals. The two reflected choices with $Q$ switching to $A$ or $A$ to $Q$ give $aq$ insertions and $2aq(Up+Vb)$ triangles. The dual schedule just exposes the inner conjugate as above and puts each traveler uniformly underneath.

Choose a target of size $d$ for minimum peak, so each refund covers the next traveler. If minimizing either cumulative cost, any chosen orientation gives its stated totals regardless of the interim excess. When $pb<aq$ and only $pb$ insertions are allowed, no $A,Q$ meeting can occur, so $z=0$ throughout. The exact triangle minimum under this constraint is then $2pb(Va+Uq)$, which can be larger than its unrestricted optimum.

## Checks and scope

Run `python -B lab/test_clasp_power.py`. The [checker](../../lab/test_clasp_power.py) replays the elementary switches and the wide schedule, explicitly allowing nonpure individual twists. It checks triangle legality, the underlying layers of wide moves, total counts and peak, and exercises both signs for window moves. It tests the reduced records at every cut for even exponents of magnitude two through six, and the forward and backward dependency chains of three exchanges through width eight. The elementary examples use positive lower twists and both signs of upper twists. The proofs above are mathematical arguments. No Lean verification, physical trials or historical priority are asserted.
