# Two more strands buy one fewer loop

Take four bundles of cords and straighten the band braid of [Vernitski, Section 6](https://arxiv.org/pdf/2611.27472#page=16). A move can replace a strip of arbitrary length but may involve only $k$ consecutive positions. How much extra length is needed during the solution?

**With the cut fixed, increasing the width from three to four does nothing. Increasing it from four to five saves two crossings. Every subsequent odd width saves another two until the peak reaches zero.** The smallest bundle sets the scale. Allowing cyclic shifts gives a different answer.

For example, with four bundles of four cords, start with 256 crossings.

| Window width $k$ | Least peak length, fixed cut | Least peak length, free cyclic shifts |
|---|---:|---:|
| 3 or 4 | 262 | 258 |
| 5 or 6 | 260 | 258 |
| 7 or 8 | 258 | 258 |
| 9 or more | 256 | 256 |

This resolves the [intermediate width question](band_loops.md#intermediate-widths-and-elementary-moves) in the stated model. The lower bound uses a three-strand test that works even on long replacements. The construction moves the traveler around equal portions of the two bundles, then clears the rest with elementary triangles.

## Exact prices

Use the [two clasp diagram](band_locked.md#moves-and-the-general-result) with positive band sizes $a,p,q,b$ in order $A,P,Q,B$. A clasp exchanges adjacent bands and exchanges them back, passing the left band over the right both times. Write $K$ for the clasp on $P,Q$ and $T$ for the clasp on $A,B$ when adjacent. Let $G$ pass $P$ left over $A$ and $Q$ right over $B$. The starting diagram and length are

$$
V=KGTG^{-1}K^{-1}GT^{-1}G^{-1},\qquad
N=4(a+q)(p+b).
$$

Use [Definition 21](https://arxiv.org/pdf/2611.27472#page=14). Between two cuts, choose a block of at most $k$ consecutive positions. Replace a subword supported there by any equal braid on those positions with at most the original number of letters. Also allow disjoint commutations and insertion of one adjacent inverse pair. The goal is the empty word. The fixed-cut rule forbids moving a prefix to the end. The cyclic rule permits it. Inverting the whole word and reversing its order may be allowed in either case since this symmetry can be pushed to the end. All strands are retained during play.

Count the largest excess above $N$ and the cumulative number of inverse pairs inserted. A length-preserving window can move a cancelling pair to different strands at zero insertion cost. The price is measured at the ends of moves. No bound inside a continuous isotopy implementing a window is assumed.

**Theorem.** Let $d=\min(a,p,q,b)$ and $k\ge3$. The two minima are achieved together.

| Rule | Minimum extra crossings at peak | Minimum pairs inserted in total |
|---|---:|---:|
| Fixed cut | $2h$ | $h=\max(0,d-\lfloor(k-1)/2\rfloor)$ |
| Cyclic, $k\le2d$ | 2 | 1 |
| Cyclic, $k\ge2d+1$ | 0 | 0 |

All peak lower bounds survive even if a replacement can itself increase length. At width two there is no solution under either cut rule, even with expansions. Project onto one strand per band. A two-position move restricts to a two-position move or vanishes, so [the width-two obstruction for four cords](band_loops.md#finish-while-reusing-the-same-pair) applies.

Even width three permits more than elementary triangles. Compare the [elementary fixed-cut price](band_locked.md), where the least peak excess is $2d$ and the least number of insertions is $\min(pb,aq)$.

## Switching two equal groups

Write $t=\min(d,\lfloor(k-1)/2\rfloor)$, so $h=d-t$. Choose one of the [four traveler switches](band_locked.md#four-fixed-cut-constructions) aimed at a band of size $d$. In its local coordinates a single traveler $x$ lies between a left band of size $l\ge d$ and the target band of size $d$. It goes over the left band, waits through the clasp, and comes back. The desired detour goes over the target instead. The reflected, inverted clasp and uniformly under versions use the same argument.

First split off $h$ target strands one at a time by the [one-pair maneuver](band_loops.md#switch-one-detour). For each split, the first target strand passes through the left band, then the smaller clasp occurs, then it passes back. Insert a pair between that strand and $x$ just after its first pass. Move the second crossing through the smaller clasp by commutations. At either end a sequence of triangles places the traveler's new crossing outside the clasp. The remaining left detour is now around a clasp with one fewer target strand.

In the residual clasp let $R$ be the remaining $t$ target strands. Split the left band into a far group $F$ of size $t$ and a near group $D$ of size $l-t$. The order is $F,D,x,R$. Use these names for passes.

* $L_D,L_F$ take $x$ left over the indicated group. $J$ takes it right over $R$.
* $C$ takes $R$ left under $D$, and $C'$ takes it back over $D$.
* $S$ clasps $F,R$.

Commuting disjoint events, the residual left detour is

$$
L_D\, C\, [L_F S L_F^{-1}]\, C' L_D^{-1}.
$$

Indeed the clasp on $F D,R$ is $C S C'$ up to commutations. Within a pass one can use either group a strand at a time because this preserves the order of events along every strand.

The bracket occupies exactly $2t+1\le k$ consecutive positions. Replace it by $J S J^{-1}$. The lengths are equal and the traveler stays above every strand it meets. Removing it gives the same braid $S$ in both cases, so [the layers lemma](https://arxiv.org/pdf/2611.27472#page=18) gives equality.

Now change $L_D C J$ into $J C L_D$. Use the same operation backwards on the other end, turning $J^{-1} C' L_D^{-1}$ into $L_D^{-1} C' J^{-1}$. For each strand of $R$ slide its crossing with $x$ past its pass through $D$, one triangle per strand of $D$, commuting unrelated events out of the way. Each triangle is legal since $x$ stays highest. This gives

$$
J C L_D\, S\, L_D^{-1} C' J^{-1}.
$$

The two trips through $D$ now commute across $S$ and cancel, returning $l-t\ge h$ pairs. Unwind the earlier splits by commuting the new inner trips past disjoint outer passes. This finishes the right detour. Every subsequent traveler can use the same budget. As in the four-switch proof, the two final clasps can then be moved past each other by full sweeps and erased without any additions.

**Keep the pairs.** To reuse a pair instead of deleting it, move it to the beginning. An inverse pair can change its generator index by one or change its sign within three positions, since both pairs represent the identity. To move over a neighboring crossing, first use its generator index. Moving the pair through that letter is equality in the two-position group. Repeating these operations moves the pair to any desired gap and lane. Park the $h$ refunds needed for the next traveler and delete any excess. This achieves the stated cumulative price as well as the peak.

With free cyclic shifts use the [circulating solution](band_peak.md#one-trip-around-the-circle) at widths below $2d+1$. Its single pair is ready for deletion after each circuit. Move that pair to the start by changing the cut and give it the required next index. Only the initial insertion is paid. Use the fixed-cut solution when $h=0$.

## What a projected three-strand move preserves

Record each crossing by its physical pair, overstrand first. Delete adjacent identical records and commute records with disjoint labels. The [reduced record](band_locked.md#what-a-four-strand-record-remembers) is unique up to those commutations. Briefly, two identical records can cancel if everything between them is disjoint from them. Two such cancellations with distinct occurrences remain possible after each other, and a shared occurrence leaves the same third record up to commutation. Induction on length proves uniqueness. In the cyclic case also reduce across the cut and identify rotations. A canceled pair has opposite crossing signs, since the two strands exchange relative order at the first crossing and do not meet again before the second.

**Three-strand lemma.** Suppose two equal braid words on three strands both avoid crossings between a specified pair of labels $y,z$. Their records agree after adjacent identical records are canceled, regardless of how many times the third label $x$ meets the others.

Take $y$ to the left of $z$. Identify the transverse plane with the complex plane, real coordinate left to right and imaginary coordinate height over the page. Use the same letters for the three points. On any path of these labelled configurations the coordinate

$$w=(x-y)/(z-y)$$

avoids 0 and 1. Equality of braids gives homotopic paths of $w$ with fixed endpoints, even if the isotopy itself brings $y,z$ into projected alignment.

For each diagram separately, $u=\Re(z-y)>0$. Put $v=\Im(z-y)$. We may continuously shear and scale $w$ to use the coordinate

$$
w'=\big(\Re w-(v/u)\Im w,\ ((u^2+v^2)/u)\Im w\big).
$$

Indeed interpolate the shear from zero and the positive vertical scale from one. These maps fix both punctures and the entire real axis, including the endpoints of the diagram. The first coordinate is $\Re(x-y)/u$. At 0 and 1 in that coordinate the second coordinate is respectively the height difference from $y$ and from $z$. Thus crossing the four vertical rays above and below 0 and 1 reads exactly the four possible ordered physical pairs.

Map the punctured plane to the graph with three vertices for the left, middle and right regions and two edges across each separating line, one above its puncture and one below. For an explicit continuous map use strips of half-width $\min(1/4,|\Im w'|)$ about the lines. Traverse the appropriate edge linearly across each strip and collapse the remaining regions to their vertices. This is continuous where the width vanishes since the two punctures themselves are absent. For a generic diagram the edge path, after removing partial traversals which turn back, reads the successive ray crossings. Its backtracks are exactly adjacent identical records. Homotopic paths in a graph have the same reduced edge path by lifting to the [universal covering tree](https://pi.math.cornell.edu/~hatcher/AT/AT..pdf#page=95). This proves the lemma. On two strands the corresponding fact follows just by signed sum.

## Keeping four labels under observation

For the lower bound suppose $3\le k\le2d$ and a fixed-cut solution stays within $2H$ extra crossings, with

$$
0\le H< h,\qquad r=d-H,\qquad k\le2r .
$$

The last inequality follows from the first. Length differences are even by the permutation, so such a budget covers every proposed improvement. We prove impossibility. The argument also treats free cyclic shifts when $H=0$.

Use the two ordered lists $U=A Q$ and $W=P B$. Initially each pair between lists meets four times, and there are no meetings within a list. Call those between-list pairs the original pairs. Stop at the first move causing a **deficit**, meaning that some original pair now meets fewer than four times in the entire diagram. It must be a window replacement. Earlier diagrams have all $N$ required crossings, leaving at most $2H$ crossings within lists. Every diagram induces the identity permutation. Hence at most $H$ distinct within-list pairs can meet in any one of those diagrams.

Here are two consequences of the fixed start. Distance in a list means the difference of its two initial indices.

1. Two labels at distance $D>H$ in a list cannot yet have met in a diagram. To meet, the two would first have to pass the $D-1$ intervening labels between them, in the sense that each intervening label must cross at least one endpoint. Together with the pair itself that costs $D$ distinct within-list pairs.
2. A block of consecutive positions containing both labels contains at least $D+1-H$ members of that list. Each missing intervening label has already crossed an endpoint by this horizontal slice. For a pair at distance $D$ in one list and another at distance $F$ in the other, a block containing both pairs has size at least $D+F+2-H$. The missing labels in the two lists consume disjoint portions of the same budget.

When $H=0$ there are no within-list meetings at all before the first deficit. Thus even changing the cut has preserved the order of each list. This is why we may use the same estimates in that case.

Choose one physical label per band, called a transversal. Its two within-list distances $D,F$ will be useful whenever

$$
D>H,\qquad F>H,\qquad D+F+2-H>k. \tag{1}
$$

Before the deficit its reduced record stays equal to the original one. In fact no prior window can contain all four labels by the second estimate at its starting slice. Forgetting all other strands preserves equality of the subbraids. With three labels in the window, one pair belongs to the same list and does not cross on either side of the move. The three-strand lemma applies. With two or fewer labels the assertion is immediate. Disjoint commutations, including ones outside a common window, preserve the record too.

Writing the four band names for their retained labels, that reduced record is

~~~text
PQ QP   PA QB AB BA QB PA   QP PQ   PA QB BA AB QB PA
~~~

Every two consecutive occurrences of an identical record have an intervening event on one of their labels, even around the join. In any pre-deficit word its sixteen surviving events have this order along each strand, up to rotation when cuts are free. In that cyclic case $H=0$, so every earlier word has exactly the original four meetings per interacting pair and needs no cancellations after projection. The signs of survivors are also retained. Removing an inverse pair does not change the orders at other events. In the cyclic game, a recut transports the physical order at each crossing.

## Why a first deficit cannot pay for itself

Take the block of positions in the proposed first deficit move and count its labels from each list. Name the more numerous list $U$ and the other $W$, interchanging the names if needed. Write $s$ for the number from $W$. Thus $1\le s\le r$. The same physical labels occupy this block before and after the replacement.

Let $x\in U$ and $y\in W$ be a pair that becomes deficient. Both are in the block. Choose $x^*,y^*$ at the far end of the other band in their own respective lists. The two distances are at least $d$, so (1) holds. In particular $y^*$ is outside the block, since including it with $y$ would require at least $d+1-H=r+1$ members of $W$.

### How much can one pair lose?

Consider the surviving events for that transversal immediately before the replacement. The interval of the word that is about to change contains no meeting of $x$ with $y^*$. Along $x$ the two possible partners in the reduced record occur in alternating groups of two around the circle. Hence at most two surviving meetings of $x,y$ lie inside the interval. For a clasp pair ($P,Q$ or $A,B$) the two within any one group have the same crossing sign.

To include all extra events in this argument, let $c$ of the four surviving $x,y$ events be inside, of signed sum $S$. Suppose $u$ canceled $x,y$ events inside were matched with events outside. Canceled pairs wholly inside have sum zero. The inside signed sum therefore has magnitude at least $|S|-u$, and is preserved by the replacement by projection to two strands. Outside, at least $4-c+u$ events remain. Thus after the move this pair still meets at least

$$4-c+u+|S|-u=4-c+|S|$$

times. Only a pass pair ($A,P$ or $Q,B$) can be deficient, and then only by two crossings, by parity. Also, the surviving events used here are actual occurrences. Reduction may commute events, but it never changes the relative order of surviving occurrences along $x$.

### Which new crossings have to appear?

If $x,x^*$ still did not cross after the move, the reduced record of this transversal would have survived once more. Indeed $y^*$ is outside, and the three-strand lemma or its two-strand version applies. That would keep all four meetings of $x,y$. Therefore $x,x^*$ now cross. This is new, so $x^*$ is in the block. The number from $U$ is at least $r+1$, whence $s\le r-1$.

Call an $x$ with some deficient partner active. All active labels are from just one band of $U$. Otherwise the window contains both extreme labels of $U$, by applying the preceding paragraph to one active label in each band. Those extremes are at distance at least $2d-1$. They alone force at least $2d-H\ge2r$ members of $U$ in the block, leaving no room for $y$.

Fix an active $x$ and let $j$ be its number of deficient partners. They all lie in the same pass band of $W$, and $1\le j\le s\le r-1$. Choose the one farthest from the boundary between the two bands of $W$ and call it $y$. Its distance from $y^*$ is at least $d+j-1$.

Use as a new fourth label any of the $j+1$ farthest members of the other band of $U$ from $x$. Call it $z$. For this transversal the distances obey

$$
D=\operatorname{dist}(x,z)\ge d-j\ge H+1,\qquad
F=\operatorname{dist}(y,y^*)\ge d+j-1,\qquad
D+F+2-H\ge2d+1-H>k .
$$

This is why we chose the deepest deficient partner. Each additional partner lets us use one more fourth label while keeping the sum of distances large enough. By (1) and the same three-strand argument, **all $j+1$ pairs $x,z$ must cross after the move**. The pairs forced by different active labels are distinct since all active labels are in one band.

Let $J$ be the total number of deficient pairs and $u_0$ the number of active labels. We have forced $J+u_0$ within-list pairs. There are at least $H$ more. Take one active $x$ and its new meeting with $x^*$. The $H$ members of the opposite band nearest the boundary in $U$ were initially between them. None belongs to any of the sets of farthest labels just used, since $j+1\le r=d-H$. To permit this meeting each must cross $x$ or $x^*$, giving $H$ further distinct pairs. This last distance argument applies also in the cyclic case under consideration, where $H=0$ and no further pairs are required.

The whole diagram still induces the identity permutation, so each forced pair contributes at least two crossings. The resulting diagram has length at least

$$N-2J+2(J+u_0+H)=N+2H+2u_0>N+2H.$$

This contradiction rules out the first deficit. With fixed cut it proves the full peak bound. With free shifts it rules out a zero peak for $k\le2d$. Cumulative positive length change must cover the peak, and the constructions above pay for it only once.

**Returns at lower budgets.** With the cut fixed and $H<h$, a visit back to length $N$ preserves every signed itinerary. Indeed there are no deficits, so the counts have all returned to baseline. For each interacting pair use both farthest alternatives in (1) to recover its overpasses in order. For each strand use the two extreme labels of the opposite list and the farthest alternative in its own list. These distances also satisfy (1), so both extreme visits are prescribed. The [walk argument](band_locked.md#all-returns-below-the-threshold) then forces all partner orders. Thus only commutations separate the returned word from the original.

## Checks and limits

Run `python -B lab/test_band_width.py`. The [checker](../../lab/test_band_width.py) runs the construction at every width from 3 to $2m+1$ for $1\le m\le6$. It keeps the actual word with parked pairs alongside the simpler program which repeatedly inserts and erases them. It checks the exact positive variation, peak, adjacent positions, triangle conditions and layered window support. It also runs asymmetric examples in the first orientation, checks surviving signed groups and the counting inequalities on finite ranges, and compares three-strand reduced records with matrix and exponent data through length nine. The matrices are a consistency test. The proof of the three-strand assertion uses the punctured plane.

These are proofs and finite checks for the diagram game. No Lean verification, physical trial or proof of historical priority is claimed. The proof concerns the indicated family of two clasps. Changing each clasp into an arbitrary higher power is a separate problem.
