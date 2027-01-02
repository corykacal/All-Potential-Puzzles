# Hub and Rim

**Wind a single thread so that any two neighboring pegs can hold it.** Two separated pegs must let go. The center peg counts as a neighbor of every other peg.

Use a pentagon and a center. You have **14 turns**. Once you have it, add another pentagon sharing the same center. You can solve both together in **24 turns**. That second pentagon costs exactly one trip each way around its five new pegs, even though *neither* pentagon works on those terms alone.

## Try six pegs

Use a long thread, six upright pencils in modeling clay and a mark in front for home. Lay the pencils in a line so they are easy to reach. Draw their neighbor map separately.

~~~text
      a
    e   b          Rim neighbors   ab  bc  cd  de  ea
      h            Center pairs    ha  hb  hc  hd  he
    d   c
~~~

1. Fix one end at home near the table. Take the other end on a clockwise or counterclockwise trip from home around one pencil and back. Approach from the front and leave the same way. Each trip costs one. Lay later thread above earlier thread. Keep slack.
2. Build one winding. Hold the other end at home above the start. Pull any pencils straight out. Can you straighten the thread between its ends, keeping it below the tips of the remaining pencils?
3. The thread must stay caught precisely when the remaining pencils include a pair on the map. Test the **same** winding again from scratch after each removal experiment. Remove all pencils to reset.

Write each trip as its peg name, lowercase for clockwise, uppercase for counterclockwise. To test without rewinding, cross out both cases of each removed peg. Erase adjacent opposite trips like aA or Aa until stuck. Nothing left means free. The first challenge needs only 16 trials. Try the ten listed pairs, the five separated rim pairs and the center alone. Every larger survivor set contains a listed pair, and every smaller free set lies in one of those six free tests.

**Hint.** Wind a, b, A, B. Both pencils together catch the thread, even though neither has any net winding. Look for chances to use one trip in several such catches.

### Answers

~~~text
One rim    abcde           badcaeAhDEBCAH
Two rims   abcde, fgijk    hCehDaEbFiGjHIkHJfKgAcBd
~~~

In the first answer, keeping a and c leaves acaACA which clears. Keeping a and b leaves baaABA which reduces to baBA. For the second answer the new rim closes from k back to f. The two rims have no direct neighbor pairs between them. Test **every** independent set or its maximal extensions. Two-peg tests alone are no longer a certificate.

### Which motion is scored?

The ideal strand rises strictly with height from one eyelet to the other. It is a graph over height, with a planar position at each level. Both endpoints project to home. Each pencil is a vertical obstacle through the full range. Slack can be fed through an eyelet. Only the initial winding trips are charged. There is no extra charge for moving between trials.

As in [Six pegs](../words/rope_station.md#geometry-and-travel), a homotopy of the projected path lifts to a deformation of the strand by giving every point its own height. There are no strand collisions. The punctured plane retracts onto one loop per remaining pencil, using fixed approaches from the front, so erasure followed by free reduction tests exactly whether it can straighten. Testing a subset after a successful release always gives another release. A trapped pair therefore certifies every superset.

A tabletop winding approximates this model. A peg you can slip over loses its effect. A wrong overcrossing can create a different link. Friction, finite thickness and too little slack can all fake a catch. A failed tug is inconclusive. Use the written test as referee. There has been no physical trial.

## Exact turn prices

Use any number of disjoint rims of lengths $n_i\ge5$ with one common hub. Each peg $v$ has nonnegative price $c_v$ per turn in either direction. Put $m_i=\min_{v\text{ on rim }i}c_v$ and $d_i=\lceil n_i/2\rceil$. The minimum price among **all** winding words is

$$
\boxed{2\sum_v c_v+
\min_T\left(
2\sum_{i\notin T} m_i+
2c_h\left\lceil\frac{\sum_{i\in T}(d_i-2)}2\right\rceil
\right).}
$$

Here $T$ is the set of rims whose pegs each occur exactly twice. Call these rims thin. The remaining rims can each be served by two extra turns of one cheapest peg. To minimize the expression, process rims one at a time. Keep the cheapest unrounded surcharge of each parity of the sum of $d_i-2$. Charge one more hub turn for odd parity at the end. This takes a linear number of arithmetic operations.

At unit prices, if $k$ rims have length five or six and $t$ are longer, the surcharge over twice every peg is $2\lceil k/2\rceil+2t$. Each longer rim contributes at least two before rounding, and paying two separately suffices. The short rims can share the rounding. In particular **two pentagons in 24 turns force all four extra appearances beyond the rim letters to be hub turns**. Each rim peg occurs exactly twice.

### Why extra turns are necessary

Every peg must occur since it can catch with a partner. Every peg must balance since it releases alone. Thus each occurs at least twice, and any rim outside $T$ already costs at least $2m_i$ extra.

Join the two appearances of each thin-rim peg by a chord in the circular order of the word. Circular rotation conjugates every projected word, preserving release. Two such pegs catch exactly when their chords cross, by the four-letter test. For a thin peg to catch with the hub, the signed hub total between its appearances must be nonzero. Indeed the two intervening hub powers must survive after all other pegs disappear.

**One rim needs at least $d_i$ occupied gaps.** Look just at its own endpoints. For any chord, its two neighbors each have one endpoint on each side. The $n_i-3$ other chords form a connected path of crossings. They must all lie on one side. So the shorter arc contains just two endpoints of other chords. Each such arc covers three consecutive gaps. No gap can be on three short arcs. Their three starting endpoints would be consecutive, forcing three pairwise crossings, a triangle in the rim. Each hub turn can therefore serve at most two short arcs. At least $d_i$ distinct gaps between consecutive endpoints of this rim need a hub turn.

**Sharing across rims saves at most two gaps per join.** All endpoints of one rim lie in a single gap of each other thin rim. Indeed a chord disjoint from the other rim cannot split that connected crossing family between its sides. Its endpoints then lie in one gap, and crossing propagates that gap to the whole first rim.

Ignore everything except thin endpoints and hub turns, treating turns as marks. Cut the circle and choose a rim whose linear span from first to last endpoint is shortest. It has no other rim endpoints inside. Otherwise the entire intervening rim lies inside, contradicting minimality. There are at least $d_i-1$ marks strictly inside that span, allowing one outside gap. Collapse the span to a single mark. The remaining rims keep all their occupied gaps since the span lay in one gap of each. This saves at least $d_i-2$ marks. The last rim needs at least $d_i$. Hence at least

$$
2+\sum_{i\in T}(d_i-2)
$$

hub turns are required, also true for $T$ empty by balance and participation. Round up to an even number. This proves the lower bound.

### Wind all thin rims together

Make exactly that rounded number of hub turns, first half positive and second half negative. If there are no thin rims start with hH. Otherwise reserve the first turn and any rounding turn as the opening, the last turn as the close. Give each thin rim a successive block of $d_i-2$ of the intervening turns.

Nest the rims. On each rim select $d_i$ gaps in circular order. Cut at its first selected gap. Put its own block of turns one per intermediate selected gap. In the last selected gap put the entire next rim, continuing down to the closing turn. Thus the first gap sees all earlier turns and the last gap sees all later turns. The signed totals at the selected gaps, in order, are a strictly positive prefix sum, the individual middle signs and a strictly negative suffix sum. All are nonzero. The signs change only once.

To make a rim, number its pegs modulo $n$. Write the consecutive blocks $i^+,(i-1)^-$ for $i=0,\ldots,n-1$. They give exactly the cycle of crossings. The gap *within* block $i$ meets the short arcs of $i-1$ and $i$. Select the odd blocks and, if $n$ is odd, also the last block. This covers every short arc once except that one arc is covered twice for odd $n$. Those two selected gaps are consecutive among selected gaps. Choose where to cut the cyclic list of selected gaps so these two receive totals of the same sign. Such a consecutive pair exists since $d_i\ge3$ and the signs change only once. Every short arc now has nonzero signed hub total.

This gives every required catch on thin rims. Removing the hub and keeping any independent set leaves only noncrossing opposite pairs, which erase from the inside out. Keeping the hub alone clears by balance.

### Add each remaining rim around a single hub turn

Choose a cheapest rim peg $v$. Number the rest along the remaining path $1,\ldots,m$. Make two lists from that order. In $A$ swap adjacent positions $(2,3),(4,5),\ldots$. In $B$ swap $(1,2),(3,4),\ldots$. Thus precisely consecutive labels change relative order.

Insert $v$ immediately after 1 in $A$ and at the very front of $B$. This adds just the reversal between $v$ and 1. Finally replace $m$ in $A$ by $v\,m\,v^{-1}$. Replace one positive hub turn h in the existing winding by

$$
A\,h\,B^{-1}.
$$

With the hub present, each new peg catches with it because its net count in $A$ is one. Without the hub the two lists test order disagreement. The last replacement also catches $v$ with $m$, since $A$ on those two pegs reads $v^2m v^{-1}$ while $B$ reads $vm$. On any independent subset the replacement simplifies back to the old projected $m$ and the two projected lists agree. Thus the whole inserted block disappears without disturbing other rims. Every previously required pair still catches by projection. The added rim costs exactly twice every peg plus twice $v$. This finishes the construction.

## Two scans of the survivors

Here is a second physical realization of the **same rule**. Give a player a list of the surviving pegs once each in any order. Use separate cords, each on its own set of posts. Read the list twice in the same direction. Each label gives a fixed winding on each cord per pass. All cords must release precisely on the independent sets. Unlike the first puzzle, the input determines which trips to take. The posts of the readers always remain in place.

For a hexagon and center, **three cords need 30 turns, four cords need only 28** on the full list. Try the four-cord version. Use three local posts X,Y,Z per cord. The first scan makes the clockwise trips below. Each blank does nothing. On the second scan do each label's trips backwards, keeping the label order.

~~~text
            h   a   b   c   d   e   f
Cord 1      X   Y   ZZ              Z
Cord 2              X   Y
Cord 3      X           Z   Y   ZZ
Cord 4                          X   Y
~~~

To try a single cord at a time, test the same list on each row. The full list catches. Try just b, d and f. All four should clear. Adding c should catch.

**Two scans theorem.** For any finite neighbor graph, the minimum number of free-group cords is the least number of complete multipartite subgraphs covering its edges. A subgraph may omit vertices. For our rims the sharp bounds are

| Objective | Optimum |
|---|---:|
| Fewest cords | $\sum_i\lceil n_i/2\rceil$ |
| Fewest total turns, any number of cords | $2\sum_i(2n_i+\lceil n_i/3\rceil)$ |
| Fewest total turns using the fewest cords | $2\sum_i(2n_i+\lfloor n_i/2\rfloor)$ |

In fact, put $N=\sum_i n_i$. At **every** feasible cord budget $b$ the fewest turns are

$$
\boxed{4N + 2\max\left(\sum_i \lceil n_i/3\rceil,\, N-b\right).}
$$

Each additional cord saves exactly two turns until savings stop.

Prices here count individual turns across all cords on a full list. The bounds allow arbitrary fixed words per letter and constants between and outside scans, charged by length.

**Why direction matters.** By the [opposite scan rectangle](../words/opposite.md#why-the-rectangle-is-mandatory), even an arbitrary group cannot use opposite directions. Empty, a and b must clear, forcing ab to clear even for neighbors. This uses only promised lists. For the same direction move constants to the right by conjugation. The empty success eliminates the final constant and each singleton success forces the second image to invert the first. A pair catches exactly when those two first images fail to commute.

On each cord omit identities. [Commutation of nonidentity elements in a free group is transitive](https://web.stevens.edu/algebraic/alexeim/Teaching/Group%20Theory%20627/Sections/book/ALLBOOK.pdf#page=28). Therefore one cord detects all edges between distinct commuting classes, a complete multipartite graph. Conversely use a distinct post per class, assigning distinct powers of two as turn counts within a class. A cord clears exactly when its first product equals the product in reversed label order. With two or more classes present, the first and last maximal runs cannot agree. Either their posts differ or they use disjoint nonempty sets of powers of two on the same post. This proves sufficiency in any input order. Repeats break the promise. Even in arbitrary groups every palindrome such as aba would clear.

**Counting cords.** Ignore the hub in each multipartite graph. If any rim edge is covered, the active rim vertices belong to one rim. Its triangle-free and square-free cycle allows only a single edge or a two-edge star as a complete multipartite subgraph. Thus rim $i$ needs at least $d_i$ cords.

**Counting turns.** Work in half the total price. An active letter needs at least one trip in each pass. More precisely the shortest cyclically reduced length of its normalized first image is a lower bound in *each* pass by conjugation and inversion. A single edge costs at least two in rim letters. A two-edge star should cost four, one for its center and three for its leaves. There is one possible discount to check.

If both leaves have cyclically reduced length one, their commuting nontrivial images are equal or inverse, by cyclicity of the centralizer. In the equal case list leaf, center, other leaf. In the inverse case list the two leaves then the center. This cord clears. If neither incident edge were covered again, all other cords would also clear on this triple by pairwise commutation. Hence every discounted star needs a duplicated edge. With $e$ edge occurrences beyond the distinct rim edges, at most $2e$ stars can claim this discount, since an edge occurring $j\ge2$ times has $j\le2(j-1)$. The cost in rim letters on edge-bearing cords is therefore at least $2\sum_i n_i$ even with discounts.

Each such cord containing the hub costs at least one more and can cover at most three spokes in its own rim. A cord with no rim edge can be charged at least one per spoke it covers by its active rim letters. This proves the additional $\sum_i\lceil n_i/3\rceil$ bound.

There is a second bound when cords are scarce. Suppose there are $r$ stars and $s$ single-edge cords. Then $2r+s=N+e$. At least $r-e$ further units of half price are needed for hub coverage. To see this, count one obligation for each star, asking how its center's spoke is covered.

* A star carrying the hub pays its own unit.
* For a star without the hub, if an incident edge at its center occurs on a hub-bearing cord, mark that edge on the star. At most $j-1$ marks fall on an edge with $j$ occurrences since a hub-bearing occurrence remains unmarked.
* The remaining centers need a spoke on a cord with no rim edge. Charge one unit per distinct such center there. For repeated copies of that star mark one fixed incident edge on each copy except the one charged. These edges have no hub-bearing occurrence, so receive no marks from the preceding step. Each marked edge still has an unmarked occurrence.

At most $e$ obligations receive marks. This accounting concerns only the added hub or spoke costs. The earlier discount calculation for rim letters still applies independently. Thus the extra cost is at least $r-e=N-(r+s)\ge N-b$.

**Attainment.** Put $k$ star centers around a rim with cyclic spacings two or three, exactly $n-2k$ of them three. Any $\lceil n/3\rceil\le k\le\lfloor n/2\rfloor$ works. Give each star its own cord with the hub as an additional class. Use the first table row pattern, one turn for the hub, one for the center, one and two for its leaves. Put the remaining single edges on their own two-post cords. These diagrams cover all spokes and each rim edge exactly once as a rim edge. The half price is $5k+2(n-2k)=2n+k$ and the cord count is $n-k$. Start each rim at the largest $k$, using $d$ cords. Decrease any eligible $k$ by one for each extra cord until all reach their lower limits. This proves the full formula.

## Evidence and scope

[Demaine et al., Sections 3 and 4](https://erikdemaine.org/papers/PictureHanging_TOCS/paper.pdf#page=7) already give the free-group model and arbitrary monotone fall rules. Their [open questions](https://erikdemaine.org/papers/PictureHanging_TOCS/paper.pdf#page=15) include shortest realization. [Verhoeff, Section 7](https://arxiv.org/pdf/2605.27617#page=16) documents the overcrossing problem for actual wires. [One Necklace](weave_puzzle.md) uses interlacing for a different test of connectivity. The results here concern exact weighted prices for the shared hub, and the cord versus turn tradeoff in the [fixed scan model](../words/run_marker.md#what-counts-as-one-pass) restricted to duplicate-free lists. No historical priority or Lean verification is claimed.

~~~text
python -B lab/hand_thread.py --check
python -B lab/hand_thread.py 5 5 --check
python -B lab/hand_thread.py 5 5 --prices 9 1 1 1 1 1 1 1 1 1 1 --check
python -B -m unittest lab.test_hand_thread
~~~

The [solver](../../lab/hand_thread.py) accepts integer prices starting with the hub, then the rim pegs in order. The optional exhaustive audit stops at 18 pegs. For a two-scan kit call **readers((6,), budget=4)**. The [tests](../../lab/test_hand_thread.py) rule out all 10,395 pairings of 12 turns up to renaming and sign for the pentagon by direct erasure. They check all 64 and 2,048 survivor sets of the printed solutions and include three-rim trials. They also check every ordered list without duplicates on six and seven pegs and all cord budgets from 17 through 24 on four rims. As a failure case append acACfcaCAF to the two-rim answer. This is a commutator of acAC with f. It changes no pair test but wrongly traps a, c and f together.
