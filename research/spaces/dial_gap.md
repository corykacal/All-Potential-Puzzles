# Two precision limits for physical dials

For a travel-limit dial, [parallel shafts](#fresh-circles-with-linear-dial-range) introduce a new disconnected circle of solutions per tick with **linear range and one fixed meter**. For a dial pinning a position, the main question is how costly it can be to move between selected puzzles.

A scalar dial can [sweep through every seat](../universal/dial_sweep.md). There is a much larger difference between ordinary continuity and controlled motion than infinite travel alone suggests.

* For a generic compact puzzle, **at every setting selecting it, all but countably many seats require infinite $p$-variation in every output coordinate for every finite $p$** just to leave. This holds even with pauses and reversals.
* For each direction of departure there is a total allowance of one, shared by all seats and all output coordinates. A coordinate with finite $p$-variation costs $1/p$ of that allowance. We can prescribe any finite split of the one unit, exactly in terms of critical exponents.
* A single preferred sweep can visit every puzzle in $n$ outputs with finite $p$-variation simultaneously for all $p>n$. The endpoint $p=n$ is impossible. We also give a sharp tradeoff between the regularity of preferred sweeps and the sensitivity of the whole puzzle to dial error.

For example, for a typical two-output puzzle, no seat at any of its settings allows departure with finite travel in **both** coordinates. A design can still provide one preferred path with finite $p$-variation for every $p>2$ through a selected seat. At that same setting every other seat is then inaccessible by any play with finite $p$-variation in even one coordinate, for any finite $p$.

## What is measured

Write $Q=[0,1]^n$ with the sup norm. A scalar dial $t$ has an exact set of allowed readings $A_t\subseteq Q$. A seat here means the visible pair $(t,x)$, $x\in A_t$. A play is a continuous history of such pairs. Hidden configurations and restrictions can be arbitrary for the lower bounds. Only actual plays need be considered. Leaving means changing this pair. The positive constructions use the [closed-set compiler](../universal/compact_dial.md#the-closed-set-compiler) with simultaneous guided translations, contact allowed, and unique continuous lifts. Reversing the history resets the device. Internal travel is uncharged.

Generic means outside a countable union of nowhere dense sets in the Hausdorff space of nonempty compact subsets of $Q$. The exceptional sets can depend on the device. This is a category statement, with no claim about a random manufacture or a specific named puzzle.

For $p\ge1$ define $V_p(h)$ as the supremum over finite increasing time lists of
$$
\sum_j \|h(s_{j+1})-h(s_j)\|_\infty^p.
$$
Here $V_1$ is total variation. Finite $V_p$ allows arbitrarily many small reversals. Any $\alpha$-Hölder history on a bounded time interval has finite $V_{1/\alpha}$.

## A unit shared by all seats

At $(t,x)$ consider plays starting there whose dial takes values greater than $t$ arbitrarily soon. For each output coordinate $i$, let $b^+_t(x,i)$ be the supremum of $1/p$ over such plays with finite $V_p$ in that coordinate on some initial time interval of positive length. Use zero for the empty supremum. Define $b^-_t$ using smaller dial values. A different play may witness every term.

**Departure theorem.** For generic $K$, simultaneously at every setting $t$ with $A_t=K$,
$$
\sum_{x\in K}\sum_{i=1}^n b^+_t(x,i)\le1,\qquad
\sum_{x\in K}\sum_{i=1}^n b^-_t(x,i)\le1.
$$
Interpret the sums as suprema of finite subsums. In particular on each side at most $\lfloor p/n\rfloor$ distinct seats can depart with all coordinates of finite $p$-variation. No continuity of the map $t\mapsto A_t$ is required.

### Why a tuple of histories can be too small

Suppose $h_j$ are scalar functions on a common interval with finite $V_{p_j}$ and $\sum_j 1/p_j>1$. The closure of the joint range has zero volume in its ambient Euclidean space. Indeed take a finite set of joint values separated in the sense that every pair differs by more than $\eta^{1/p_j}$ in at least one coordinate $j$. Order them by times of occurrence. Each step spends more than $\eta$ in the sum of the variations. Thus at most $1+\sum_j V_{p_j}(h_j)/\eta$ points fit. A maximal such set covers the range and its closure by closed boxes of radii $\eta^{1/p_j}$. The total volume tends to zero. This proof also works for histories with jumps.

### Synchronizing different plays

Prove the right-hand departure claim, then reverse the dial. A violation supplies finitely many distinct seat-coordinate pairs and witnessing plays, with rational exponents $p_j$ still satisfying $\sum_j1/p_j>1$. This follows by slightly raising the exponents, since the outputs lie in a unit box. Use pairwise disjoint closed rational boxes around the distinct starting readings, taking relative interiors in $Q$. Two coordinates of the same starting reading share its box.

There is one rational dial value $u>t$ reached by every chosen play while it stays in its own box and its measured coordinate still has finite variation of the stated order. Indeed each play has an initial interval staying in its box and on that interval reaches some larger value. Restrict to the first passage to $u$.

Fix all this **countable data** except the starting setting, readings and plays. Take all starting settings admitting such witnesses. Select a countable subfamily of starts $a$ such that every possible start is at least one selected $a$. Take the minimum if present, otherwise a sequence tending to the infimum. For each selected $a$ choose one list of witnesses. For $s\in[a,u]$ read each play at its own first hitting time of dial value $s$. These times are increasing functions of $s$, even for plays that reverse. Each sampled coordinate still has finite $V_{p_j}$. By the preceding argument the closure $Z_a$ of the joint range has zero volume.

For every original start $t$, use an $a\le t$. Its sampled plays at $s=t$ give points of **the same puzzle** $A_t$ in the respective boxes, with the tuple of designated coordinates in $Z_a$. They need no longer be the original starting points. In particular coordinates from the same box may now come from different points.

### Excluding those tuples generically

For any fixed record and $a$, the family of compact sets admitting such a tuple is closed by compactness of the boxes and closedness of $Z_a$. It has empty interior. Approximate any target by finitely many points and perturb these points independently by arbitrarily small amounts in the cube. For any assignment of points to slots compatible with the disjoint boxes, the designated coordinates are distinct scalar variables. Indeed one point cannot be used in different boxes, and within one box the coordinate indices are distinct. The assignments with the resulting tuple in $Z_a$ have volume zero by taking a product with the unused coordinates. Finitely many assignments still have volume zero. Some perturbation avoids them all. Taking the countable union proves the theorem.

A generic compact set is perfect and totally disconnected. For completeness, sets with a point having no other point within $1/k$ form a closed nowhere dense family, using finite approximations with nearby partners. Also, the sets covered by finitely many pairwise disjoint open boxes of diameters below $1/k$ form an open dense family by finite approximation. Apply these observations for all $k$ and use completeness of the hyperspace.

Only countably many seats can have any positive term on either side. For any other seat, take a play starting there which changes the visible pair. At the end of its maximal initial constant portion there are arbitrarily close later times with a different dial value. Otherwise the continuous output would move inside a totally disconnected fiber. One departure direction must occur arbitrarily soon. Finite $V_p$ in even one coordinate of the play would witness a positive term, a contradiction. The same applies on arrival by time reversal.

## Prescribing the critical exponents

Fix $m$ preferred sweeps. Give each of their $d=mn$ scalar coordinates a nonnegative share $\lambda_j$, with $\sum_j\lambda_j=1$. We will build one fixed housing with the following properties.

1. For **every** nonempty compact $K$ and every ordered list of $m$ points of $K$, some setting has fiber exactly $K$ and the preferred sweeps hit precisely those points in order at that setting.
2. Every seat lies on some continuous sweep between common endpoints. The dial increases strictly and the fibers are Hausdorff continuous throughout the active interval.
3. Preferred coordinate $j$ is $\alpha$-Hölder for every $0<\alpha<\lambda_j$.

Consequently for generic $K$ and any $m$ distinct designated readings in it, at the corresponding setting the two sums in the departure theorem equal one. The displayed coordinates contribute **exactly** their assigned shares on each side, since they contribute at least that much by Hölder continuity. All other terms are zero. This assertion concerns suprema, without requiring attainment at the critical exponent.

### Separate the point digits and the puzzle digits

Take a Cantor subset of the middle dial interval $[1/4,3/4]$. At depth $l\ge0$ its $2^l$ equal closed intervals have length $2^{-l-1}/(l+1)$, retaining the two children at the endpoints. Thus a first disagreement at bit $l+1$ gives separation at least
$$
g_{l+1}=\frac{2^{-l-1}}{(l+1)(l+2)} .
$$

Reserve the bits in square positions for the compact-set code and all coordinates of zero share, distributing these bits cyclically among those streams. Allocate the remaining positions to positive shares in the order of the deadlines
$$
1/\lambda_j,\ 2/\lambda_j,\ 3/\lambda_j,\ldots
$$
merged across the coordinates, breaking ties by index. In $h$ allocations each receives at least $\lfloor h\lambda_j\rfloor$ bits since all deadlines at most $h$ fit. Read each scalar stream as the binary digits of one preferred coordinate. All binary expansions are allowed. Codes agreeing through level $l$ give values in coordinate $j$ within $2^{-\lfloor(l-\lfloor\sqrt l\rfloor)\lambda_j\rfloor}$ for positive share. Comparing with $g_{l+1}$ proves the claimed exponents on the Cantor set.

Use the compact-set stream for the [dyadic tree of permitted children](../universal/dial_sweep.md#coding-every-compact-set). At each node give its $2^n$ children one bit each in breadth-first order. A block of zeros allows all children. An auxiliary infinite address requests one child per level, taking the first allowed child when denied. The joint point map of code and address is continuous, since fixing finitely many digits fixes arbitrarily small cubes. Allow all such points **and** the $m$ preferred points. To realize $K$, allow exactly the children meeting $K$ at every node meeting it, and independently encode the desired preferred points. Nested compactness gives exactly $K$.

The witness space is the compact address space with $m$ isolated labels added. Interpolate each witness linearly across complementary gaps. Connect all witnesses to the origin at dial values 0 and $7/8$ by linear bridges. Take empty fibers beyond $7/8$. As in the [sweep proof](../universal/dial_sweep.md#bridges-across-the-gaps) this gives a jointly continuous point map on the active interval times the witness space. Its graph image is compact. The compiler uses this image, without adding a mechanical witness coordinate. Every fixed witness sweeps continuously. Linear interpolation preserves each Hölder estimate up to a constant. Within one gap this follows by scaling, and between gaps one joins the two end pieces and the segment between Cantor endpoints.

## The exact variation threshold

For one preferred sweep take equal shares $1/n$. The construction has finite $V_p$ in the whole output vector for every $p>n$. **No single play visiting a setting for every two-point set can have finite $V_n$**, even if the order of visits is unconstrained.

Write $h$ for the output history. Every pair of distinct points of $Q$ requires a time at one of the two points, and distinct pairs use different times. Among points with at most $b$ visits there can be at most $2b+1$ points, by counting all pairs in any finite subfamily. Thus almost every point is visited infinitely often.

On the other hand, for a continuous history of finite $V_n$, divide the time interval into equal closed pieces $J$ of mesh tending to zero. The sum of the $n$-dimensional volumes of $h(J)$ is at most
$$
\sum_J \operatorname{diam}_\infty(h(J))^n\le V_n(h),
$$
by ordering the endpoints of diameter-realizing pairs within each piece. At each level of subdivision count the images containing a given point. Their lower limit is at least the number of distinct preimages, since any finite choice of preimages eventually occupies separate pieces. Fatou's lemma contradicts infinite multiplicity almost everywhere.

For $m$ preferred sweeps required to hit every ordered list as in property 1, the joint critical exponent is $d=mn$. The upper bound uses equal shares. For the lower bound every tuple of $m$ points has infinitely many preimages under the joint preferred history, because infinitely many distinct compact sets contain the tuple. Apply the same volume argument in dimension $d$.

## How much dial precision does a regular sweep consume?

For a design satisfying property 1 let $\omega(\delta)$ be the maximum Hausdorff displacement of nonempty fibers for dial changes at most $\delta$, and $\rho(\delta)$ the corresponding maximum displacement of the joint preferred history in sup norm. Use suprema if necessary and assume these moduli tend to zero. For small $\delta$,
$$
c_n\,\omega(\delta)^{-n} + d\log_2(1/\rho(\delta))
\ \le\ \log_2(1/\delta)+O_d(1).
$$

Indeed put a grid with spacing $3\omega(\delta)$ in a small subcube. Its $M\ge c_n\omega(\delta)^{-n}$ points give $2^M$ subsets. In a second, separated subcube independently choose a grid of ordered preferred tuples with spacing $2\rho(\delta)$ in $d$ dimensions. Adjoin the tuple entries to each subset to form the requested compact set. Two requests with different subsets differ by more than $\omega(\delta)$ in Hausdorff distance. Distinct tuples differ by more than $\rho(\delta)$. Thus all requests require dial positions more than $\delta$ apart, proving the inequality.

For prescribed joint Hölder exponent $0<\alpha<1/d$, write $\beta=1-d\alpha$. The best possible order is
$$
\omega(\delta)\ \asymp\ \big(\beta\log_2(1/\delta)\big)^{-1/n}.
$$
The lower bound follows from the inequality with $\rho(\delta)\le C\delta^\alpha$. Constants in this order comparison can depend only on $n,m$ for sufficiently small $\delta$, with the onset allowed to depend on the Hölder constant and exponent.

For the matching upper bound replace the square-position schedule. In the first $l$ bits allocate
$$
N_l=\max\{0,\lfloor\beta l-3\log_2(l+1)\rfloor\}
$$
bits to the compact-set stream, cycling the remaining bits equally among the preferred coordinates. The sequence starts at zero and increments by zero or one. Indeed the expression before rounding is convex, is initially zero and has increments at most one, so once positive it is increasing. Eventually each preferred coordinate has at least $\alpha l+(3/d)\log_2(l+1)-1$ bits. The gap estimate yields the **exact** exponent $\alpha$. Reading $N_l$ compact bits fixes the tree through depth $k$ whenever $\sum_{i=1}^k 2^{ni}\le N_l$. Thus for common prefix length $l$ the compact witnesses differ by at most $C_n(\beta l)^{-1/n}$ for large $l$, and the preferred points by even less. A first disagreement at $l+1$ requires distance at least $g_{l+1}$, so $l$ is at least a constant times $\log_2(1/\delta)$ for sufficiently close distinct codes at distance at most $\delta$.

The estimate holds uniformly in the witnesses. For a subsegment of length $s$ in a short gap of length $u$, its interpolated displacement is at most $s/u$ times the endpoint estimate. The function $(\log_2(1/s))^{-1/n}/s$ increases as $s$ decreases near zero. This yields the same estimate for subsegments. The finitely many longer gaps have bounded slope. Joining at most three pieces proves the estimate everywhere, hence also for the Hausdorff modulus. In particular a joint preferred sweep Hölder for **every** $\alpha<1/d$ cannot have a fixed multiple of the bare logarithmic fiber modulus. The two guarantees compete for the same dial positions.

## Fresh circles with linear dial range

There is a separate precision question when a dial adjusts a **travel limit** instead of pinning a position. The [horizontal selector](axis_births.md#the-price-of-the-horizontal-dial) needs exponential separation within its slot rule to introduce fresh disconnected circles at successive levels. **The same births require only linear range in a different housing, with one travel reading, one unit of error tolerance and linear size.** The reading can be the horizontal axis after a rigid rotation.

**Theorem.** Given $m\ge1$ birth levels $b_i\in\{0,\ldots,T\}$, at tick $t=0,\ldots,T$ the space of successful timed translations has the homotopy type of one disjoint circle for each $b_i\le t$. The comparison is natural for all ticks. The only reading is total variation in height. The cap is
$$
L_t=6D+2t+1,\qquad D=T+2.
$$
Every perturbation of each cap by strictly less than one preserves the answers and their order. The connected-interior housing has integer-grid center geometry of height $O(T+1)$, built from $8m+2$ boxes. One fixed-orientation box of positive volume moves from the same start to the same finish, with contact, waiting and reversals permitted.

The gap of two units per strict change is optimal if the required open error interval has radius one. Overlapping cap intervals would demand two different homotopy types at one cap. Thus for one circle per level, linear range is optimal even before asking how to realize it.

### Parallel shafts and separate roofs

Number rows $i=0,\ldots,m-1$. Use left and right floor boxes with $x$ ranges $[0,3]$ and $[5,8]$, both over $0\le y\le4m-1$ and $-1\le z\le0$. Start at $(1,1,0)$ and finish at $(7,1,0)$. In the band $4i\le y\le4i+3$ put the following pieces.

* Left and right shafts use the same respective $x$ ranges, rising from zero to $H_i=3D+b_i$. In the left shaft at heights strictly between $D$ and $2D$ remove the central open unit square $1<x<2$, $4i+1<y<4i+2$. The square frame at these heights is four rectangular strips. The two end levels remain full squares.
* Join the shafts with a roof over $0\le x\le8$ at heights $H_i$ through $H_i+1$.

These boxes describe allowed centers. Expand each by the translating cube of half-width $1/8$. The [grid argument](../universal/universal_axes.md#a-sharp-cutoff-and-physical-examples) gives exactly the stated center region, since positive grid gaps are at least one. The connecting faces have positive area and there is no other overlap between bands above zero.

Every play must reach $x=4$, hence visit a roof. Two different roofs would require returning to the floor between them, costing at least $12D$, above all allowed caps. The chosen row is locally constant in the uniform topology. For example at a time with $x=4$ all sufficiently close plays are still strictly between the shafts in that band. A play using row $i$ needs at least $2H_i$. The cap admits this exactly for $b_i\le t$, including under the stated perturbations.

### Why the whole motion space has the claimed type

Fix an admitted row $i$. Clamp height on this component to $[0,H_i]$ by straight interpolation. This is legal and nonincreasing in variation, since the only excursions above $H_i$ are in its roof and the only excursions below zero are in a floor. Any trip into another shaft must return to the same floor before or after the visit to the chosen roof. Its height is at most
$$
\delta=(L-2H_i)/2 < T+1 < D
$$
for the actual cap $L$. Thus it stays below all gate slabs.

On the clamped paths use a continuous progress coordinate $s$. On the left take $s=z$, on the right $s=2H_i-z$, and across the chosen roof $s=H_i$. Its variation equals height variation. Indeed $z=H_i-|s-H_i|$ gives one inequality. For the other, insert into any sample a crossing of $H_i$ between successive progress values straddling it. Both legs then have identical absolute increments in the two coordinates. The path goes from progress 0 to $2H_i$, so total backward progress is at most $\delta$.

For clarity, the [one-meter straightening](../universal/universal_axes.md#straightening-a-path-with-reversals) can be used directly with this folded coordinate. Use seams
$$
0,\quad D,\quad 2D,\quad H_i,\quad 2H_i.
$$
In each seam interval let $f$ stay at its lower endpoint for length $T+1$ then rise linearly to its upper endpoint. Replace $s$ by $f(\max_{\text{so far}} s)$, interpolating linearly in progress at fixed $x,y$. The running maximum is at most $s+\delta$. Thus a point in an open band never leaves its closed band under the interpolation, and seam points stay fixed. In any other left shaft the running maximum is at most $T+1$ because the path must return to left-floor progress zero before crossing the selected roof. In any other right shaft it has already reached $2H_i$ at the right floor. Thus both kinds of excursions flatten to their floors. The variation bound follows by convexity in progress and the height fold. The formulas are continuous on paths and independent of the tick. On already nondecreasing progress paths the interpolation stays nondecreasing, so the map to the nondecreasing subspace and its inclusion give inverse homotopy equivalences.

Once progress is nondecreasing, no positive excursion into another shaft is possible, since a return to the same floor would be required. We now have ordinary planar sections along progress. At the five seams the sections are rectangles, respectively the left floor, two full squares, the chosen roof and the right floor. In the four open bands they are a square, the square frame, a square and a square. The [planar path comparison](../universal/universal_axes.md#exactly-what-the-planar-sections-retain) records one point per open band and joining paths at seams. Here the rule uses vertical lines in each band, so folding the right shaft back down has no effect. Every joining path factor contracts continuously to the chord between its endpoints. Only the frame contributes a circle. Conversely a chosen point on the frame gives a standard play of travel exactly $2H_i$. All these maps use the same times and sections for that row forever after its birth.

Replacing the single hole by $k_i$ disjoint open unit squares in a wider left rectangle gives arbitrary connected finite graph types, one per row. Use width $2\max_i k_i+1$ with unit strips separating holes and a common right shaft shifted clear. The frame with $k_i$ holes retracts to a graph of cycle rank $k_i$. Stacking several gate slabs separated by full rooms at gaps of at least $D$ gives products, taking a common larger baseline for the roof heights. This construction concerns new components that persist. It does not implement later mergers or improve the threshold recurrence under the original slot rule.

## Context and checks

[McClure's hyperspace entropy paper](https://marksmath.org/scholarship/papers/edim.pdf) studies packing and coverings of compact-set spaces. [Balka and Máthé](https://arxiv.org/abs/1204.1100) study Hausdorff gauges of generic compact sets. The proof here uses joint packing of a compact set with its selected points and a separate first-passage argument for many possible departures from one setting. The multiplicity argument extends the [one-coordinate travel obstruction](../universal/dial_sweep.md#finite-dial-travel-infinite-output-travel). The [line slider problem with hidden pauses](../departure/slider_pause.md) has a different question. Here pauses are allowed and the restriction concerns variation while changing the dial.

Run **python -B lab/test_dial_gap.py** for finite checks of the encoding, allocation schedules, critical multiplicity count, separated requests, roof prices and straightening at sampled progress values. The continuum arguments are written proofs. The universal position examples use ideal profiles with arbitrarily fine features. The fresh-circle example uses only grid boxes. Its tolerance concerns the meter reading on fixed geometry. No manufacturing tolerance, physical trial or priority claim is implied.
