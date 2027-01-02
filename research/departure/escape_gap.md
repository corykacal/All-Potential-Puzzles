# Exactly six hidden sliders can trace every diagonal

**The dense-pause bound is sharp.** Pin one slider at any $t\in[0,1/2]$. Two visible sliders report $x,y$ directly. With six more interval sliders, one fixed list of 23 closed pair tests gives the following behavior.

* Every legal pose has $0\le x\le1/2$ and $y=x+t$.
* A continuous play at this setting moves from $x=0$ to $x=1/2$ monotonically and visits the whole segment. Reverse it to reset.
* With the dimensions below the sum of the variations of **all** moving coordinates is at most five. The play can run at bounded speed. For any $\epsilon>0$, rescaling the hidden strokes makes the bill at most $1+\epsilon$.

The [pause theorem](slider_pause.md#six-hidden-sliders-are-necessary) rules out five hidden sliders even allowing unbounded travel and reversals. The [registered traversal obstruction](slider_menu.md#countability-theorem) rules out the clock $x(s)=s/2$ for a full menu at any finite slider count. Here the player stops visible progress at a countable dense set of readings. These stops have a finite total duration.

The [curve extension](#a-compact-family-of-curves-with-the-same-six-hidden-sliders) handles a compact menu with any finite number of visible coordinates when each coordinate is nowhere locally constant along each curve. With [six hidden sliders per output](#allowing-arbitrary-coordinate-pauses) a single device can trace all curves of bounded length up to a fixed limit, including arbitrary flat intervals.

## The mechanism

Two hidden sliders $D_1,D_2$ each normally record the setting and the current position. During a pause one of them crosses a gap in its code. The other still carries both readings. The four remaining hidden sliders are lower and upper bounds $L_i,H_i$ for $i=1,2$. They open and close around those gap crossings.

It is important to check unintended combinations. Testing all the allowed pairs from a set of poses can in general admit many more poses. A slider crossing a gap can even pass directly through valid codes belonging to other settings. To prevent false readings, the two sets of pause locations will be disjoint **in each visible coordinate separately, across all settings**.

### Settings and pause locations

Choose an infinite bit sequence $b=(b_1,b_2,\ldots)$ encoding the actual pinned value
$$
t=t(b)=\sum_{j\ge1} b_j 2^{-j-1}.
$$
Include both expansions when available. Define
$$
o(b)=\sum_{j\ge1} b_{2j-1}4^{-j},\qquad
e(b)=\tfrac12\sum_{j\ge1} b_{2j}4^{-j},\qquad t=o+e.
$$
The common rest value for the four bounds is
$$
s(b)=\tfrac13+\sum_{j\ge1} b_j4^{-j}.
$$
Its image $K$ is a Cantor set in $[1/3,2/3]$. It identifies $b$ uniquely, and ordering these values orders $t$ nondecreasingly.

For $i=1,2$ take the address
$$
r_i(b,x)=(1+x-i/7+o(b))/2 .
$$
It is strictly between zero and one. Pause for slider $i$ precisely when $r_i$ is dyadic. Call the corresponding sets of all $x$ and all $y$ values, across all $b$, $X_i$ and $Y_i$. Write $\mathbb D$ for the dyadic rationals and $C$ for the set of sums $\sum_{j\ge1}a_j4^{-j}$ with digits zero or one. Then
$$
X_i\subset i/7+\mathbb D-C,\qquad Y_i\subset i/7+\mathbb D+C/2 .
$$

**Separation.** We have $X_1\cap X_2=Y_1\cap Y_2=\varnothing$, and no pause is at $x=0,1/2$. Indeed either intersection implies $1/7$ or $2/7$ is dyadic plus an element of $C-C$. After multiplication by any sufficiently large power of four, such a number has distance at most $1/3$ from an integer, by the tail with digits $-1,0,1$. The orbit of either seventh visits $4/7$ modulo one infinitely often, a contradiction. The same argument excludes dyadic endpoints in the $X_i$ sets. For each $b$ both sets of pause locations are dense along the segment, since the addresses increase linearly.

### The two recorded positions

For each binary expansion $a$ of $r_i$, use the following scalar code
$$
D_i(b,a)=\sum_{j\ge1}\big(2a_j4^{-(2j-1)}+2b_j4^{-2j}\big).
$$
In base four the digits are twice the interleaved bits of the address and the setting, starting with the address. This is injective in the two sequences. For fixed $b$ it orders addresses, with the expansion ending in ones coming first at a dyadic. A code occurring at rest identifies its own $b,x,y$.

Let the **reference poses** include all these resting poses with the displayed pin and readings and $L_i=H_i=s(b)$. At a dyadic address take both resting poses and include the following five straight moves, one coordinate at a time. For $r_i$ with reduced denominator $2^n$ put
$$
s_n=\tfrac13+\sum_{j=1}^n b_j4^{-j},\qquad g_n=\tfrac12\,4^{-n}.
$$

1. Lower $L_i$ to $s_n-g_n$.
2. Raise $H_i$ to $s_n+g_n$.
3. Increase $D_i$ from the code ending in address ones to the code ending in address zeros.
4. Return $H_i$ to $s(b)$.
5. Return $L_i$ to $s(b)$.

Keep every other coordinate fixed. In particular the visible sliders do not move here. Both opened values are outside $K$ since, after subtracting $1/3$ and scaling by $4^n$, their fractional part is $1/2$ and a Cantor tail is at most $1/3$. They strictly bracket the rest value. All six hidden sliders stay in $[0,1]$.

**Compactness.** The resting set is compact by using bit sequences in the compact product topology, imposing the continuous equalities for $r_i$ and projecting. At any fixed depth $n$ there are finitely many dyadics to consider. Their two expansions are fixed and the other address is never dyadic at the same pose, so the corresponding motion segments form compact sets as the remaining parameters vary. If $n$ tends to infinity, the four bound excursions tend uniformly to zero and the codes agree in their first $n-1$ pairs of digits. Thus every such limit is at rest. The entire reference set is compact.

### The 23 fixed tests

For each pair below take the projection of the reference set onto those two coordinates as the **whole** allowed relation. Each is closed. In addition to the indicated intervals these are all the constraints.

| Pair | Number |
|---|---:|
| Each $D_i$ with each of $x,y,L_i,H_i$ | 8 |
| Each $L_i,H_i$ with each of $x,y,t$ | 12 |
| $L_1$ with $H_2$ and $L_2$ with $H_1$ | 2 |
| $D_1$ with $D_2$ | 1 |

There is no test involving all of $x,y,t$ and no direct $x,y$ test.

## Why false joins cannot change the readings

Take **any** pose passing the tests. The witnesses for different tests may be entirely different reference poses. For each $i$ call that side exceptional if any of the following holds.

* One of its bounds is outside $K$.
* $D_i$ is not a resting code of this side.
* $D_i$ is a resting code of this side whose decoded address is dyadic.

If side $i$ is exceptional, $x\in X_i$ and $y\in Y_i$. In the first case any witness involving that bound must occur during an $i$ pause. In the second case the same holds for the data slider. In the third case every witness with that data value is either showing its own decoded pause reading, or crossing that code during another $i$ pause. In particular the two visible tests need not share a witness.

On a nonexceptional side, both bounds must equal the rest value $s(b)$ of its decoded code. Indeed, whenever $D_i$ travels through a code in the interior of a gap, **both** of its bounds are outside $K$. While either bound moves, $D_i$ is a dyadic endpoint. Thus each of the tests of this nondyadic code with an in-$K$ bound forces the claimed equality. The pin must now equal $t(b)$. A witness to the lower bound and pin has a rest value at least that lower bound, so its pin is at least $t(b)$. A witness to the upper bound gives the reverse inequality. This also works at a pin having two bit expansions.

Finally if the decoded readings of a nonexceptional side are $\xi_i,\upsilon_i$, its two visible tests imply
$$
x\in\{\xi_i\}\cup X_i,\qquad y\in\{\upsilon_i\}\cup Y_i .
$$
The only alternative to its own readings is an $i$ pause.

Both sides cannot be exceptional by separation. If exactly one is exceptional, the opposite side therefore forces **both** readings to be its own at the actual pin. If neither is exceptional, the two cross comparisons force identical rest values since $L_1\le H_2$ and $L_2\le H_1$ in all reference poses. Hence both codes decode to the very same bit sequence, even at dyadic pins.

Now use the $D_1,D_2$ test. A reference witness at rest gives the same reading to both. During a pause the unchanged side determines the witness's setting bits. For **those same bits**, the intervening gap of the moving side contains no resting code in its interior, because its two endpoints are consecutive expansions in address order. Neither endpoint is a nonexceptional code. So the two codes necessarily report the same visible pair. Separation in each coordinate again forces the actual readings to equal that pair. This proves soundness of the pair tests on the entire configuration space.

## Continuous traversal at finite cost

Fix one expansion of the desired pin. Replace each pause position of depth $n$ by a time interval of length $4^{-n}$, in increasing order of $x$. Concretely its left end is $x$ plus the sum of all earlier inserted lengths, and its right end adds its own length. Elsewhere use the continuous nondecreasing inverse that collapses each inserted interval to its position. Such an inverse exists since the original length between any two positions is retained and all jumps are filled. There are at most $2^{n-1}$ dyadics of reduced denominator $2^n$ per side. Thus total inserted time is at most one.

Follow the five moves during each pause and use the unique resting code elsewhere, taking the appropriate one-sided limits at endpoints. The binary digits of a nondyadic address vary continuously in the product topology. At a dyadic the limits from below and above are exactly the two expansions used for the moves. Excursions of unbounded depth shrink uniformly, so the path is continuous even at accumulation points. Rescale the total time to one.

Both data positions are nondecreasing and contribute at most one apiece. The two bounds of one side together travel $2\cdot4^{-n}$ per pause, hence at most one in total. These estimates apply to arbitrary finite partitions by summing the variations on the disjoint pause intervals and noting that the four bounds are constant elsewhere. The visible travel is one. The ordinary parametrization by arc length therefore gives a Lipschitz play. Linear rescaling of just the six hidden coordinates and their pair tests can shrink their total contribution arbitrarily. This uses exact geometry, with no uniform clearance implied.

### Zero hidden travel is a different limit

Fix any such device on compact intervals with closed tests. Write $J(t)$ for the infimum of hidden travel among plays covering the segment at offset $t$, allowing arbitrary reversals. The zero set of $J$ is **closed and countable**. On every compact set of offsets avoiding it there is a uniform positive lower bound on hidden travel.

In fact, if $t_j\to t$ and $J(t_j)\to0$, choose corresponding plays of hidden travel tending to zero. Pass to a subsequence on which the hidden starting positions converge to a single tuple. The entire hidden motion then converges uniformly to that tuple. At every $x$ take a pose of each play with exactly that reading. Closedness gives the legal pose at $(x,x+t)$ with the same fixed hidden tuple for all $x$. This gives a registered traversal, so the countability obstruction applies. This argument proves closedness and the claimed uniform lower bound as well. Thus, over all devices realizing every offset, the infimum of the worst-case total travel is one, but no device attains it.

## A falsifiable missing test

Delete only the $D_1,D_2$ relation. Take $t=1/8$ with bits $01000\ldots$, all four bounds at $19/48$, and put
$$
x=2/7,\qquad y=15/56.
$$
Give $D_1$ the regular code at $x=2/7$ and $D_2$ the regular code at $x=1/7$, both for that setting. Their addresses are respectively $4/7$ and $3/7$. All tests pass except the deleted one, despite $y<x$.

Indeed the only two missing witnesses at the original setting are as follows. For $D_1$ with $y$, take the pause with address $1/2$ at $t=3/16$ with bits $011000\ldots$ and $x=9/112$. For $D_2$ with $x$, take the pause with address $1/2$ at $t=0$, $x=2/7$. In each case the indicated data value is strictly inside the moving interval by lexicographic comparison of the interleaved digits. For the first, $4/7$ has repeating bits $100$, putting its code below the right endpoint at the third setting bit. For the second, $3/7$ has repeating bits $011$, putting its code above the left endpoint at the second setting bit.

## A compact family of curves with the same six hidden sliders

Let a continuous map $\Gamma(b,r)\in[0,1]^p$ be given on bit sequences times $[0,1]$. Suppose each output coordinate is nonconstant on every nonempty open time interval for each fixed $b$. Use the single Cantor pin $s(b)$ above to select $b$, or use the full interval pin $t(b)$ if identical pins specify identical curves. There are $6p+11$ closed pair tests on six hidden sliders, the pin and the $p$ visible coordinates with the following properties.

* At each setting the legal visible set is exactly the image of the selected curve.
* One continuous play traces that curve in order, with extra pauses. Its hidden travel is at most four.

For example, a single nine-slider device can trace every graph $y=f(x)$ in a compact family of continuous nowhere locally constant functions. Use a continuous surjection from bit sequences onto the family in the uniform norm by the [Hausdorff–Alexandroff theorem](https://math.osu.edu/sites/default/files/2023-06/what_is_a_cantor_space_0.pdf#page=7), then include $x$ as the first visible coordinate. This is a statement for a fixed compact family, with a choice of pin for each member.

**Choosing the cuts.** Build two binary subdivisions of curve time. At every node choose a cut depending continuously on $b$ in the open middle third of its parent interval. Process the two trees together in level order. For each visible coordinate require the compact image of the new cut in that coordinate to have empty interior and avoid the images of all earlier cuts in that same coordinate.

Here is why a continuous cut with these properties exists. In the space of continuous real functions on the bit sequences with the uniform metric, the middle-third requirement is a nonempty open condition. For each output coordinate, avoiding a fixed closed nowhere dense subset of its range is an open dense condition on such functions. Openness follows from compactness. For density, near any candidate time at any setting one can find a time avoiding that closed set, since the image of every short interval contains a nondegenerate interval. The same choice works in a small neighborhood of the setting by continuity. Use a finite cover and refine to disjoint clopen cylinders, choosing the time separately on each. This gives a continuous approximation as close as desired. Apply this to all previous cut images, and also to each rational singleton for each coordinate. The Baire category theorem gives one cut avoiding them all. Each coordinate image is then compact with no rational points, hence nowhere dense. This completes the induction.

For each tree take a binary address by following left and right children. The mesh tends uniformly to zero, so a setting and an address determine a time continuously. Exactly the cuts have two addresses, consecutive in lexicographic order. No time at any setting can be a cut of both trees. Use the same interleaved codes and five moves, with $n$ the first differing digit of the two addresses. Use each visible coordinate wherever $x$ or $y$ was tested with a hidden slider. The proof above uses only disjoint cut images per output, the order of addresses and the setting identified by a resting code. It therefore proves the two properties, including for curves with self-intersections. The compactness proof uses the continuity of the cuts at each finite level and the uniformly shrinking mesh. The construction is existential for this generality. The diagonal formulas require no selection by category.

For every $p\ge2$ six hidden sliders remain optimal in the worst case. Take the diagonal family and make each additional visible coordinate a copy of $x$. Any device realizing these exact readings would, by identifying all copies of $x$, give a device for the original two outputs with the same hidden count. Substitution in unary and binary tests never increases their arity.

## Allowing arbitrary coordinate pauses

For **every** continuous $\Gamma$ as above, even with coordinates that stay constant on arbitrary intervals, $6p$ hidden sliders suffice with the same two conclusions and hidden travel at most $4p$. Use one six-slider group per output and share the pin. Take all pair projections of the joint reference poses. In particular this gives one fixed device tracing every 1-Lipschitz path in a unit square, with twelve hidden sliders and a Cantor pin. That family is compact in the uniform norm by Arzelà–Ascoli. The bound here is an upper bound.

**Local clocks.** For coordinate $j$ let $(\xi_n)_{n\ge1}$ enumerate the rationals of the time interval, including zero. Define
$$
A_j(b,r)=\sum_{n\ge1}2^{-n}
  \operatorname{osc}_{[\min(\xi_n,r),r]}\Gamma_j(b,\cdot)
$$
using maximum minus minimum. This is continuous by uniform convergence and nondecreasing in $r$. It is unchanged over an interval exactly when the coordinate is constant there. Indeed any nonconstant interval has a rational interior point followed by a different reading, forcing an increase in the corresponding summand.

Where $A_j(b,1)>0$, normalize by dividing by that number to get a local clock $q_j(b,r)$ onto $[0,1]$. Each clock value represents a closed interval of original times, possibly a point, on which the output is constant. On any compact block of these settings the induced output as a function of setting and local time is continuous by the compact quotient property of $(b,r)\mapsto(b,q_j(b,r))$. It is nowhere locally constant in local time since any constant interval would pull back to an interval on which the clock could not advance.

**Codes at constant settings.** Split this open set of active settings into disjoint clopen cylinders by taking the shortest bit prefix whose cylinder is wholly active. On each block of prefix length $\ell$, start each data code with the $\ell$ prefix bits as digits zero or two in base four, then interleave the address in a local clock tree with the remaining setting bits as before. Use bound excursions indexed by $\ell+n$ for cuts at depth $n$. For inactive settings simply use all setting bits as digits zero or two, bounds at rest and no cuts. This permanent code represents the whole time interval. No moving gap of another block can contain it since each gap stays inside its own prefix interval. At limits from active blocks toward an inactive setting the prefix lengths tend to infinity, forcing convergence of the codes and vanishing bound excursions.

**Scheduling the cuts.** Enumerate all nodes of both trees of every active block of every group, parents before children. Apply the preceding selection argument on each block in local time, separating cut **readings** from all earlier cut readings for that same output. Also impose the following conditions.

* The new cut has a singleton inverse in original time. For every rational pair $u<v$ forbid the cut from equalling both $q_j(b,u)$ and $q_j(b,v)$ at any $b$ on the block. These countably many avoidances are open dense separately. The bad set in setting times local time for each pair is compact and excludes at most one value per setting, so the same clopen approximation works.
* Avoid each previously scheduled original cut time from any group wherever the blocks overlap. Such a time is continuous in the setting by compactness and uniqueness of the inverse. Its image under the new local clock excludes just one value per setting on a clopen intersection, again an open dense avoidance.

Thus the countable conditions are compatible by Baire. Follow original time with inserted pauses at these singletons. At each pause exactly one side of one group moves. Other groups have unique resting codes there. The earlier continuity and travel estimates apply group by group. The joint reference set is compact. On a fixed active block each finite-depth cut depends continuously on the setting and its two addresses are fixed. Resting addresses satisfy a closed time condition by continuity of the local clock and of address decoding. At unbounded depth the motion shrinks to rest, and the prefix argument handles inactive limits.

**Synchronizing the outputs.** Within each group the two-side proof gives at least one nonexceptional code and forces its reading. Here a permanent code counts as nondyadic and directly forces its constant output. Across all selected sides the lower and upper bound comparisons force identical $s(b)$, hence identical settings. Each selected code specifies an interval of possible original times. Any two such intervals meet by the test on their data pair. In its reference witness at least one of those codes is stationary, fixing the setting. At that setting the other selected code cannot lie in or at the ends of a moving gap. Thus the witness supplies a time in both intervals. Pairwise intersecting closed intervals have common intersection, so all the reported outputs occur together. This last argument uses an ordered time domain and makes no claim for arbitrary parameter spaces of higher dimension.

### One device for all curves of length at most one

Use the compact family of all paths $[0,1]\to[0,1]^p$ that are 1-Lipschitz in the sum norm. Every continuous path of total coordinate variation at most one occurs up to pauses and increasing changes of speed, by parametrizing by arc length and waiting out the remaining time. Constant paths are included. Thus one fixed device with $6p$ hidden sliders serves the entire menu. Each path has a pin at which the legal visible set is precisely its image, and there is a play preserving its order, including any retracing. This does not require every play at that pin to follow the same order.

For $p\ge2$ the infimum over finite devices of the worst total travel needed for this menu is one and is unattained. Fix one pin per requested path before taking the infimum of travel over plays. To approach one rescale hidden strokes as before. For the converse include just the unit-length diagonals with remaining outputs fixed at zero. Zero hidden infimum for all these pins would contradict the registered traversal obstruction. Indeed one can take a limit of plays separately at each fixed pin as in the countability argument above.

## Ideal physical realization and checks

The [closed planar test](../universal/smooth_dial.md#a-smooth-test-for-a-closed-planar-set) realizes each closed pair relation by a moving tip and a moving profiled patch. Choose distinct nonparallel horizontal guide directions for the sliders. The relative displacement for a pair is an invertible linear image of its two readings. Test the compact image on a large enough patch, scaling the local field as needed. Such relative translations allow all the tests with one connected body per slider.

For example, place one pair station per column at $(100j,0)$ in plan, using local patches within radius ten, with backs at heights $\pm8$. Give each body an additional private column. At a station take the upper body's post upward from its back and the lower body's post downward. For body number $i$ route those posts to heights $\pm(40+40i)$ of their respective signs. At those heights run branches to $y=40$ and connect along $y=40$ to its own private column, returning there to $y=0$ to join a vertical trunk. Use thin rods of radius at most one with overlaps into the backs. Different bodies' horizontal routes are in separate layers. Vertical posts and trunks are at $y=0$, with branches there only in their own columns and on their own side. Unit guide travel preserves the separations. This is a construction with ideal translation guides and touching allowed. The many small surface features and dense pauses have no fabrication or human-play validation.

[Ghrist and LaValle](https://lavalle.pl/papers/GhrLav06.pdf#page=4) discuss coordination on graph tracks with pairwise collision regions. [Bacchus, Chen, van Beek and Walsh](https://cs.uwaterloo.ca/~vanbeek/Publications/BCvBW02.pdf) study hidden variables for binary encodings. Encoding the resting tuples alone cannot give this play, as the [single Cantor code example](slider_menu.md#what-happens-if-motion-is-ignored) illustrates. Here the additional task is maintaining soundness while allowing continuous travel through the gaps of a code. No historical priority or Lean verification is claimed.

Run `python -B lab/test_escape_gap.py`. The [finite checker](../../lab/test_escape_gap.py) uses 16 setting sequences, including both expansions of interior dyadic pins on its grid, with jumps through depth four and five extra sampled $x$ values per sequence. It retains each of the five straight moves per sampled jump. In the data-coordinate columns the exact order is sufficient and the checker verifies that finite prefixes distinguish all sampled codes. It subdivides at all endpoints and includes each open cell, then independently joins the 23 binary tables. The 69,945 resulting representative poses have exactly the original 173 visible triples. A negative test verifies the missing-relation example, including both borrowed witnesses. These are finite tests of soundness. The continuous and infinite-depth conclusions use the proofs above.
