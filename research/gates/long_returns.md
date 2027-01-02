# Two windows can postpone the first difference arbitrarily long

A player carries a pin across a thick wall through one of two openings. The wall also permits a return crossing, and another forward crossing, and so on. Can a finite list of short trials identify the minimum travel needed for *every* longer route?

**For each positive integer $N$ there are two designs whose minimum costs and entire sets of optimal plays agree for every reduced word of length below $2N+1$. At length $2N+1$ they disagree.** Both use one rectangular and one pentagonal window in the same two-dimensional control space. The window bounding boxes, the shortest distance between windows, the travel prices and the rail are identical.

The distinction comes from a small tilt. Lifting the pin costs extra on the way out and the way home. At a higher setting the pin has less sideways distance to cover **on every return**. Enough returns pay for the initial lift.

## A five-crossing challenge

Move a pin with coordinates $(q,x,y)$ in the box $[0,3]\times[0,4]\times[0,1]$. Start at $(0,0,0)$ and finish at $(3,0,0)$. In the open strip $1<q<2$, the tip must stay in one of the following closed windows. Exact contact is allowed. Use $D=1/5$.

* Window $A$ has $1/2\le x\le1$.
* Window $B$ has $3-D\min(y/s,1)\le x\le4$. Choose a bend at $s=1/2$ in the first wall and $s=3/4$ in the second.

Use a meter that adds the travel of **all three coordinates**, including movement during a crossing. Allow simultaneous moves, reversals and pauses. Count successful full crossings of the strip in order. The challenge is to travel through $B,A,B,A,B$ for a total cost at most $104/5$. Reset outside the next trial.

| Reduced route | Earlier bend | Later bend |
|---|---:|---:|
| $A$ | 4 | 4 |
| $B$ | 9 | 9 |
| $ABA$ | 11 | 11 |
| $BAB$ | 15 | 15 |
| $ABABA$ | 17 | 17 |
| $BABAB$ | $104/5$ | 21 |

**Solution.** On the first wall lift to $y=1/2$, use $x=14/5$ at $B$ and $x=1$ at $A$. Make each switch on the boundary of the strip. Keep the height until the final reset to zero. The rail uses 7 units, the lateral travel is $64/5$, and the lift plus reset costs 1. On the second wall the cheapest solution stays at height zero and misses the target by $1/5$.

This model describes an ideal point tip on three independent sliders. A surrounding frame must clear the wall, and physical pin radius, force, wear and reset effort are outside the calculation. It has no hardware trials.

## Computing every alternating price

More generally let $0\le y\le H$ and use the same left window. Let the right window be $1+g(y)\le x\le M$, where $g$ is positive, convex, continuous and nonincreasing, with $M>1+g(0)$. This gives a compact convex opening separated from $A$. Define

$$
C(r)=\min_{0\le y\le H}\{y+r g(y)\},\qquad C(0)=0.
$$

Follow the [return word convention](../travel/return_words.md#reduced-words-and-their-prices). Cancel an adjacent pair of traversals through the same window. The only reduced words are alternating and have odd length. For each number $r\ge1$ of visits to $B$ there are two possibilities.

| Start and end through | Length $n$ | Minimum travel |
|---|---:|---:|
| $B$ | $2r-1$ | $2r+3+2C(r)$ |
| $A$ | $2r+1$ | $2r+5+2C(r)$ |

The single traversal through $A$ costs 4.

**Proof.** On a finite-cost timed play, each full traversal spends at least one on the rail. Each traversal has a constant window name by connectedness, though the coordinates may move. Keep one sample per surviving traversal of the reduced word. Their order is unchanged by cancellation. Extra excursions cannot improve the lower bound. The rail costs at least $n+2$, and the variation in each handle is at least the sum of absolute changes between those samples, including both reset poses.

Let $Y$ be the maximum height of the entire play. Vertical travel is at least $2Y$. In the horizontal samples every $B$ is a strict peak at least $1+g(Y)$, every internal $A$ is a valley at most 1, and there are $r-1$ such valleys. Initial and terminal $A$ samples, if present, lie between zero and a peak. Horizontal travel is therefore at least

$$
2r(1+g(Y))-2(r-1)=2+2r g(Y).
$$

The total is at least $n+4+2C(r)$. To attain equality choose a minimizing height, use the two nearest horizontal positions there and switch on the strip boundaries. This establishes the formula without any hypothesis about how a player times the motions.

**Even unnamed counts determine all prices in this family.** The price of the first $B$ is greater than 4. Each $A$-first price with $r\ge1$ is two more than the $B$-first price for the same $r$. The next $B$-first price exceeds that $A$ price by $2(C(r+1)-C(r))\ge2\min g>0$. Thus the words occur in a fixed order as the meter limit increases. The [convex opening theorem](convex_words.md#model-and-test) identifies each affordable word with one contractible component. The full count of components as a function of budget therefore recovers all labelled prices here. The conclusion uses this special family of two windows.

## No uniform trial length

Choose $D=1/(2N+1)$ and the two bend heights from the challenge. The wall has

$$
g_s(y)=2-D\min(y/s,1),\qquad C_s(r)=2r-\max(0,rD-s).
$$

The last equality follows by comparing $y=0$ and $y=s$ on the two straight portions. For $r\le N$ both minima are uniquely at zero since $rD<1/2$. The maximum-height bound in the proof shows that **every optimal timed play stays at height zero**, even allowing all the extra motions above. This also holds for the single $A$ crossing. Both walls restrict the player identically throughout that plane.

The first separating word is $B(AB)^N$, costing $6N+9-D$ at the early bend and $6N+9$ at the late bend. All longer reduced words have minimum cost strictly above the early threshold. Indeed consecutive costs for a fixed starting letter increase strictly, and with equal $r$ the $A$ route costs two more. The late wall is contained in the early wall. Thus at the early threshold the number of affordable reduced words also separates the designs, even without their names.

The two pentagons have the same bounding rectangle and both are a distance $2-D$ from $A$. The maximum horizontal discrepancy between the two walls is at most $D$. Their rational descriptions have bit length $O(\log N)$, while the shortest separating word has length $2N+1$. This bounds the length of a direct distinguishing trial. It does not bound the time required to predict that trial from known geometry.

## A sharp bound when the tilt is known

Suppose $g$ is piecewise linear and the magnitude of every strictly negative slope is at least $1/Q$ for a known positive integer $Q$. A flat portion is allowed. Let $h$ be the first height attaining the minimum gap $\gamma$. For every integer $r\ge Q$ the function $y+r g(y)$ decreases weakly until $h$ and then increases. Consequently

$$
C(r)=h+r\gamma \qquad(r\ge Q).
$$

Price measurements for $B$-first words through length $2Q+1$ recover $C(1),\ldots,C(Q+1)$ and the last two values determine the entire tail. This bound is sharp for prices. Compare $g(y)=2$ and $g(y)=2-y/Q$ on the unit height interval. Prices agree through $r=Q$, with a tie between heights in the tilted wall at equality. At $r=Q+1$ they differ. If $\gamma$ is known separately, the first increment $C(r)-C(r-1)=\gamma$ already certifies that all subsequent increments equal $\gamma$. The increments are nonincreasing by concavity and bounded below by $\gamma$.

**Adaptive trials.** If neither a tilt bound nor the gap is supplied, no deterministic procedure using only queries of word minima can always terminate with a correct verdict on equality for this class. Run it on two flat walls. It must stop after asking finitely many questions. Choose $Q$ greater than every visit count it used and replace the second wall by $2-y/Q$. The answers, and thus all choices of later questions, are unchanged. The true equality verdict has changed. This is a statement about access to measurements. A procedure supplied explicit polygon coordinates has more information.

## Programming the marginal cost of each return

For rational polygonal profiles the possible increment sequences $d_i=C(i)-C(i-1)$ are **exactly** the positive nonincreasing rational sequences that eventually become constant.

For necessity, $C$ is a minimum of affine functions of $r$, hence concave. Its increments are at least $\min g>0$. Checking the finitely many corners gives rational values and an eventual affine tail.

Conversely prescribe $d_1,\ldots,d_m$, repeating $d_m$ forever. Start the wall graph at $(0,d_1)$. At each strict drop $d_i>d_{i+1}$ increase height by $i(d_i-d_{i+1})$ and decrease the gap to $d_{i+1}$. Ignore ties and finish with a horizontal segment of length one. The successive nonflat slopes are $-1/i$, in increasing order. This is a convex nonincreasing profile. Set the right edge to $M=2+d_1$.

To check the prescribed sequence write $S_r=\sum_{i=1}^r d_i$. The height just before the $r$th possible drop is $y_r=S_{r-1}-(r-1)d_r$, by telescoping. At that height $y_r+r g(y_r)=S_r$. The objective has slope $1-r/i$ on the segment created by drop $i$. Earlier segments decrease the objective, later ones increase it and a segment at $i=r$ leaves it fixed. This proves the minimum is $S_r$, including repeated values and the final constant tail.

For instance, input $4,3,3,1$ produces gap vertices $(0,4),(1,3),(7,1),(8,1)$. The minimum $B$-first total costs for one through five visits are $13,21,29,33,37$. The construction permits independent choices of the locations and sizes of all downward changes in the marginal cost.

## The fewest height settings needed

Some bends can disappear without changing **any** integer trial. Ask for the smallest finite list of heights that supplies a minimizing value for every $C(r)$, including $r=0$. Require the prescribed increment sequence above. Heights between those chosen remain physically available.

Each maximal run of equal increments $d_a=\cdots=d_b$ supplies a line of slope $d_a$ through the points $(r,S_r)$ for every integer $a-1\le r\le b$. The last run extends forever and $S_0=0$. Cover the nonnegative integers by the fewest of these intervals. The optimum cover size equals the minimum number of heights, even among other profiles realizing the same increments.

* **Lower bound.** Every chosen height supplies an affine function $y+r g(y)$ at least $S_r$ at all integer arguments. If it touches at two arguments, it touches at all intermediate arguments by concavity of the sequence. The increments between the two must all agree. A single touch also lies in some run interval. Hence each chosen height can be replaced in the cover by one whole run interval.
* **Construction.** Each run's line comes from the wall vertex at the start of that run. Keep the vertices for a minimum cover, join them by straight lines and retain the flat extension at the end. The first and last runs must occur. Joining the retained vertices preserves convexity and raises the wall weakly everywhere, so the prices cannot decrease. Every prescribed price is still attained at a retained vertex.

For the minimum cover, take the interval reaching farthest right among those containing the first uncovered integer. An optimal completion must cover that integer, and exchanging its covering interval for this one cannot lose a later point. Repeat until reaching the infinite run.

For increments $5,4,3,2,1$ the five original supporting vertices reduce to three, $(0,5),(3,3),(10,1)$. The original and reduced walls give the same minimum costs for all words, yet the original also admits an optimum at height one when $r=1$. This particular optimum disappears from the reduced wall.

## Why a single sliding coordinate behaves differently

Suppose the contact windows are disjoint intervals $[l_i,u_i]$ on a single positive handle, ordered from the reset at zero. Allow any finite number of intervals. The rail and handle have unit prices. To price a reduced word, append reset symbols lower than all intervals on both ends. Form a peak whenever the middle label exceeds both neighbors and a valley whenever it is below both neighbors. Every motion pays at least the rail price $n+2$ plus

$$
2\sum_{\text{peaks }i} l_i - 2\sum_{\text{valleys }i} u_i.
$$

Indeed the disjoint order fixes the signs in the sum of absolute differences, and the internal monotone labels cancel. Use the indicated interval endpoints at extrema to attain the bound. A single crossing recovers each $l_i$ from $3+2l_i$, which also recovers the order. For each nonmaximal label $i$, choose a higher $j$. The route $jij$ costs $5+4l_j-2u_i$, recovering $u_i$. The rightmost interval can never be a valley, so its upper endpoint is immaterial. Thus lengths one and three suffice for all such single-handle windows. Two handles suffice for the unbounded separation proved above.

## A tilted wall that no collection of boxes can match

Allow a rival designer to choose **any finite number of sliders, any finite number of pairwise disjoint axis-aligned boxes, and arbitrary positive rail and slider prices**. Keep a single meter, the two convex outer rooms, nonnegative handles and reset at zero. Give the observer only the number of solution components at each travel limit. Hide the crossing names, the number of openings and all movement records.

**Theorem.** The rival can match this entire count function for a profile in our family exactly when $d_2=d_3=d_4=\cdots$. In that case two intervals on a single handle already reproduce the labelled word costs. Both delayed designs violate this condition. An arbitrarily small tilt can therefore rule out every finite box replacement in this class.

**Counting openings.** By the [convex opening theorem](convex_words.md#model-and-test) each affordable reduced word gives exactly one component. Our count grows linearly in the budget, since there are two words at each positive odd length and each cost is bounded above and below by positive constants times length. One box gives only a single reduced word. With $k\ge3$ boxes, choose one fixed point per box. These settings realize all $k(k-1)^{n-1}$ words of odd length $n$ within a budget growing linearly with $n$. Hence a matching mechanism must have exactly two boxes.

**A constraint on the anonymous counts.** Write $U_i$ for the $i$th component birth price in increasing order with multiplicity. For any two boxes,

$$
U_{i+2}-U_i = 2P+2G\qquad(i\ge3),
$$

where $P$ is the rail price and $G$ is the sum over coordinates of the gap between the two intervals times that slider's price. Overlapping intervals contribute zero.

To prove it, consider the two words of length $2k+1$ with $k\ge1$. Price each coordinate separately as in the [box calibration theorem](../observation/box_readings.md#exact-calibration-theorem). If its intervals overlap, both words can use their lowest common point at every visit. The minimum travel is twice the larger lower endpoint. If one interval lies strictly higher, let its bottom be $l$ and the lower interval's top be $u$. The two minimum travels are

$$
2l+2(k-1)(l-u),\qquad 2l+2k(l-u).
$$

The first starts in the lower interval, the second in the higher. This follows by counting peaks and valleys. All coordinates attain their costs simultaneously because the openings are boxes.

Thus the two prices differ by at most $2G$ and both increase by $2P+2G$ at the next odd length. They stay in the same relative order and successive pairs never interleave. The two one-letter prices precede both three-letter prices, since each three-letter route visits both boxes and pays more rail travel. This proves the birth-price constraint, even for ties.

In our family $U_1=4$ and for $r\ge1$,

$$
U_{2r}=2r+3+2C(r),\qquad U_{2r+1}=U_{2r}+2.
$$

Taking the step of two on the odd indices starting at three forces all increments from $d_2$ onward to coincide. Conversely if they coincide, take unit prices and the two intervals

$$
[1/2,1+d_1-d_2],\qquad [1+d_1,3/2+d_1].
$$

Their gap is $d_2$. The two interval formulas give precisely the required costs, including both single letters.

For the delayed walls $C(r)=2r-\max(0,rD-s)$ has a bend strictly after the first visit, giving the claimed obstruction. For $N=2$ the early wall first violates the box pattern at the sixth birth. The third and fifth prices are 11 and 17, a difference of 6. The fourth and sixth are 15 and $104/5$, a difference of $29/5$. **These six unnamed birth prices already exclude every two-box model.**

## Seven anonymous measurements reject every finite box count

Take the six birth prices $4,9,11,15,17,104/5$ and the number of components at budget $169/5$. This last count is ten. The single $A$ crossing qualifies, as do the first five $B$-first words and the first four longer $A$-first words.

Suppose a box mechanism fits these data. The first two births are single-letter costs since every longer word visits at least two labels and costs strictly more than either of their single crossings. Denote those labels by $a,b$. A third letter $c$ must be individually possible by $104/5$. Otherwise all six observed births would come from the same two letters, already ruled out by the price constraint.

Any word costs at most the sum of its single-letter prices. Visit the single-crossing poses in order, switching by way of the reset pose in each outer room. The long word uses no more rail travel than the separate trials. At budget $169/5=4+9+104/5$ the candidate therefore has at least the following eleven distinct components.

* Three single crossings $a,b,c$.
* All six permutations of $abc$.
* Both $aba$ and $bab$.

That exceeds ten. The certificate uses exact threshold observations, including the location of each of the first six jumps. These are richer observations than seven binary feasibility queries.

## Replay and prior work

~~~console
python -B lab/long_returns.py --delay 2
python -B lab/long_returns.py --delay 2 --late
python -B lab/long_returns.py --margins 4 3 3 1 --visits 4
python -B lab/long_returns.py --margins 5 4 3 2 1 --compact --show wall
python -B lab/long_returns.py --delay 2 --show model
python -B lab/test_long_returns.py
~~~

The [constructor](../../lab/long_returns.py) emits exact rational witnesses or the original half-space cells in the [polytope input format](../../lab/poly_gate.py). Keep the original geometry when replaying long returns. [Converting individual setting prices](gate_boundary.md#the-two-height-puzzle) need not preserve return costs.

The [tests](../../lab/test_long_returns.py) intersect supporting lines of the emitted polygons and independently optimize visit locations by dynamic programming. It suffices to use the corner heights of both windows. At fixed heights the maximal $A$ and minimal $B$ positions minimize the horizontal travel between alternating samples. The single $A$ route uses its left endpoint. With these substitutions the objective is piecewise linear in the visit heights. Cut at every corner height and every tie of consecutive heights. Each cell vertex has all heights at breakpoints, since otherwise an unpinned group of equal coordinates could move slightly either way. Testing the lower and upper horizontal endpoints at each such height therefore includes an optimum.

The tests cover ten delay pairs, 34 prescribed increment lists, eight tilt bounds and all 255 reduced odd words through length seven on three interval labels. They also compare the minimum height cover with exhaustive choice of vertices for every equality and drop pattern through eight prescribed increments, 255 patterns in all. The anonymous price test includes 100 box pairs, 15 interval replacements and the seven measurements of the five-crossing challenge. The unrestricted results come from the arguments above. No Lean or hardware verification is claimed.

[Polishchuk and Mitchell, Touring Convex Bodies](https://www.cccg.ca/proceedings/2005/78.pdf#page=1) formulate ordered visits to convex bodies under Euclidean and Manhattan distance using conic optimization. [Bubeck, Lee, Li and Sellke](https://arxiv.org/abs/1811.00887) compare online movement against advance knowledge of the request sequence. Our questions concern what an experimenter can infer from optimal costs of **other** sequences and what sequence of marginal costs one planar wall can encode. The fixed-sequence optimization itself is established prior work. Priority of the calibration and synthesis results has not been established.
