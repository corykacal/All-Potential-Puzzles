# Long Clasp

Six catches hold a case shut. Two are raised. There is a button under each catch and another between each neighbouring pair. A single button flips its catch. A bridge button flips both neighbours.

**Can you clear catches 2 and 5 with just ten clicks of the release bars?** The obvious two buttons cost twelve. The winning play makes the case look worse before it opens.

On longer cases the cheapest release can force an arbitrarily long row of button presses even though two would suffice with a little more bar travel. On the mechanism side, minimizing the number of adjustable bars can force quadratically many blocking contacts. We give the exact cost at minimum bar count, a tradeoff for extra bars, and a way to choose the bar lengths directly from binary circuits.

## Open the case

Number the catches from left to right. All six release bars start at zero. Move any bar up in whole clicks. A button is free when every bar reaches its number in the table. A blank means no contact. Press a free button as often as you wish. Presses are free, clicks count. The goal is all catches down. For the opening challenge only catches 2 and 5 start raised.

| Button | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| S1 | 4 | | | | | |
| S2 | 3 | 3 | | | | |
| S3 | 2 | 2 | 2 | | | |
| S4 | | | | 2 | 2 | 2 |
| S5 | | | | | 3 | 3 |
| S6 | | | | | | 4 |
| T1 | | 4 | | | | |
| T2 | | | 3 | | | |
| T3 | 1 | 1 | 1 | 1 | 1 | 1 |
| T4 | | | | 3 | | |
| T5 | | | | | 4 | |

Here S flips its own number and T flips its number and the next one. To try it now, use six reversible coins for the catches and six small piles of counters for the bars. Give yourself ten counters. Place them in the piles before flipping any coins. Distributing them in advance loses nothing because raising a bar never blocks a button.

**Solution.** Set the bars to $(1,1,3,3,1,1)$. Press T3, T2 and T4. The raised sets go from $\{2,5\}$ through $\{2,3,4,5\}$ and $\{4,5\}$ to empty. Any order of those presses works. Reset by pressing them again and returning the bars to zero. No nine-click setting works.

## What is being counted

Think of each catch as a recessed two-position disk with a notch that releases the lid in one position. A button engages one or two indexing pawls. A complete stroke advances their disks half a turn. The return stroke clears the pawls. A common interlock permits just one stroke at a time and holds all bars until the stroke is complete.

One implementation of a positive table entry is a lug on the button stem facing a sliding strip. A long relief begins at the specified detent and remains clear through the rest of the strip travel. A blank has no lug. Separate repeated sites by more than the strip travel, or use a separate lane per site. Blocked strokes stop before indexing. Bars can be lowered for reset. Allowing paid downward steps during play would leave the optimum unchanged, since moving straight to all the highest levels attained can only help.

Count one **contact** per nonblank button and bar pair. A bar's **height** is the number of positive detents required above zero. Count distinct useful levels, compressing gaps. The table above has six bars, 22 contacts and maximum height four.

This is an ideal mechanism with enforced indexing, inaccessible catch disks, no partial presses, no simultaneous actuation and a lid that reads the stable positions. The proof concerns those stable positions and their connectivity by complete strokes. It does not classify continuous paths through an actual ratchet. Pawl clearance, missed indexing, deflection, tamper resistance and player trials are untested.

## Why a latch menu is a lattice of flats

A single challenge would hardly justify the full mechanism. The design task is to reproduce **every** pattern of connectivity one could get by giving the player any subset of the buttons. If one requested connectivity contains another, the prescribed bar settings must be coordinatewise at least as high. A setting may free extra buttons if their effects were already possible.

Identify a catch pattern with a binary vector. With $n$ catches the button columns are $S_i=e_i$ and $T_i=e_i+e_{i+1}$. More generally take any set $E$ of distinct nonzero binary columns of rank $d$. The possible changes under a set of buttons form their span since a repeated flip cancels. The connected sets of patterns are the cosets. Intersect the span with $E$ to obtain its **flat**, the list of buttons whose effects can be reproduced. In the clasp, adding a hub numbered zero gives the fan graph with spokes $0i$ and rim edges $i(i+1)$. Its binary incidence matrix after deleting the hub row is exactly our button table of effects.

Write $w_i(v)\ge0$ for the threshold of button $v$ on bar $i$. At the singleton request for $v$, the button itself must be free, since the only nonzero column in its span is $v$. Monotonicity thus forces every button of a requested flat $F$ to be free. No outside button may be free. Use the cheapest possible settings for that request,

$$
b_i(F)=\max_{v\in F} w_i(v),\qquad \max\varnothing=0.
$$

They work exactly when the following strict test passes for every binary linear functional $\lambda$ and $v$ with $\lambda(v)=1$,

$$
\text{some bar } i\text{ has }\quad w_i(v)>\max_{\lambda(u)=0} w_i(u).
$$

Necessity follows by requesting the zero flat of the functional. For sufficiency separate any missing column from a flat by a functional. This is the [binary order test](../spaces/flat_orders.md#the-binary-order-theorem) with ties and physical contacts retained.

**Correction for unscheduled settings.** The test guarantees closure at the prescribed requests. Other cap vectors can free a set that is not closed. Even the two-catch bank has thresholds $(2,0),(0,2),(1,1)$ for its two solos and bridge. At $(2,1)$ the first solo and bridge reproduce the locked second solo. The challenge below needs a separate lower bound.

For the fan, auditing only contiguous intervals of catch indices suffices. Any functional is a set of indices. Split it into maximal consecutive runs. A spoke is positive in one run or none. A rim edge with exactly one end selected is positive in just that end's run. An edge with both ends selected lies within one run. Thus the positive columns are the disjoint union of those for the runs. A strict witness for a run remains a witness for the whole set.

## Exact bar heights from the circuit forest

Suppose the menu admits exactly $d$ bars, the minimum allowed by rank. Use the [terminal circuit forest](../spaces/flat_orders.md#polynomial-recognition-from-binary-columns). A terminal circuit is a minimal dependence with no other column in its span. Each node is such a circuit. Two nodes are neighbours if they share a column. Write $p_v$ for the number of columns private to node $v$, meaning that they appear in no other terminal circuit.

**Profile theorem.** In each tree choose a root $r$ with $p_r>0$. List

$$
2+\operatorname{dist}(r,v)
\quad\text{exactly }p_v-\mathbf1[v=r]\text{ times for each node }v.
$$

Add one entry of height one for each column in no circuit. For every choice of roots there is a bank attaining this profile with **exactly** its sum in contacts. Conversely, any bank with $d$ bars has, up to permutation, heights and contact counts per bar at least one of these profiles.

**Proof.** Choose a highest-threshold column on each bar as its leader. They span, or a nonzero functional vanishing on all of them defeats the strict test. At rank they are a basis. In basis coordinates the [crossing argument](../spaces/flat_orders.md#why-a-crossing-forces-an-extra-order) applies with strict inequalities. In detail, a single-coordinate test at $i$ forces every support containing $i$ strictly above all others on bar $i$. For intersecting supports $A,B$ with $i$ in both and $j\in B\setminus A$, use $x_i+x_j$. Only bars $i,j$ have positive leaders. Bar $j$ puts $B$ strictly above $A$, so bar $i$ must put $A$ strictly above $B$. A crossing gives a contradiction. Consequently supports are nested or disjoint, and each bar needs a **different positive threshold** for every support containing its basis element. Positivity follows also when the set of zeros is empty by the convention in the test.

These bounds are attained simultaneously. Give a support $A$ one contact on each bar it contains, all set to the number of supports containing $A$, including itself. Put no other contacts on the button. For any positive support descend to a positive child and continue to a singleton. The immediate children partition each nonsingleton, so such a descent always exists. On the resulting singleton bar every support at or above the original threshold is on the positive descent. This proves the strict test.

Finally the terminal circuits for this basis are precisely each nonsingleton together with its immediate children, by the circuit forest theorem. A nonroot internal support is the one shared column on its parent edge. A root support is a private column omitted from the basis. The other private columns are singleton leaves. A leaf at node $v$ belongs to itself and all internal supports from $v$ up through the root, proving the lower bound. Conversely the forest construction realizes any allowed root and any choice of omitted private column there. The threshold assignment just proved then realizes the profile.

Thus minimum contacts use a root minimizing $\sum_v p_v\operatorname{dist}(r,v)$, whereas the shortest tallest bar uses one minimizing the greatest distance. Restrict both searches to roots with private columns. Farthest nodes are leaves with private columns except in a one-node tree, where at least two private columns remain. The objectives can disagree. Glue an octagon and two triangles in a chain along separate edges, adding the second triangle to the first. Private counts are $(7,1,2)$. Rank is nine. Rooting at the octagon gives 23 contacts and height four. Rooting at the middle triangle gives 27 contacts and height three. The remaining root gives 33 contacts and height four.

### One click per bar

At the opposite extreme **every** simple binary menu of $M$ columns needs exactly $M$ bars if each has just two settings. One bar per button suffices. For the lower bound there are $M2^{d-1}$ positive functional and button pairs to witness. A one-click bar touches a set $A$ and can witness only if all of $A$ is positive. For nonempty $A$ of rank $a$ there are either zero or $2^{d-a}$ such functionals. In the latter case $|A|\le2^{a-1}$ because a nonzero functional is positive on just half of its span. Each bar therefore witnesses at most $2^{d-1}$ pairs. This argument allows arbitrary contact patterns.

## A long case with two raised catches

For the $n$-catch fan the terminal circuits are precisely the triangles $\{S_i,T_i,S_{i+1}\}$ in a path of length $n-2$ edges. Indeed every longer simple cycle includes the hub and a rim interval with an interior vertex. Its extra spoke splits it. Root at triangle $j$ and omit $T_j$. The first and last spokes are private, as is each $T_i$. For $n\ge2$ the profile theorem gives

$$
C_j=3n-2+\sum_{i=1}^{n-1}|i-j|,\qquad
H_j=2+\max(j-1,n-1-j).
$$

Each root's choice of which private column to omit has the same profile. Choosing a middle root minimizes both. The exact minimum with $n$ bars is

$$
C=3n-2+\lfloor(n-1)^2/4\rfloor,\qquad
H=1+\lceil n/2\rceil.
$$

For one catch a single one-click bar works. A long clasp can therefore have few adjustable controls and still demand a large number of contacts.

**Build the table for $n=2m$.** Use $j=m$. Index each half from its outer end toward the centre. The solo button in local position $a$ needs the first $a$ bars of that half at $m-a+2$. Each bridge from local $a-1$ to $a$ needs only bar $a$, at $m-a+3$. The central bridge needs all bars at one. In basis coordinates the solos are prefixes $P_a$ of length $a$. The internal bridges are singleton basis vectors at positions $a=2,\ldots,m$, and the centre bridge is all ones. These are exactly the support thresholds of the theorem.

**Challenge theorem.** Raise just the two catches at local position $k=m-q$, one on each side, with $1\le q<m$. The least number of clicks is

$$
\min\big\{ 2k(q+2),\quad 2k+q(q+5)\big\}.
$$

The first price opens the two solo buttons. The second opens the $2q+1$ consecutive bridges between the raised catches. Whenever the second price is strictly smaller, **every** cheapest solution must press at least those $2q+1$ buttons. Take any positive even $q$ and set $k=(q+4)/2$, $m=k+q$. The first price exceeds the second by **exactly four clicks** because $(q+4)(q+1)-q(q+5)=4$. The number of compulsory presses at minimum clicks grows without bound while four extra clicks always buy a two-press solution.

**Proof.** Retain the buttons pressed an odd number of times. Remove the central bridge and give each half its own hub joined to its catches by solo edges. If the central bridge was even, the odd vertices in each half are $k$ and the hub. If it was odd they are $k$ and $m$. They must be connected by a simple path since every component has even total degree.

Whenever the path reaches the hub it first follows the line from $k$ to some $a$, then takes solo $a$. If $a\le k$, the solo and intervening bridges each require at least $q+2$ on the bars they cover, including all first $k$ bars between them. If $a>k$, the bridges dominate the solo on the overlap, giving the half cost bound
$$
f(a)=k(m-a+2)+\sum_{b=k+1}^{a}(m-b+3).
$$
Its successive differences decrease. On $[k,m]$ the smaller endpoint therefore bounds it below. Here $f(k)=k(q+2)$ and $f(m)=2k+q(q+5)/2$, strictly more at $m$ than half the bridge price.

A path avoiding the hub requires an odd central bridge and every consecutive bridge from $k$ to $m$. Those buttons require at least one on the first $k$ bars and $3$ through $q+2$ on the rest, costing half the bridge price. Each half therefore costs at least half the cheaper price. If the bridge price wins strictly, a path via the hub would violate optimality, so all the listed bridges are compulsory.

## Trading extra bars for fewer contacts

Allow at most $n+k$ bars on the fan for $0\le k<n$ and denote the least possible contact count by $C(n,k)$. In this section $k$ counts spare bars. Then

$$
C(n,k)=\Theta\!\left(n+\frac{n^2}{k+1}\right)
$$

with absolute constants. If $2(k+1)\ge n$, the exact minimum is $3n-k-2$.

**Upper bound.** Divide the catches into $k+1$ consecutive groups of lengths $\ell_i$ as equal as possible. Give each group its minimum-bar design and each bridge across a cut a dedicated bar. The strict test holds because a local witness also beats every outside column, whose threshold on that bar is zero. The number of contacts is

$$
k+\sum_i \big(3\ell_i-2+\lfloor(\ell_i-1)^2/4\rfloor\big)
=3n-k-2+\sum_i\lfloor(\ell_i-1)^2/4\rfloor.
$$

Each $\ell_i-1\le n/(k+1)$, giving the stated upper order. If no group has more than two catches the last sum vanishes.

**First lower bound.** Ignore empty bars and choose a leader on each remaining bar. Every button needs a contact. A button with only one contact must be the chosen leader on that bar. Otherwise a functional making the button positive and the distinct leader zero would have no strict witness. There are $2n-1$ buttons and at most $n+k$ leaders, so at least $3n-k-2$ contacts are necessary. This proves exactness in the short-group range.

**Long gaps between solo leaders.** The following counting argument applies even if contacts are placed arbitrarily and scores tie. On the line of catches join consecutive indices whenever their bridge leads a bar. The resulting runs partition the line. Every run must contain a solo leader, since the indicator functional of the run is zero on all bridge leaders and the leaders span. A run of length $\ell$ accounts for at least $\ell$ bars, counting its $\ell-1$ leader bridges and one solo leader.

At most $k$ runs account for more bars than their length. There cannot be three consecutive runs that all meet their length exactly. Restrict to all solo and internal bridge columns on the union of three such runs. Any functional on this smaller line extends by zero outside. No other bar can witness a positive column, because its leader is zero there, including the fact that crossing bridges on the outer boundary never lead. The restricted bank would meet the rank bound with **three** solo leaders. In a fan of length at least three every leading basis at rank has at most two solo leaders. Indeed the terminal circuit path forces every shared column to be omitted, and the only private solos are the two end spokes. This contradiction proves the assertion.

There are consequently at most $3k+2$ runs and at most $4k+2$ distinct solo leaders, counting the possible excess bars. Consider a gap of $L$ successive catches with no solo leader. The indicator of the entire gap allows only the two bordering bridges as positive leaders, or one at a physical end. To witness all $L$ positive solo columns these bars need at least $L$ contacts with them. Trim one catch from each end and repeat. The new bordering bridges differ from all earlier ones. Different gaps also have disjoint bordering bridges. Thus one gap forces at least $L+(L-2)+\cdots\ge L^2/4$ contacts in addition to the leading contacts. There are at most $4k+3$ gaps. Cauchy's inequality gives

$$
C(n,k)\ge n+\frac{(\max(0,n-4k-2))^2}{4(4k+3)}.
$$

This and the linear bound give the stated order for the full range. For six catches the minimum-bar design uses 22 contacts. Two more bars suffice to reduce that to 14, the exact optimum with eight bars. The tradeoff addresses the full menu of reachable patterns. The click price of an individual opening can change when the bank is redesigned.

## The missing seven-bar case

For the six-catch case the exact contact minima for six through eleven bars are **22, 17, 14, 13, 12, 11**. Only seven bars need an additional argument. Two groups of three and the bridge between them give seventeen contacts. Suppose sixteen suffice. Six bars are already ruled out. With seven bars, there must be seven distinct leaders since a repeated leader would leave at least five unled buttons, requiring ten contacts in addition to the seven leading ones.

Consider an unled button $v$ with exactly two contacts, on bars led by $a,b$. Those leaders must span $v$, or a functional zero on both and positive on $v$ defeats the test. Thus $v=a+b$. Every functional with $\lambda(a)=1,\lambda(b)=0$ must witness $v$ on the first bar. The only columns positive for **all** such functionals are $a,v$. Hence every other button lies strictly below $v$ on that bar. The same holds on the second bar.

Consequently at most three of the four unled buttons can have just two contacts, because their bar pairs are disjoint. To fit sixteen contacts there must be three such pairs and one unled button with three contacts. Each pair and its button form a triangle. These three triangles share no columns, forcing triangles 1, 3 and 5 on the path. Only T2 and T4 remain. One leads the spare bar and the other is the three-contact button.

Cut the line at that three-contact bridge. Consider functionals supported only on the left side and positive on its endpoint. No right-side leader can witness the bridge. A single left-side bar could do so for every such test only if its leader were the endpoint solo. But then this bar is already in a forced pair. Its two-contact button sits strictly above the bridge, lies on the left and is distinct from the endpoint solo. A functional positive at the endpoint and zero on that button defeats the bar. Thus the bridge needs at least two contacts on the left. It needs two more by reflection on the right, a contradiction.

## Prior work and tests

* [Anderson and Feil](https://doi.org/10.1080/0025570X.1998.11996658) use binary linear algebra for button puzzles. A [mechanical button puzzle with latches](https://patents.google.com/patent/US9238170B1/en) gives a hardware comparison. That design checks button order. In the clasp, the bar setting selects a commuting set of indexed strokes.
* [Jäkel and Schmidt](https://ceur-ws.org/Vol-2123/paper7.pdf) study lattice dimensions and coverings by stepped Ferrers relations. Bounded chain size is a standard dimension restriction. The [binary order theorem](../spaces/flat_orders.md) gives the criterion for reaching rank and the structure of the terminal circuits used here. See the [historical comparison](../spaces/flat_prior.md#historical-boundary) for earlier graph results. The proposed additions are the simultaneous height and contact profiles, contact tradeoff and the price of opening a specific latch pattern. No historical priority is asserted.
* The [general merger compiler](../spaces/resource_dimension.md) tracks when trials become connected under adjustable readings. Here a direct bank of lugs and indexers realizes the same order test on a finite graph of stable latch states. It supplies no identifications of higher homotopy, named button sequences or minimum travel with the other housing.
* The [additive detent model](../tracks/detents.md) ties feasible positions to a sum of integer scores. Here a set of buttons requires the coordinatewise maximum of their individual thresholds. A bar at level three permits every free stroke repeatedly without spending more clicks.

```text
python -B lab/flat_puzzle.py --show
python -B lab/flat_puzzle.py --half 5 --gap 2
python -B lab/flat_puzzle.py --half 152 --gap 100 --formula
python -B lab/flat_puzzle.py --extra 2
python -B lab/test_flat_puzzle.py
```

The [solver](../../lab/flat_puzzle.py) enumerates bridge parities on small cases. The remaining solo choices are forced. The [checks](../../lab/test_flat_puzzle.py) also test all nine-click-or-cheaper settings on the six-catch case, compare every flat through five catches, search all candidate bases through seven catches and on the octagon example, remove a required contact and compare the price theorem against exact search. They check all 1,890 remaining assignments in the seven-bar obstruction after forcing three disjoint triangles. The proof is mathematical. The Lean work in the source paper covers its specified binary coordinate lemmas.
