# Which in-between stops do dials need?

Several dials turn on separate fixed axles. Some of them get in each other's way, always two at a time. A player can turn them smoothly and all at once. When is it enough to count whole clicks? And if it is not, which stops between the clicks have to be added?

**Short answer.** List, for every position of a dial, what it blocks. Turn the dial once around and watch this list grow and shrink. Every place where the list is shortest compared with both sides is a *valley*. One stop in every valley is enough, and no shorter list is right for all machines made of these dials. So whole clicks are enough as soon as every valley has a click in it. This holds when every blocked set is made of arcs. When two dials mesh like gears, they may have to turn together. Then the clearance decides how many single turns replace the joint motion, and the exact number is given below.

| Result | Status |
|---|---|
| [A. Smooth turning is a walk from cell to cell, one dial at a time](#a-smooth-turning-is-a-walk-through-cells) | Lean: `turning_iff_steps` |
| [B. The valley test for clicks is exact](#b-the-valley-test) | Lean: `test_iff_valleys` `test_exact` `one_turn` |
| [C. Clicks that pass the test capture every motion](#c-clicks-that-pass-the-test-capture-everything) | Lean: `clicks_capture` `reach_clicks` |
| [D. They also keep the shape of the space, loops included](#d-the-clicks-keep-loops-too) | written, Euler numbers compared on random machines |
| [E. Checking dials two at a time is not enough, a dial with two partners is](#e-pairs-are-not-enough) | (1) Lean: `pairs_not_enough`. (2) and (3) written and tested |
| [F. Curved rules: one touching group at a time](#f-curved-rules-one-touching-group-at-a-time) | Lean: `one_group` |
| [G. With clearance: the exact number of single turns](#g-with-clearance-the-exact-number-of-single-turns) | Lean: `staircase` and `exact_turns`. Cutting a motion into pieces, and part 3, are written |
| [H. Two dials: exactly when single turns are enough](#h-two-dials-exactly-when-single-turns-are-enough) | written |

All Lean names are in [DialStops.lean](../../proofs/DialStops.lean). It is checked together with [GridMotion.lean](../../proofs/GridMotion.lean), which goes first. No statement is a draft.

## Unfinished

* **In Lean:** A, B, C, E (1), F, and G for motions that are already cut into pieces. The motions are continuous in the real angles.
* **Written only:** how two walls give arcs, D, E (2) and (3), the cutting of a motion by its clearance, G part 3, and H.
* **Computed only:** that no example with fewer stops than the one at the end of section E exists for three sliders.
* **Next step:** the exact condition of theorem H for three and more dials. The example at the end of section H shows why the local test there is not enough. A first case is three dials of which only two can ever touch.

## The model

Part $i$ has one angle $x_i$ on a circle. A slider has a place on a segment instead. For two parts $i,j$ the set $F_{ij}$ holds the pairs $(x_i,x_j)$ at which they would overlap. An arrangement is legal when no pair lies in its set. A motion is any continuous change of all angles through legal arrangements. Only pairs collide, and no part changes the axle of another. We do not treat loose axles, friction or wear.

**Arc rules.** In sections A to E every $F_{ij}$ is a finite union of products (arc of $i$) times (arc of $j$). This is what happens when two parts meet only at fixed places in space. Two thin upright walls that run along circles around two axles meet only where the circles cross. At such a place the parts collide exactly when each of them has material there. So each place gives one product for every pair of walls. Different places, also at different heights, give a union. Walls with some thickness give sets that are only nearly products. Enlarge the arcs a little to stay safe.

**Touching.** Either touching counts as allowed, and then the blocked arcs are open. Or touching counts as blocked, and then they are closed. Choose one for the whole machine.

**Cells.** The *ends* of dial $i$ are the ends of all its arcs. They cut the circle into cells: each end is a cell, and each open arc between two neighboring ends is a cell. Whether an arrangement is legal depends only on the cells. So every $F_{ij}$ is a finite table.

**Rows.** The *row* of a cell of dial $i$ is the set of all pairs (other dial $j$, cell of $j$) that it blocks. A smaller row leaves the others more room.

> **Neighboring cells can be compared.** If touching is allowed, the row of an end is contained in the rows of the two arcs beside it. If touching is blocked, it contains both.

*Proof.* An open arc that contains an end contains the arcs beside it up to the next ends. A closed arc that contains a piece of a cell between two neighboring ends contains both ends. ∎

Everything in A to C uses only this comparison. It can fail when touching is allowed for one arc and blocked for another. Let $(0,0)$ be legal, let all pairs with both angles slightly positive be legal, and block all other pairs nearby. This is a union of products of half-open arcs. From $(0,0)$ both dials must start at the same moment.

## A. Smooth turning is a walk through cells

**Theorem A.** Two legal arrangements are joined by a continuous motion exactly when their cells are joined by a finite walk of legal arrangements of cells. In each step of the walk one dial passes into a neighboring cell and all others stand still.

*Proof.* Follow a motion. Shortly before and after a time $t$ every angle is in its cell of time $t$ or in an arc beside it. Time is compact, so finitely many times $t_0<\dots<t_N$ cut the motion so that from $t_k$ to $t_{k+1}$ every dial stays in its cell or passes to a neighboring cell. Take one such change, from cells $c$ to cells $c'$. For each dial one of the two rows contains the other. First move, one after the other, the dials whose row shrinks. Then move those whose row grows. While the shrinking dials move, each pair is legal, because its rows are contained in those of $c$. While the growing dials move, each pair is legal for the same reason with $c'$: a dial that has not moved yet has a smaller row than it will have in $c'$, and one that has already shrunk is at its place in $c'$. So every arrangement on the way is legal.

Conversely a dial can pass from any point of a cell to any point of a neighboring cell without meeting a third cell, and it can move inside an arc. All arrangements on the way have cells that occur in the walk. ∎

So the cells form a finite map, and a finite search decides which arrangements are joined. A motion during which the dials enter a new cell $m$ times in all needs at most $m$ single turns.

## B. The valley test

Choose some positions as clicks, at least one on every dial. They need not be evenly spaced. A click that lies inside an arc stands for the whole arc.

A **valley** of dial $i$ is a longest run of neighboring cells with equal rows such that the cells just before and just after the run have larger rows. If all cells have equal rows, the whole circle is the valley. On a slider the wall counts as larger than everything.

Going from one valley to the next, the row first grows and then shrinks. Otherwise there would be another valley in between. So between two neighboring valleys there is one **hill**: a run of cells whose row contains all the rows between the two valleys.

**Machines from a kit.** Take the dials as a kit with fixed tables. A machine may use any number of copies of each. For any two copies we choose whether they meet, in the way their table says, or sit too far apart to meet.

**Theorem B.** For a choice of clicks the following are equivalent.

1. *Rounding.* From every cell of every dial one can turn in one of the two directions to a click and pass only through cells whose row is contained in the row of the starting cell.
2. *Valleys.* Every valley of every dial contains a click.
3. *Never stuck.* In every machine from the kit, in every legal arrangement, every dial can be turned to a click by itself while all others stand still.

*Proof.* 1 gives 2: from a cell in a valley one cannot leave the valley under the rule in 1.

2 gives 1: start at a cell outside all valleys. Its run of equal rows has a neighbor with a smaller row. Turn that way. The next run has a larger row behind it. Either it is a valley or the cell after it has a smaller row again. So we never turn back, and we arrive in a valley. Stop at the first click.

1 gives 3: a cell with a smaller row never causes a new collision.

3 gives 1: let $a$ be a cell of dial $i$ from which 1 fails. To the left, before the first click, there is a cell $l$ whose row is not contained in the row of $a$. It blocks some cell $y$ of a dial $j$ that $a$ does not block. To the right there is such a cell $r$ with $y'$ and $j'$. Build a machine from one copy of $i$, one of $j$ and one of $j'$, where only the two copies meet dial $i$. Put them at $a$, $y$ and $y'$. This is legal, and dial $i$ cannot reach a click. ∎

**The fewest stops.** By 2 and 3, a list of stops on a dial is safe in all machines from the kit exactly when it has a stop in every valley. So the smallest safe list has one stop for every valley. Three dials are enough to show that a stop is needed.

**For one single machine fewer stops can do,** because a partner may never stand where it would matter. Then the finite map of theorem A decides. The program below does this.

## C. Clicks that pass the test capture everything

A *click turn* takes one dial from one click to another click. All others stand at clicks and are not in the way.

**Theorem C.** Suppose the clicks pass the test of theorem B. Then in every machine from the kit:

* every legal arrangement can be turned to clicks, one dial after the other,
* two arrangements at clicks are joined by a continuous motion exactly when click turns join them.

*Proof.* The first part is theorem B. For the second part take the walk of theorem A. For each cell $a$ fix a click $r(a)$ as in 1, with $r(a)=a$ when $a$ is a click. In each step one dial passes between neighboring cells $a$ and $a'$. Let the row of $a'$ be the larger one. Turn this dial from $r(a)$ to $r(a')$. All cells between $r(a)$ and $r(a')$ lie between $r(a)$ and $a$, or between $a$ and $a'$, or between $a'$ and $r(a')$. So their rows are contained in the row of $a'$. Every other dial stands at $r(c)$ for a cell $c$ that is legal together with $a'$. So no cell on the way blocks $c$, hence none blocks $r(c)$. ∎

Sliders are included. Let the wall of a slider be a fixed neighbor that blocks everything beyond.

**Compared with the [retraction onto whole positions](crossbar_retract.md).** There every collision set must contain the half-step box around one pair of clicks and miss all other clicks. In the case of products this says: between two clicks the two blocked arcs overlap. Then the row grows, reaches its top where they overlap, and shrinks. So the clicks are the only valleys and the test passes. If the arcs do not overlap, the gap is a valley without a click, and the test fails, in agreement with the sharp threshold there. The test here is an exact condition, allows any unions of arcs, any number of ends between two clicks and unequal clicks, and gives the missing stops. The retraction there allows collision sets that are not products, and it fixes the whole positions for the whole deformation.

## D. The clicks keep loops too

Suppose touching is allowed. Then the legal space $X$ is a closed set made of whole boxes. Let $K$ be the cube complex of the clicks: its corners are the legal arrangements at clicks, and it has a cube for every set of click turns to neighboring clicks that do not disturb each other.

**Theorem D.** If the clicks pass the test, the inclusion of $K$ in $X$ is a homotopy equivalence. So the clicks also keep the number of pieces, the loops and all higher holes.

*Proof.* Let $u,v$ be neighboring clicks of a dial. The arc between them contains no valley, so the row first grows and then shrinks. Let $T$ be the run of cells with the largest row. It contains an arc. Let $r$ send everything between $u$ and $T$ to $u$, everything between $T$ and $v$ to $v$, and stretch $T$ linearly over the whole way from $u$ to $v$. This is continuous and fixes the clicks. Let $r^s$ move each point $x$ evenly along the arc from $x$ to $r(x)$, for $0\le s\le1$. On the way the row stays inside the row of $x$. For $x$ in a slope this is the definition of a slope. For $x$ in $T$ the row of $x$ contains all rows between $u$ and $v$. So moving all dials by $r^s$ at once keeps every pair legal.

At $s=1$ every dial is at a click or in an open arc between neighboring clicks, and the second case needs $x$ in $T$, where the whole way is free of what $x$ is free of. So the arrangement lies in $K$. During the deformation a point of $K$ stays in $K$, because no dial leaves the closed arc between its two neighboring clicks. Hence $r$ is a homotopy inverse of the inclusion. ∎

The cubes of $K$ come from pairs of independent turns, as in the [coordination spaces of robots on fixed tracks](#earlier-work).

## E. Pairs are not enough

**Theorem E.** (1) There are three dials with two clicks each such that every two of them alone are captured by whole clicks, and all three together are not.
(2) For every $n\ge3$ there are $n$ dials such that any $n-1$ of them are captured by whole clicks and all $n$ are not.
(3) The test of theorem B is different. It passes for a dial with all its partners exactly when it passes for this dial with every two of its partners.

*Proof of (1).* Dial I has clicks at 0 and at a half turn. Dials A and B have two clicks each, called 0 and 1.

* I and A: while I is less than a quarter turn from its click 0, A has to be at 0.
* I and B: while I is less than a quarter turn from its other click, B has to be at 0.
* A and B: at least one of them has to be at 1.

Start with I at click 0, A at 0 and B at 1. No dial can go to another click: I would force B to 0, A has to stay at 0, and B has to stay at 1. But I can stop at a quarter turn, where both A and B are free. Then A goes to 1, B goes to 0, and I goes on to its other click. So a continuous motion exists.

Every pair alone passes the test. With A alone, dial I has one valley, which contains its second click. The same holds with B. The dials A and B have one valley with each partner or one at each click. The sizes of the arcs can be chosen with room to spare, see `three_dials` in the program. ∎

**An even smaller example** uses a part with a single click. Bolt P has one click and can be pulled aside. Part Q has two clicks and can leave its first click only while P is aside. Part R has two clicks and can turn only while Q is away from its first click. Then R can change clicks smoothly: pull P, move Q, turn R, and go back. With clicks alone P never moves, so R never turns. Any two of the three are captured by clicks. This machine has six stops in all, counting clicks and the one in-between stop. A search through all tables with touching allowed finds no example among three sliders with five or fewer stops. If every part has at least two clicks, there are at least seven stops, because some part must have a valley without a click. The rules of (1) for three sliders have exactly seven.

*Proof of (2).* Replace the rule between A and B by a chain. Put $n-3$ two-click dials $D_1,D_2,\dots$ between A and B. The rules say: if A is at 0 then $D_1$ is at 1, if $D_s$ is at 1 then $D_{s+1}$ is at 1, and so on up to B. So again A and B are never both at 0. Start with I at click 0, A at 0 and all others at 1. All dials are stuck at clicks as before. With I at a quarter turn, first A goes to 1, then $D_1,D_2,\dots$ and last B go to 0.

Now leave out one dial. Without I every dial passes the test with its partners, since between its clicks it blocks at least what each of the two clicks blocks. Without A, dial I has only the partner B, and passes. Without B the same. Suppose $D_s$ is left out. Then the chain is broken, and all arrangements at clicks are joined by click turns, so there is nothing that a continuous motion could add. To see this, let I be at click 0. Then A and $D_1,\dots,D_{s-1}$ are at 0 and 1,...,1. Turn $D_{s+1}$, then $D_{s+2}$ and so on, and last B to 0. Each of them is free, because its predecessor is missing or already at 0. Now I can turn to the other click and back. If I is at the other click, B and all dials from $D_{s+1}$ on are at 0. Turn $D_{s-1}$, then $D_{s-2}$ and so on to 1, and last A to 0. So every arrangement at clicks leads to the same one. ∎

*Proof of (3).* A valley $V$ of dial $i$ with all partners is bounded on the left by a cell that blocks something new for a partner $j$ and on the right by one that does so for a partner $j'$. With only $j$ and $j'$ present, $V$ is still a longest run of equal rows, and both neighbors are larger. So it is a valley there and has a click. Conversely, let $V$ be a valley with only $j$ and $j'$ present. With all partners both neighbors of $V$ still have larger rows than the cells of $V$ beside them. Hence a cell of $V$ with a smallest row lies in a valley inside $V$, which has a click. ∎

## F. Curved rules: one touching group at a time

Now let every $F_{ij}$ be any open set. So touching is allowed. Two gears, two cams that are not round, and two discs with bites are examples. With finitely many algebraic shapes the legal space still splits into finitely many cells, and every motion is a walk through them (`finite_motion_map` in [known.md](../../index/known.md)). But inside a cell two dials may have to turn together. Two gears without play are the plainest case: the legal set is a slanted line, and no gear can move alone.

Say that two dials *touch* in an arrangement when arbitrarily small changes of their two angles make them collide. The *touching groups* are the connected groups of the graph whose edges are the touching pairs.

In Lean the condition is stated in time: two parts have *room* at a moment when they stay legal even if the place of one is taken shortly before and the place of the other shortly after. Parts that do not touch always have room.

**Theorem F.** Every continuous motion can be replaced by finitely many moves with the same ends, in each of which the dials of a single touching group turn together, along pieces of their old motion, and all others stand still.

*Proof.* Fix a time $t$. For a pair that does not touch at time $t$, every small change of both angles is legal. So there is a stretch of time around $t$ in which each pair that does not touch at $t$ stays legal even if its two angles are taken at two different times of this stretch. Go from $t$ to another time $w$ of this stretch one group after the other. Two dials of one group are always taken at the same time. Two dials of different groups do not touch at $t$. So every arrangement on the way is legal. Finitely many such stretches cover the motion. ∎

The proof uses nothing about dials. It holds for any bodies with independent motions of any kind. For arc rules theorem A says more: no group is needed.

So a list of steps is complete if it holds the single turns and, for each group that can touch, the joint turns along the curves on which it meshes. A group of three or more can be necessary, as in a row of three gears without play.

## G. With clearance: the exact number of single turns

A motion has *clearance* $c$ when every arrangement is legal that differs from one on the way by at most $c$ in each angle. Its *travel* $L$ is measured by the dial that is fastest at each moment: cut the time finely and add up the largest change of any angle in each piece.

**Theorem G.** Let $n\ge2$ dials make a motion with clearance $c>0$ and travel $L>0$. Let $Q$ be $L/(2c)$ rounded up.

1. The same two arrangements are joined by at most $(n-1)Q+1$ turns of single dials.
2. This number cannot be improved, for any $n$, $c$ and $L$. Let $n$ dials be legal exactly when no two angles differ by more than $2c$. Turning all of them together from 0 to $L$ has clearance $c$ and travel $L$. Every sequence of single turns from $(0,\dots,0)$ to $(L,\dots,L)$ has at least $(n-1)Q+1$ turns. For dials, angles are counted along the unwound circle, and $2c$ is less than half a turn.
3. Put stops on every dial at distances of at most $2c$. Then single turns between neighboring stops follow every motion with clearance $c$. If all distances are larger than $2c$, some motion with clearance $c$ is lost, wherever the stops are.

For two gears this gives $Q+1$ single turns.

*Proof of 1.* Cut the motion into $Q$ pieces of travel at most $2c$. Every point of a piece differs by at most $c$ from its middle, measured by travel. So all arrangements whose angles lie between those of the two ends $p_{k-1}$ and $p_k$ of a piece are legal. Turning the dials from $p_{k-1}$ to $p_k$ one after the other in any order would take $n$ turns for a piece. Save one turn at each junction: let dial 1 be the last in the first piece and the first in the second, let dial 2 be the last in the second piece and the first in the third, and so on in turns. Two turns of one dial in a row are one turn. In formulas, let $q_k$ be $p_k$ with the last dial of piece $k$ still at its place in $p_{k-1}$. From $q_k$ one turn takes this dial to its place in $p_{k+1}$, and $n-2$ more turns lead to $q_{k+1}$. So $(n-1)Q$ turns lead to $q_Q$, and one more to $p_Q$.

*Proof of 2.* Measure angles in units of $2c$, so that no two angles may differ by more than 1, and $Q-1<L\le Q$. Claim: after $k$ turns, for every whole number $v\ge0$, the number of dials beyond $v$ is at most $k-v(n-1)$, and it is zero if this is negative. At the start no dial is beyond 0. A turn adds at most one dial beyond $v$. So the claim can only fail after turn $k+1$ if $k+1\le v(n-1)$. Then $v\ge1$, and before the turn at most $k-(v-1)(n-1)\le n-2$ dials were beyond $v-1$. So one of the dials that stand still is at $v-1$ or below, and the turning dial cannot get beyond $v$. This proves the claim. At the end all $n$ dials are beyond $Q-1$. So $n\le k-(Q-1)(n-1)$, which is $k\ge(n-1)Q+1$.

*Proof of 3.* Round every angle to the nearest stop. It changes by at most $c$. Fix a time $t$. At all times near $t$ an angle has the same nearest stop as at $t$, or, if it is exactly in the middle between two stops at $t$, one of these two. The way between these two stops stays within $c$ of the angle at time $t$. So the dials can pass from their stops at time $t$ to those at a time nearby one after the other, and every arrangement on the way differs by at most $c$ from the motion at time $t$. Finitely many such stretches of time cover the motion. The start and the end are turned to their stops in the same way. Now let all distances be larger than $2c$. Choose one stop on each of two dials. Let the two dials be legal exactly when their difference is within $2c$ of the difference of these two stops, and turn both together. This motion has clearance $c$. But from the chosen stops any single turn to a neighboring stop changes the difference by more than $2c$. ∎

Clearance zero is a different matter. Then the number of single turns can be infinite, as the next section shows. A motion that never touches anything has some positive clearance, since its time is compact.

## H. Two dials: exactly when single turns are enough

Let $F$ be open with a boundary made of finitely many algebraic pieces, and let $X$ be the legal set of two dials. A *hair* is a piece of $X$ without inside points near it. A *wedge* at a point $p$ of $X$ is a connected piece of the inside of $X$ near $p$ that reaches $p$.

**Theorem H.** The following are equivalent.

1. Every hair is a piece of a horizontal or vertical line, or a point. And every wedge at every point $p$ has, in its closure, a short horizontal or vertical line that starts at $p$.
2. There is a number $B$ such that any two arrangements joined by a continuous motion are joined by at most $B$ turns of single dials.

*Proof.* Near $p$ the set $X$ is a cone over what it cuts out of a small circle around $p$. So near $p$ it consists of finitely many hairs and wedges that start at $p$, and each wedge lies between two curves that are monotone near $p$.

1 gives 2. Cut a wedge at the horizontal and vertical half-lines from $p$ that it contains. There is at least one. So each part has such a half-line as one of its sides, and it lies between this half-line and a monotone curve or another half-line. From any point of the part one turn leads to the half-line and a second turn to $p$. A hair needs one turn. So near $p$ any two points of $X$ are joined by four turns. Finitely many such neighborhoods cover $X$. If a motion joins two arrangements, a chain of different neighborhoods does, and $4$ times their number is a bound.

2 gives 1. On a slanted hair no single turn is possible. Suppose a wedge at $p$ contains neither a horizontal nor a vertical line from $p$. Then it lies inside a quadrant between two rising curves $y=f(x)$ and $y=g(x)$ with $0<f<g$ for $x>0$ and both going to 0, up to reflection. Right outside these curves everything is blocked. A single turn that starts in the wedge at distance $d$ from $p$ ends at a distance of at most the larger of $g(d)$ and $f^{-1}(d)$. This goes to zero with $d$. So the number of turns that lead from a point of the wedge to a fixed distance from $p$ grows without bound as the point approaches $p$. From $p$ itself no turn leads into the wedge. ∎

Only finitely many points have to be checked. At an inside point and at a smooth boundary point condition 1 always holds. What remains are the corners and the tips. A wedge with an opening of more than a right angle always passes.

**What to add if the test fails.** For every slanted hair add the joint turn along it. For every wedge that fails at $p$ add one joint turn of both dials along a rising curve inside the wedge. Then again a fixed number of moves is enough: from a point of the wedge one single turn leads to the curve, and a part of the joint turn leads to $p$. So the complete list for two dials consists of finitely many stops and finitely many joint turns.

**With three dials single turns can help around.** Let two gears mesh without play, and let one of them also slide along its axle out of mesh. Slide it out, turn it, slide it back. All of these are single moves, although the gears in mesh cannot move one at a time. So for more dials no test that looks only near one point can be exact.

## From the drawing to the list of stops

1. Pick a dial. For each other dial, mark on its rim every angle at which a contact with that dial begins or ends. These are its ends.
2. Between the marks write what the dial blocks there: which arcs of which other dial.
3. Turn once around and keep the places where the list is shortest compared with both sides. These are the valleys.
4. Put one stop in every valley. A click in the valley is the best choice. If every valley has a click, whole clicks are enough.
5. Draw an arrow between neighboring stops and write on it the longest list between them. The dial can take this step when no other dial stands in one of the listed arcs.

If two dials mesh so that the blocked arc of one depends smoothly on the other, steps 1 and 2 have no finite answer. Then measure the clearance $c$ and put stops at distances of $2c$, or add the joint turn.

## Program

[`lab/dial_stops.py`](../../lab/dial_stops.py) does steps 1 to 5 with exact fractions. It reads the arcs of all rules and the clicks, and it prints for every dial the cells, the valleys and the stops, with a note where a stop has to be added. Then it gives one of three verdicts:

* every valley has a click, so whole clicks are enough in every machine made of these dials,
* some valley has no click, but in this one machine clicks still join the same arrangements,
* whole clicks are not enough, together with a shortest motion that they cannot follow.

```
python -B lab/dial_stops.py three_dials
python -B lab/dial_stops.py machine.json
```

For the three dials of section E it reports stops to add at 1/4 and 3/4 of a turn of dial I and the motion in four turns. For two sliders that block each other within 2/5 of a step of a pair of clicks it finds the gap halfway. Within 3/5 of a step it reports that clicks are enough.

[`lab/test_dial_stops.py`](../../lab/test_dial_stops.py) compares the theorems with direct searches on random machines: joint steps of all dials against single steps, the three forms of the test in theorem B, machines at clicks against machines in motion, Euler numbers for theorem D, and the number in theorem G for two to four dials. It takes about ten seconds.

## Earlier work

We searched for coordination of robots on fixed paths, coordination diagrams, configuration spaces of mechanisms with fixed axles, cube complexes of pairwise coordination, parallel programs with locks, substitutable values in constraint problems, and motion of one robot at a time with clearance. We found no earlier source for the exact test in B and C, for the examples in E, or for the exact number in G.

* **Robots on fixed tracks.** [O'Donnell and Lozano-Pérez (1989)](https://www.scilit.net/publications/9b36292024daa0edd5236a5e7cc6ca88) draw the progress of two arms as a square with blocked regions. [LaValle's book, section 7.2](https://lavalle.pl/planning/node325.html), treats more robots: the blocked set is a union of cylinders over pairs, as here. [Ghrist and LaValle (2006)](https://epubs.siam.org/doi/10.1137/040609860) prove that such spaces have a good local geometry (locally CAT(0)) and that only finitely many schedules are best possible. They place a fine grid over the space. Which grid points are needed is not asked.
* **Mechanisms.** [Joskowicz and Sacks, Computational Kinematics](https://cs.princeton.edu/research/techreps/823), compute the space of a mechanism with fixed axles from the spaces of its pairs. Their cells give the finite map that theorem A walks through. A test for clicks is not part of it.
* **One robot at a time with clearance.** [Dayan, Solovey, Pavone and Halperin](https://arxiv.org/abs/2011.08944) show that with clearance a finite grid of stops for every robot is enough for nearly shortest paths, and their proof moves one robot at a time. They bound the number of stops and not the number of moves. Theorem G gives the exact number of moves for angles and sliders.
* **More room for the neighbors.** In constraint problems a value can be dropped when another value leaves all neighbors at least as much room ([Freuder 1991](https://mlanthology.org/aaai/1991/freuder1991aaai-eliminating)). [Brightwell and Winkler](https://arxiv.org/abs/math/0304468) (Theorem 8.1 of their survey) show that a graph folds to a point in this way exactly when all its colorings of every finite board are joined by single changes. Theorem B has the same form: one dial is tested, and the answer holds for all machines. Here the values lie on a circle, a step goes only to a neighboring value, and the result may have many stops.
* **Parallel programs.** Programs that share locks give the same pictures with boxes as blocked regions, and time runs only forward. See [Raussen](https://arxiv.org/abs/2106.11703) for recent work on their path spaces.

## Limits

* Axles are fixed, parts are ideal and meet in pairs only.
* Theorem D is written for the case where touching is allowed. Theorems A to C cover both cases.
* Theorem H is for two dials. For more dials the exact condition is open.
* Nothing is said about the fewest turns or the shortest travel for arc rules. Clicks can be longer than a smooth motion.
