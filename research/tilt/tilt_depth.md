# Six tilts are sharp for three-dimensional tables at optimal volume

**Every pair of maps on $n$ states fits in one connected three-dimensional tilt maze with $O(n^{3/2})$ open cells and six tilts per input.** Five tilts per input can force $\Omega(n^2)$ open cells, even for permutations, even when the only requirement is to run the two prescribed words correctly. The upper bound also handles arbitrary mistakes.

The geometry changes where the destinations are. Put the state pads on a diagonal plane, so each is identified both by the last two coordinates and by the first two. On the return trip to a pad, the first coordinate already says which plane to gather in. This removes the separate gathering deck and second routing stage of the [eleven-tilt construction](tilt_space.md).

## Model and tradeoff

Open a finite set of lattice cells in dimension $d$. A command chooses a signed axis. A point travels to the far end of its current consecutive open interval, or stays still if blocked. Observe after settling. Count one unit per command. Mark one distinct cell per state. A binary table gives the two desired successors at each state. Each input bit has one fixed command word working from **every** pad. The words can depend on the table.

Let $H$ be a fixed upper bound on the length of either word. For $d\ge2$ and $H\ge4$ put $r=\min(d,\lfloor H/2\rfloor)$. The worst case, over all binary tables of size $n$, of the smallest possible number of open cells is

$$
\boxed{\Theta_{d,H}\big(n^{r/(r-1)}\big).}
$$

The same order holds for bounding box volume. For $H<4$ even a single cycle on $n\ge2$ states can fail to fit at any volume. The construction below takes exactly $2d$ tilts and a box of side $O_d(n^{1/(d-1)})$. Use it in $r$ dimensions and keep every remaining coordinate constant to obtain the stated tradeoff. Extra directions then just wait.

| Available axes | Maximum word length | Worst-case open cells |
|---|---:|---:|
| At least two | 4 or 5 | $\Theta(n^2)$ |
| At least three | 6 or 7 | $\Theta(n^{3/2})$ |
| At least four | 8 or 9 | $\Theta(n^{4/3})$ |

Every finish on pads has a common decoding into binary letters for all possible starts. The shortest length between specified pad configurations multiplies by $2d$ when using all $d$ axes. The number of shortest words is preserved. For arbitrary tables use one ball or independent trials from several starts. For two permutations, the same guarantees hold with ordinary blocking balls on **any subset** of pads under simultaneous control.

### Try three dimensions

Use coordinates $(x,y,z)$. The two input words are

| Bit | Tilts |
|---|---|
| 0 | $+x,+y,+z,-x,-y,-z$ |
| 1 | $-x,+y,+z,+x,-y,-z$ |

Run the [compiler](../../lab/tilt_depth.py) from the repository root. In the program the axes are numbered from one, so $-2$ means $-y$.

~~~console
python -B lab/tilt_depth.py 1,0 2,0 0,2 --segments
python -B lab/tilt_depth.py 1,1 2,0 3,2 4,3 0,4
python -B lab/test_tilt_depth.py
~~~

The first table has state pads $(4,4,4),(8,4,8),(4,8,4)$ and 349 open cells. To finish at the same marked state from any of the three starts, the bits $101$ suffice. After $1$ the possible indices are $\{0,2\}$, after $10$ they are $\{0,1\}$, then only $0$. No two-bit word synchronizes them. The marked minimum is 18 tilts.

The second implements the [five-ball challenge](tilt_router.md#a-five-ball-challenge). The goal keeps balls zero and one at their home indices and sends the remaining three to $4,2,3$ respectively. It has exactly two shortest solutions of 66 tilts. One is $00001010000$ expanded in the table above. This maze has 781 open cells.

## Lower bound from the signs of the commands

Choose two permutations that are both single cycles, with linearly many arrows leaving every set of between $\alpha n$ and $n/2$ states for $\alpha=2^{-d-2}$. Such pairs exist for all sufficiently large $n$ by the [two-permutation counting argument](tilt_bound.md#two-choices-force-a-large-cut). The failure probability for independent uniform permutations is exponentially small. The event that both are cycles has probability $1/n^2$.

For one of these cycles take the $n$ paths given by its fixed word. Along each axis the total displacement summed over the $n$ paths is zero since the endpoints permute the starts. If the word contains at most one sign on that axis, all moves on it must have length zero. Thus at most $\lfloor H/2\rfloor$ axes actually move. Since the permutation is a single cycle, the other coordinates agree across **all** pads. Every path for this word stays in a single coordinate flat of dimension at most $r$. If at most one axis moves, all pads of the cycle must lie on a single open interval. The first tilt on that axis sends all of them to the same end, impossible for a nontrivial permutation.

For $r\ge2$ consider just the used grid edges, lying in the union of two such flats. At each command position the partial transformation is injective because the complete transformation is. Two starts on the same maximal interval for this command would coalesce. Hence each grid edge is traversed by at most $2H$ paths across the two words. This step requires no control over other words.

Here is the separator estimate, allowing different flats for the two words. Let $V$ count open cells. Take a smallest axis-aligned integer cube containing at least $\alpha n$ pads, of side $L$ measured in cells. For large $n$ its side exceeds one. Covering it by $2^d$ smaller cubes shows it contains fewer than $n/4$ pads.

* If $L\le\lceil V^{1/r}\rceil$, each flat has at most $2rL^{r-1}$ grid edges crossing the boundary. Only axes varying in that flat can carry such an edge. Cut along the boundary.
* Otherwise partition the whole grid into cubes of side $\lfloor V^{1/r}\rfloor$ with random integer offset. Each grid edge is cut with probability the reciprocal of the side. There are at most $dV$ open adjacencies. For some offset at most $O_d(V^{1-1/r})$ are cut. Each tile contains fewer than $\alpha n$ pads. Take tiles until their union contains at least $\alpha n$ pads and hence fewer than $2\alpha n$.

In either case linearly many arrows cross at most $O_d(V^{1-1/r})$ edges of bounded use. This proves the lower bound. The fixed word per bit is essential to the sign argument. The [separate run bound](tilt_bound.md#a-lane-can-serve-only-a-few-destinations) allows paths that vary by start under other restrictions.

## The six-tilt construction

Put $k=\lceil\sqrt n\rceil$. Use distinct pairs $(u,v)$ in $\{1,\ldots,k\}^2$ and place pads at $4(u,v,u)$. The next description omits the common factor four. For each request, meaning one source and one bit, write its destination as $(a,b,a)$. Choose an outside point $(h,q,p)$ with $p,q>k$ and $h>k$ for zero or $h<0$ for one. The successive stops are

$$
(u,v,u)\to(h,v,u)\to(h,q,u)\to(h,q,p)
\to(a,q,p)\to(a,b,p)\to(a,b,a).
$$

These choices make the paths work.

1. At each value of $a$, split the requests for each destination separately into blocks of size $k$, with a possibly shorter last block per destination. Give each block at that $a$ a different $p$, using $6k$ available labels above $k$. Choose a least loaded allowed label, where load counts all requests already assigned to it. There are at most $k+2n/k\le3k$ blocks at any $a$. Before a choice some allowed label has load at most $2n/(3k)$. Afterward its load is at most $3k$.
2. At each $p$ assign a distinct $q$ to every request there, reusing the same range of $3k$ labels above $k$. Thus each $(q,p)$ is private. Each $q$ occurs at most $6k$ times overall.
3. Within each bit greedily assign $h$ avoiding any previous use with the same $u$ or the same $q$. There are at most $k$ requests per $u$ on a bit, so $7k$ heights per side suffice.

The two outward horizontal runs have private lines indexed by $(h,u)$ and $(h,q)$. The first return line has private index $(q,p)$. The next line, indexed by $(a,p)$, can gather several requests, all for the same destination. The final line is already private to that destination by $(a,b)$. The first and last axes of the pad need not be independent. Duplicating one value leaves room for exactly the two required projections.

The general construction below supplies the ends of the runs, proves the absence of unintended moves and gives the same layout in higher dimension. In three dimensions the compiler uses the simple choices just described.

## Two sweeps in any dimension

Number coordinates $0,\ldots,d-1$ for the proof. Set $k=\lceil n^{1/(d-1)}\rceil$. Before scaling, a pad has the form
$$
(a_0,a_1,\ldots,a_{d-2},a_0),\qquad 1\le a_i\le k.
$$
Choose distinct tuples. Both deleting the first coordinate and deleting the last give injective projections. Call these coordinate values inside. For each request $e$ from pad $s$ to pad $t$, choose an outside tuple $h$. Every $h_j$ is above $k$ except that bit one uses $h_0<0$. Replace coordinates of $s$ by those of $h$ in increasing order, then replace those of $h$ by those of $t$ in the same order. The two commands first move on every axis once, then on each axis with opposite sign. Only the first axis depends on the bit.

Write $h_{<j}$ for all coordinates before $j$ and similarly for other slices. A line parallel to axis $j$ is determined by the other coordinates. Require the following.

* For each outward leg $j\ge1$, $(h_{<j},s_{>j})$ identifies the request.
* For the first return leg, $h_{>0}$ identifies the request.
* For every later return leg $j\ge1$, $(t_{<j},h_{>j})$ identifies the destination.

The initial line $s_{>0}$ is deliberately shared by the two requests from $s$. The destination condition on the very last leg already follows from pad placement. We prove these conditions with $O_d(k)$ labels per axis.

### Reserving the return lines

Choose $h_j$ in descending order from $j=d-1$ to $1$. The induction hypotheses are that $(t_{<j},h_{>j})$ determines the destination and that any fixed suffix $h_{>j}$ has at most $3k^j$ requests. Both hold initially since $2n\le 2k^{d-1}$.

For $j\ge2$, work within each fixed suffix separately. Split the requests for each destination into blocks of size at most $k^{j-1}$, filling all but the last block for each destination. For each fixed $t_{<j-1}$ there are at most $k$ destinations, by the previous condition and the $k$ possibilities for $t_{j-1}$. Thus there are at most $k+3k^j/k^{j-1}=4k$ blocks with that shorter prefix.

Assign a common $h_j$ to a block, avoiding previous labels at this shorter prefix in this suffix. Use $6k$ labels. At least $2k$ are available, so a least loaded one in this suffix has at most $3k^j/(2k)$ requests so far. Even after adding the block its load is at most $3k^{j-1}$. This gives both induction hypotheses for $j-1$. For $j=1$ simply assign distinct labels to the at most $3k$ requests in each suffix. We can still permute all $6k$ labels independently within each old suffix.

### Leaving room for the outward lines

For $j<l$ group requests by the data
$$
G=(l,s_{>l},h_{j+1},\ldots,h_{l-1}).
$$
At step $j$ we arrange that each group and any one new label $h_j$ together contain at most $Ck^j$ requests, with $C=32d$. Before this step each group has at most $Ck^{j+1}$ requests. For $l>j+1$ this was arranged at the preceding step. For $l=j+1$ it follows from the pad projection, since fixing $s_{>l}$ leaves at most $2k^l$ requests. No group needs checking at $j=d-1$.

Here is a deterministic way to choose the relabelings if needed. For each old suffix $w=h_{>j}$ cyclically rotate its new labels by a common offset modulo $6k$. For a group $G$ let $v_w$ count its requests in that suffix, and for label $c$ let $x_w$ count those receiving $c$ after rotation. Write $M=3k^{j-1}$. We have $0\le x_w\le M$, and a uniform rotation gives mean $v_w/(6k)$.

For each pair $(G,c)$ start a score at one. As each suffix is rotated, multiply the score by
$$
\frac{1+x_w/M}{1+v_w/(6kM)}.
$$
Its mean multiplier over the candidate rotations is one. Pick a rotation minimizing the sum of updated scores. The sum never increases and initially is at most $2nd\cdot6k\le12d k^d$. But if a pair gets more than $Ck^j$ requests, its final score alone exceeds
$$
2^{Ck/3}\exp(-Ck/18)>12d k^d.
$$
Indeed $1+u\ge 2^u$ for $0\le u\le1$, and the product of denominators is at most $\exp(\sum_w v_w/(6kM))\le\exp(Ck/18)$. For the strict numerical comparison the logarithm of the left side exceeds $5dk$, while $\log(12d)<2d$ and $\log k\le k-1$. This contradiction proves the desired bound. The algorithm compares rational sums with polynomial bit length. Each factor uses polynomially bounded integers and there are polynomially many factors and scores for fixed $d$. A relabeling only changes coordinates already allocated within its own suffix, preserving all return constraints. The code skips the rotations when the bound already holds.

Finally choose $h_0$ greedily, using disjoint ranges for the bits. For each $l=1,\ldots,d-1$ avoid previous uses with the same $(s_{>l},h_1,\ldots,h_{l-1})$. Each such group has at most $Ck$ members by the step $j=1$, or at most $2k$ directly for $l=1$. Thus $O_d(k)$ labels suffice. This proves the three requirements and gives a deterministic algorithm polynomial in $n$ for fixed dimension.

## Which movements the geometry permits

Multiply coordinates by four. Open every indicated run including all interior cells. For each run except a first outward one, open one extra cell behind its start. If several starts feed a common end, extend just behind the start farthest from the end. Call that extra cell the cap. Every pad without incoming requests also receives a cap one cell away in the positive last direction.

To connect all input lines, in the plane of first coordinate $4k+2$ join their intersections to the common point with every other coordinate four. Change one remaining coordinate at a time. This reaches every input line strictly between its ends. All added cells are at least two steps in first coordinate from any reachable stop. The only caps varying the first coordinate are behind the first return, beyond the outside levels. Thus the connections create no new movement from a stop. The board has $O_d(n)$ segments of length $O_d(k)$, entirely in a box of side $O_d(k)$.

**Checking the turns.** At an outward bend the outside coordinates form a nonempty proper prefix. Only two outward lines can have that pattern, along the last outside axis and the first inside axis. No return line can fit, since the first coordinate is outside and the last inside. A return bend has the reversed pattern and only the corresponding return lines. At an all-outside point only the last outward and first return lines fit. At an all-inside pad only the first outward and last return lines fit. Line uniqueness on the outward trip and the common destination on each shared return line ensure exactly the indicated ends.

All these main vertices are on the pitch-four grid. At an interior crossing there is no stop in the direction of travel. At a vertex, any neighboring cell on an unrelated perpendicular segment would require a fixed coordinate one off the pitch-four grid. This cannot happen. Each cap has only its own axial exit, since it is one off that grid and distinct cap bases are at least four apart unless they share a vertex. Caps at a common base on different axes are two steps apart. The extra connections were checked separately.

**Decoding.** At a pad the first signed axis selects a tentative bit. Reversing it at the first bend switches that bit by passing straight through the pad. At a later bend, reversing the previous move goes to the preceding cap. Its only exit restores the bend. At every bend taking the prescribed next direction advances, while the opposite goes to the next cap whose only exit completes the advance. At a pad the positive last direction goes to the final cap whose only exit returns to the pad. All unlisted commands wait.

These rules hold on shared lines because no starting point of a return run is an end of that run. One cannot back up and select a predecessor. The program's decoder needs only the phase, tentative bit and any pending exit. It emits a bit on reaching the next pad by completing the last leg. Thus phases agree across all starts by induction. Any first return to another pad follows a prescribed arrow. Each emission costs at least $2d$ tilts. Equality forces all direct advances, so the shortest binary words correspond bijectively to the shortest physical words between marked configurations. For a nonempty tuple finishing on pads, taking a detour or waiting cannot lower that minimum.

**Blocking balls.** For permutations two distinct single-ball starts always have distinct endpoints after any word. Otherwise complete the current phase, which is always possible by the common rules. This would give coincident pad images under a product of permutations. So no two balls can start a command on the same maximal interval in its direction. They would have identical endpoints. Therefore all proofs carry over to ordinary blocking balls on any subset of pads. For maps that merge states, the multiple-start interpretation uses separate trials.

**Exactly how many stops?** Let $a_t$ count requests for destination $t$ across both bits. The number of settled single-ball cells reachable from the union of all pad starts is
$$
(4d+4)n+2\sum_{j=1}^{d-2}\sum_t\left\lceil a_t/k^j\right\rceil .
$$
There are $2n$ pads and final caps together. For each of $2n$ requests the $d$ bends through the all-outside point, the end of the first return leg and the $d$ caps on outward legs after the first and on the first return are private. Each intermediate return leg $j=1,\ldots,d-2$ contributes one end and one cap per distinct pair $(t,h_{>j})$. For a fixed destination, successive subdivisions into blocks of size $k^j$ fill every block except possibly one, since the preceding larger size is a multiple of the new size. The number of occupied blocks is therefore exactly the displayed ceiling. The line and coordinate patterns separate all these stops, and each can be reached by following its request, possibly with a final reversal. In three dimensions this gives at most $18n+2\lfloor n/k\rfloor$ states for the [hand-maze transfer of every attempted tilt](attempt_transfer.md).

For two permutations and $n\ge2$, a nonempty labeled or colored arrangement with $m$ reachable arrangements on pads has exactly $6dm$ reachable settled configurations. Each destination has two requests. Since $k\ge2$, they always fit in one block at each step $j\ge2$. Thus the same $6d$ stop types occur per destination, including separate private positions for each bit. Every arrangement can reach each type, since each bit is a bijection on the finite orbit of arrangements. A nonempty configuration identifies its type and the corresponding arrangement by its occupied cells. In the five-ball example this yields $18\cdot120=2160$ configurations.

**Gathering away from the pads.** For a set of at least two possible starts let $s$ be its minimum synchronizing length in binary letters. If no such length exists, no commands gather it even at an unmarked stop, since a common continuation would reach a pad. Otherwise the shortest gathering time lies between
$$
2d(s-1)+d+2 \qquad\text{and}\qquad 2ds.
$$
Each outward line and the first return line are private to the request, apart from the initial choice between bits at a single source. Consequently distinct current states cannot meet before the second return leg, including at a cap. Completing the tentative bit from a gathering gives a synchronizing word, so at least $s-1$ earlier bits must have finished. The marked solution gives the upper bound. For the three-state example the final bit of $101$ sends the remaining two states through the same block, so the first gathering takes 17 tilts. By contrast, for two constant maps on $n>k$ states in three dimensions it takes all six tilts. No block of size $k$ can gather the $n$ requests of the same bit.

## Mistakes and random play

For the construction using every axis, let $q=2d$ be both the alphabet size of the tilt controls and the number of tilts per bit. Fix one or more starts and a set of successful marked finishes. Write $A(t)$ for the number of successful binary words by length as an ordinary generating function, and $P(t)$ for the corresponding series of all successful physical words, including errors and recovery. Then
$$
D=(1-(q-2)t)^2-2t^2,\qquad
S=\frac{1-(q-1)t}{D},\qquad
B=\frac{t^q(1-(q-2)t)^{q-2}}{D^{q-1}},\qquad
P(t)=S(t)A(B(t)).
$$

This uses the [excursion argument](tilt_router.md#counting-every-command-word-and-predicting-random-play). A wait or a trip to the preceding cap and back has series $L=(q-3)t+t^2/(1-(q-1)t)$ at a pad or any bend except the first. Thus $S=1/(1-L)$ counts repetitions. An advance either directly or via the next cap has series $F=t+t^2/(1-(q-1)t)$. At the first bend there are $q-3$ waits and one switch of tentative bit. For a prescribed exiting bit, read these choices backwards to determine the initial tilt. Hence the series for completing that bit including any preceding idle pad returns is
$$
S\frac{t}{1-(q-2)t}F^{q-1}S^{q-2}=B.
$$
Each completed bit starts afresh and the final pad may have idle returns, proving the identity.

Under independent uniform signed tilts, $B(1/q)=1/2$. A bit is therefore completed almost surely, both bits are equally likely and their duration distributions agree. Each completion restarts this experiment. The expected cost per fair bit is
$$
\left.\frac{t B'(t)}{B(t)}\right|_{t=1/q}
= q-\frac{(q-2)^2}{2}+2(q-1)^2=6d^2-2d.
$$
In three dimensions this predicts **48 random tilts per fair bit**, including waits. For any marked goal, multiply the mean fair-bit hitting time by this factor. Indeed the duration of each next bit is independent of whether earlier bits have already hit the goal, and one may sum the nonnegative contributions.

## Evidence, comparisons and limits

The [tests](../../lab/test_tilt_depth.py) expand the actual cell sets and check all signed directions at every specified stop for all 746 binary tables on one through three states in dimension three. Further cases exercise dimensions two through six, both with and without forced relabeling, and include high fan-in, missing inputs to pads, a broken board and independent searches of simultaneous starts. They check the series against direct command counts through length 40 on the one-state table in dimensions two through four.

* [Fekete et al., Tilt Automata, Observation 9 and Lemma 10](https://www.ibr.cs.tu-bs.de/users/fekete/hp/publications/PDF/2026-tiltautomata_socg.pdf#page=9) already realize arbitrary binary automata by four planar tilts per bit and normalize words ending at marked cells. This is the planar upper bound in the tradeoff.
* [Becker et al., Theorems 2–4](https://swarmcontrol.ece.uh.edu/wp-content/papercite-data/pdf/becker2014-reconfiguring-massive-particle.pdf#page=10) give planar permutation layouts and generators. [Reiss and Szeszlér, Section 3.2](https://real.mtak.hu/20801/1/jh2005_reiss_szeszler.pdf#page=6) use bipartite coloring for heights in three-dimensional channel routing. The open intervals here may cross, and arrivals may share their final runs.
* [Gromov and Guth on the Kolmogorov–Barzdin estimates](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/KOLMOGOROV-BARZDIN.pdf#page=5) explain the $3/2$ volume exponent and expander obstruction for thick graph embeddings. Here line capacity follows from the injectivity of a prescribed tilt word. Its signs also bound the effective dimension of all routes in a cycle.

The tradeoff is a mathematical proof for this control and observation model. It makes no claim of historical priority. The six-tilt lower bound does not address a different command word for every starting pad. No Lean proof, physical tolerance analysis or hardware test of this compiler is claimed.
