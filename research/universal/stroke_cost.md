# Making a puzzle price into physical travel

A passive mechanism permits immediate reversals. If a cheap solution leaves two unused strokes, a player may be able to spend them on a harmless trip out and back. That extra trip spoils a one-to-one correspondence between **raw moves** and algorithm executions, even when the cheapest solution is unchanged.

This note gives the exact first cost of such a spurious record, then builds a reversible machine that excludes it. The player reads the original cost at a checkpoint and has to complete a prescribed settlement path. An ordinary length measurement of the moving ball can replace all the price labels. A separate score based on vertical travel in the port sheet even excludes partial reversals inside that sheet.

[Layering a directed puzzle](realization.md#7-directed-puzzles-using-a-symmetric-price) and [classical time expansion](https://page.math.tu-berlin.de/~skutella/KoehlerMoehringSkutella-final.pdf#page=6) provide the starting tools. The results here concern complete physical records, how much hidden time information is necessary, and how to tolerate some motion between the counted events. These are kinematic results. No claim about historical priority, working hardware or human difficulty is intended.

## 1. Pick the reader before counting

Use a finite directed puzzle with individually named edges, integer charges $0\le w\le W$, a start, goals and a horizon $H\ge1$. Stop at the first goal. If history affects legality or winning, include it in the state. After a first goal use only a deterministic zero-charge padding step at each remaining stage. A record thus has exactly $H$ stages, and unpadding recovers the original first-hit record even for a goal at the start.

Give each stage edge the positive integer length $p=K+w$ for some $K\ge1$. The largest forward price bound is $B=H(K+W)$. A forward record of input cost $c$ has length $HK+c$. In the ordinary reversible simulation each stage edge becomes an undirected link between successive layers. A **private chain** of length $p$ replaces that link by $p$ unit edges with fresh internal stations of degree two.

In the [two-deck ball mechanism](realization.md#3-projection-and-lifting-theorem), one unit edge is one lower row between two upper stations. Each row has two distinct ports. Use two flanks inside the port sheet and remember the last flank reached. A complete passage from the upper flank to the lower one saves a port. The next complete return to the upper flank completes the pair. The ports are either different, giving a traversal of the unit edge, or identical, giving an attempt that returned home. Incomplete strokes can retreat before the other flank is reached. They do not complete a passage.

Three distinct records matter.

| Reader | Recorded event | What an out-and-back costs |
|---|---|---|
| Whole links | Complete travel between consecutive original stations | A full link and its inverse cost $2p$. A private excursion is hidden. |
| Unit traversals | Every completed unit edge with row identity and direction | Across the first private unit and back costs 2. Same-port pairs are quiet. |
| All pairs | Every complete down/up pair with both ports | A same-port return costs 1. A unit edge and its inverse cost 2. |

A legal finish is the first arrival at a final station, followed only by settlement onto the upper deck. No further pair can begin. An ordinary intermediate station is restartable. A passage can be reversed or another can follow after quiet repositioning. The theorem counts finite records, not the infinitely many continuous motions realizing one record.

## 2. Sharp price of a spurious record

Consider the plain private-chain replacement before adding any clock. Work on the reversible graph of original stations, with link weights $p$ and terminal stations absorbing. Suppose the start is nonterminal. All distances below use this weighted graph. Empty minima are infinite.

- $M$ is the minimum successful price.
- $R$ is the minimum successful price of a walk with a backward **whole link**. For each forward link $u\to v$ of weight $p$ whose reverse is available before stopping, minimize $d_s(v)+p+d_t(u)$. Here $d_s$ is distance from the start and $d_t$ distance to any terminal. This formula marks one backward traversal and allows others in its prefix and suffix.
- $J$ is the minimum of $d_s(v)+d_t(v)$ over nonterminal stations $v$ incident to at least one link of price at least 2.

Call a successful raw record spurious if it is not the straight private expansion of a forward first-hit record with its padding. Ignore same-port pairs only when using the unit-traversal reader.

**Theorem 1.** The cheapest spurious record costs exactly

$$
\begin{array}{ll}
\min(R,J+2) & \text{for unit traversals},\\
\min(R,M+1) & \text{for all pairs}.
\end{array}
$$

The cap must be **strictly below** that value to exclude all such records. A cap including all forward prices also retains every intended record.

**Proof.** Erase same-port returns, then cut a successful walk at each visit to an original station. Between visits it can use only one chain. A crossing takes at least its assigned length. Any excess is even because the chain is a path. Returning to the same station inside a private chain costs at least two. Replace each crossing by its monotone traversal and delete the returns. A backward whole link in the result costs at least $R$. Otherwise any erased private excursion or hesitation added at least two units at a station eligible for $J$. Any recorded same-port return added one unit above an underlying walk of price at least $M$.

Conversely a minimizing backward walk expands directly. At a minimizer for $J$, take the first unit of the incident long link and immediately reverse it before continuing. Its first internal station is nonterminal. For all pairs, a single same-port attempt at the start followed by a shortest solution costs $M+1$. These witnesses also work when the underlying route is already spurious. ∎

For $K\ge2$, $J=M$ whenever a solution exists. Even a perfect lower bound on backward whole links cannot rescue a raw unit record with two spare ticks. A one-unit link ending directly at a terminal is the reason for the more precise $J$ test. It may offer no private retreat. For a single terminal and potential prices, the minimum in [the first-backward test](../travel/price_limits.md#2-an-exact-test-without-pruning) gives the same $R$ **after adding the terminal potential back**. Its distances use a directed prefix, whereas the formula here marks any backward traversal and takes both distances on the reversible board. Both minimize over all offending walks.

The obstruction has a continuous version. When arbitrary small paid reversals are possible on a successful stroke, every positive amount of spare length admits another physical trace. Insert a short segment followed by its inverse. Recording the entire trajectory is an even stronger demand than recording all completed pairs. Tangential motion, pauses and freely reversible positioning can still distinguish trajectories even at a saturated minimum.

## 3. A compulsory settlement removes all spare ticks

Keep $B=H(K+W)$, or use any integer upper bound on every desired padded forward price. The following construction works even with **$K=1$**.

1. At stage $j$ make a copy $(v,j,\tau)$ for each reachable elapsed price $\tau$. Begin at $(s,0,0)$. A padded forward transition of length $p$ goes to $(v',j+1,\tau+p)$. Keep its identity. Omit transitions over the bound. Unreachable or nonproductive copies may be pruned.
2. Expand each such transition into its own private chain of $p$ unit edges. Give internal stations heights $\tau+1,\ldots,\tau+p-1$. Height here is a progress number printed in the proof, independent of the ball's vertical coordinate.
3. A goal at stage $H$ is a **checkpoint**. Record the elapsed price. If $\tau<B$, attach a mandatory private chain of $B-\tau$ further units ending at a final station of height $B$. For $\tau=B$ the checkpoint itself is final. No other states are final. There is no settlement from an unsuccessful state.
4. Make every unit edge reversible. Use the all-pairs reader and accept only on reaching a final station in at most $B$ pairs. Neither an early checkpoint nor a half-entered final row suffices.

**Theorem 2.** Accepted raw pair records correspond bijectively to the bounded directed first-hit records. The number of completed pairs at the checkpoint minus $HK$ gives the original cost. Every accepted record has exactly $B$ pairs, all advancing in height.

**Proof.** Every pair increases height by at most one. A same-port pair increases it by zero and a backward unit decreases it by one. The required net increase is $B$. Equality forces every pair forward. A private chain admits only one continuing forward edge, so a successful record separates uniquely into complete named transitions, padding and a deterministic settlement. Conversely each directed record lifts by these instructions, with a unique elapsed time at every step. Reversibility adds no other accepted records. ∎

The construction changes the task at the finish. The measured output is the **checkpoint** cost. The final cost alone is constant. With a single cap and an all-pairs reader, requiring distinct final integer costs for two successful routes would leave at least one spare pair on the shorter one. Theorem 1 explains why adding a harmless attempt would then be possible.

**Example.** Two parallel one-stage transitions from S to G have input charges 0 and 2. With $K=1$ and $B=3$, the cheap route crosses one unit, records its checkpoint and must settle for two more. The expensive route uses three units and finishes immediately at its checkpoint. The unit sequences encode costs 0 and 2 at the first and third pairs. A same-port insertion on either route fails. Without settlement the cheap route would tolerate two extra attempts.

### How many copies are genuinely needed?

Assume a realization uses restartable stations, unit events, a single cap $B$ and a finish test depending on the physical station alone. The visible checkpoint is a readout and cannot silently disable an otherwise legal continuation. Suppose every successful record reaches the cap exactly. Then a station on a successful route has a **unique elapsed time** on all successful visits. If two visits had different times, use the earlier prefix and the later suffix. Restartability gives a successful route strictly below the cap.

Consequently a specified algorithmic state at a specified stage with $q$ different live prefix prices requires at least $q$ distinct physical landing states whenever the elapsed event count must reproduce those prices. The timestamp construction attains that count for the original station copies after pruning. This is a bound on state distinctions, not the number of separate printed parts. A hidden dial is a state distinction too.

For example, at each of $h$ stages choose a parallel charge of 0 or $2^j$ for $j=0,\ldots,h-1$. All choices meet at the same algorithmic checkpoint, with $2^h$ distinct prices. A saturated restartable realization must distinguish all of them there. Even binary choices 0 or 1 give $j+1$ times after stage $j$. A real-valued clock, a history-sensitive judge or a reset that prevents splicing changes the assumptions.

## 4. Charging actual movement

Give the expanded reversible graph the [two-deck construction](realization.md#2-a-two-deck-incidence-construction). A sphere of radius $r$ moves continuously through channels of half-width $a>r$ at pitch $P>2a$. Lower rows are mutually separate, upper columns belong to individual stations, and just the two intended ports join a row to the upper deck. The sheet spans $-t/2\le z\le t/2$. The upper and lower deck midplanes are at $z=\pm(t/2+a)$. Assume a retained ball, unobstructed centered paths and controlled stopping. A full passage is a change of remembered flank between $z=+L/2$ and $z=-L/2$ for $0<L<t$.

The port separation argument permits arbitrary continuous paths in the void. One complete descent fixes the lower row, and the next complete ascent can only be through one of its two ports. A full crossing requires vertical displacement $L$, so uniform continuity on a finite play interval excludes infinitely many complete passages. Partial returns can occur arbitrarily often without becoming complete events.

### Exact variation in the central part of the sheet

Let $z$ denote the vertical coordinate of the ball center and measure

$$
V=\frac{\operatorname{TV}(\operatorname{clamp}(z,-L/2,L/2))}{2L}.
$$

Total variation sums actual unsigned motion of the clipped coordinate, taking the supremum over finite time subdivisions. A complete pair contributes at least one. The centered passage down to a row and up to the next station attains one. Travel beyond the flanks is free in this score.

Use $V\le B$ for the whole play including the final upper settlement. Theorem 2 forces exactly $B$ advancing pairs and $V=B$. At every checkpoint following $\tau$ pairs, the variation accumulated is exactly $\tau$ in these units. Any positive reversal of the clipped coordinate during a stroke adds excess variation, as does any partial entry and retreat in the measured band. Even a tiny paid oscillation makes the attempt fail. Dwelling, repositioning outside the band and merely touching the first flank remain possible. This is an exact-motion idealization with **zero tolerance** to wasted measured motion.

### A positive margin using unfiltered Euclidean travel

One can charge the **entire length of the ball-center path** instead, including all horizontal travel, imperfect approaches and retreats. No clipping or price labels are then needed. The price is a potentially large aspect ratio.

Let the expanded board have $m$ rows and $c$ upper columns. Fix $\delta>0$, take sheet thickness $t=L+2\delta$ and define

$$
A=(2m+c+1)P+4(a+\delta).
$$

Each pair requires at least $2L$ of ball travel. On the centered lift of an edge, leave the canonical start of the upper station, use the intended row and return to the canonical point of the destination. Two column strokes cost at most $2mP$, two optional bridge strokes at most $2P$, and the lower row at most $(c-1)P$. Both vertical strokes together cost $2(t+2a)=2L+4(a+\delta)$. The centered unit therefore costs at most $2L+A$. The overhead $A$ is independent of $L$.

**Theorem 3.** Choose $L$ with $BA<2L$ and use the cap

$$
C=2LB+BA.
$$

Every intended record has a centered lift within $C$. Every physical finish within $C$ has exactly the intended forward form. Moreover at any completed pair, including the algorithmic checkpoint, the number of pairs completed is

$$
\tau=\left\lfloor\frac{\text{ball travel so far}}{2L}\right\rfloor.
$$

**Proof.** The centered lift takes at most $B(2L+A)$. Any finish needs at least $B$ pairs by height. A single extra pair would cost at least $2L(B+1)>C$. For an accepted physical path let $d_\tau$ be its cumulative length at the indicated reading. Its first $\tau$ pairs and remaining $B-\tau$ pairs each require their own minimum distance, so

$$
2L\tau\le d_\tau\le C-2L(B-\tau)=2L\tau+BA<2L(\tau+1).
$$

This proves the formula even if all wasted travel occurs before one reading. ∎

Small reversals can occur. Their full length is paid and they cannot create an extra pair or change the decoded checkpoint. Arbitrary motion within the cap need not reproduce the hand movements of the canonical lift. The witness and the lower bound refer to the moving ball, excluding travel of a retracted stylus or the operator.

**Reading error.** Suppose each cumulative length reading has absolute error at most $\epsilon$. Set the measured final cap to $C+\epsilon$ and require $BA+4\epsilon<2L$. All centered witnesses still qualify. Any accepted actual path costs at most $C+2\epsilon$, hence still has exactly $B$ pairs. A measured prefix lies between $2L\tau-\epsilon$ and $2L\tau+BA+3\epsilon$. Adding $\epsilon$ to the reading before dividing and flooring recovers the correct count. This does not cover a missed checkpoint or a misplaced flank.

For a rough design check, the two-parallel-choice example needs six unit rows and six stations if the two finals are merged. With no twin columns, $m=6,c=6$. Taking $P=10$, $a=3.5$, $\delta=0.5$ in millimeters gives $A=206$ mm. At $B=3$ the sufficient condition is $L>309$ mm. This deliberately conservative bound shows why the simpler pair counter may be much more attractive on a tabletop. A long narrow bore needs a separate tool, retention and stiffness assessment.

## 5. A second construction with different bore depths

If a fixed settlement is undesirable, remove the private chains and clock copies. Use one lower row per original stage link. The new resource is **depth**. Place the upper midplane at $z=0$. For each row $e$ let $p_e=K+w_e$, choose a common scale $\lambda>0$, and put the row midplane at

$$
z_e=-(2a+2\delta+\lambda p_e).
$$

Run that row's two ports straight down from the upper columns. Take flanks at $-(a+\delta)$ and $-(a+\delta+\lambda p_e)$. No two lower rows meet, since their transverse strips were already disjoint at pitch $P>2a$. The only top connections are still the intended ports. A crossed port determines the lower flank to watch. Moving from one port to the other necessarily visits the lower channel below both flanks.

The all-pairs reader now measures actual completed vertical spans. Each descent and ascent pair spans $2\lambda p_e$ in total, even for a same-port return. A partial approach that never reaches the opposite flank emits no half-passage. A completed descent followed by the home ascent is a **full paid attempt**. Use cap $B=H(K+W)$ in units of $2\lambda$. No settlement is used here.

**Sharp rule.** The least positive integer $K$ that works for all such inputs is $HW+1$. A finish with $b$ backward links and $h$ same-port returns needs $H+2b+h$ paid pairs. If $2b+h\ge1$, its price is at least $(H+1)K>B$ when $K>HW$. Conversely, give the start a zero-cost transition to the goal and use deterministic padding. If desired, include a weight-$W$ link at a separate unreachable state. Insert one same-port return before departing. This extra record qualifies precisely when $(H+1)K\le H(K+W)$, including equality. The familiar $2K>HW$ bound for a reader that ignores same-port returns is insufficient here.

One can enforce this record distinction using the unfiltered Euclidean length alone. Recompute $A$ from the unexpanded board's own $m,c$. Take $2\lambda>(H+1)A$ and allow total ball travel up to

$$
2\lambda B+(H+1)A.
$$

The distance of a pair is at least $2\lambda p_e$ and its centered witness adds at most $A$. All intended records fit. Any record above the integer price bound fails. Even the same-port counterexample fits when $K\le HW$, because at most $H+1$ centered pairs suffice. For a fixed intended record, the smallest attainable integer part of total distance divided by $2\lambda$ therefore equals its assigned price.

Here a cheap successful path may spend slack on extra partial movement. To recover its exact price from **every** successful performance, read the completed spans. One may use total distance alone for acceptance or for minimizing over performances. Use Theorem 3 when total distance alone must also recover the exact price at every checkpoint despite wasted motion.

### When charging failed attempts makes exact pricing simpler

Combine that last reader with the [potential prices](../travel/price_limits.md) for a finite directed acyclic graph. Use a distinct start $s$, terminal sink $t$, source budget $Q$, nonnegative integer weights $w_e$, and integer potential $\pi$ with $\pi(s)=0$. Each edge $e:u\to v$ has positive integer price $c_e=w_e+\pi(v)-\pi(u)$. A same-port attempt at either endpoint costs that full price too. Stop at first arrival at $t$. The physical cap is $Q+\pi(t)$. A forward record therefore qualifies exactly when its original cost is at most $Q$.

Here $d_s,d_t$ denote **directed distances in the original weights**, unlike the reversible distances of §2. Assume each station lies on some directed route from $s$ to $t$, and every edge lies on such a route of price at most $Q+1$. Equivalently

$$
d_s(u)+w_e+d_t(v)\le Q+1 \qquad(e:u\to v).
$$

**Endpoint test.** All backward and same-port errors are excluded if and only if every nonterminal endpoint $x$ of every edge $e$ satisfies

$$
c_e\ge Q+1-d_s(x)-d_t(x).
$$

So under the stated hypothesis, testing the cheapest attempts that return home also excludes arbitrary combinations of backward moves.

**Necessity.** Take a cheapest directed prefix to $x$, make that same-port attempt, and finish by a cheapest directed suffix. After subtracting $\pi(t)$ the price is exactly $d_s(x)+c_e+d_t(x)$. A violated inequality lets the extra attempt through.

**Sufficiency.** For an edge $u\to v$ with $v\ne t$, add its two endpoint inequalities and use the hypothesis on that edge. This gives

$$
d_s(v)+2c_e-w_e+d_t(u)\ge Q+1.
$$

Subtract the actual potential change on every step. The resulting price is $w_e$ forward, $2c_e-w_e$ backward and $c_e$ on a same-port attempt. Each step from $x$ to $y$ has this price at least $d_t(x)-d_t(y)$. For a reverse step this follows from the displayed inequality and $d_s(v)+d_t(v)\le Q+1$. The forward case is the shortest-path inequality. Summing shows every suffix from $x$ to the finish costs at least $d_t(x)$ after adjustment. Split at the first backward or same-port step. Its directed prefix, offending step and arbitrary suffix now cost at least $Q+1$ after adjustment. This excludes the entire record.

To minimize the physical cap, let $\ell_e$ be the maximum of 1 and the required endpoint bounds. In topological order set $\pi(v)=\max_{e:u\to v}(\pi(u)+\ell_e-w_e)$ for $v\ne s$. Induction gives the componentwise least feasible potential. This is a linear pass after computing the distances.

**One more unit invalidates the shortcut.** Let $Q=2$ and take the edges $s\to u,s\to v,u\to v,u\to t,v\to t$ in that order. Use weights $(2,2,2,0,0)$ and potentials $(0,1,0,2)$ at $(s,u,v,t)$. The physical prices are $(3,2,1,1,2)$. Each endpoint bound is 1. Yet $s\to v\to u\to t$ costs 4 and fits exactly. The middle edge's cheapest directed route costs $Q+2$. For such unpruned boards, use the [general backward test](../travel/price_limits.md#2-an-exact-test-without-pruning) as well.

## 6. Small falsification tests

I compared directed first-hit enumeration to an independent unit-walk count. Start at state zero with the last state the only goal. Every ordered pair out of a nongoal, including loops only where specified, is absent or has input weight 0 or 1. Thus $W=1$. For the expanded board I built all reachable timestamp copies, used fresh chain interiors, and attached private settlement paths. In each unit step propagate the current multiplicity to each neighbor. For the all-pairs reader also add one self-return per incident port. Stop a walk on first reaching a final. Compare its checkpoint-cost histogram with the directed enumeration.

As a control, expand the ordinary layered graph without timestamps or settlement, retaining even unreachable copies before making it reversible. Count differences in the **total number** of qualifying raw records with cap $B$. Each entry below counts tables except the column explicitly counting records.

| States | Loops | $H$ | $K$ | Tables | Solvable | Directed records | Plain unit mismatches | Plain all-pair mismatches | Settled histogram mismatches |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | Yes | 3 | 2 | 729 | 594 | 2,106 | 567 | 594 | 0 |
| 4 | No | 2 | 2 | 19,683 | 17,658 | 30,618 | 9,315 | 16,767 | 0 |
| 4 | No | 3 | 2 | 19,683 | 18,090 | 53,946 | 17,091 | 18,036 | 0 |
| 4 | No | 3 | 1 | 19,683 | 18,090 | 53,946 | 17,309 | 18,122 | 0 |

In the first three rows the whole-link price already excludes backward links, so the two plain mismatch columns coincide exactly with the numbers of tables having at least two spare ticks and at least one spare tick respectively. In the last row some backward whole links qualify too. Raising the settled cap by one for all pairs or two for unit traversals produced extra records in **every solvable table** tested. The checks ran in memory and test discrete events only.

A separate endpoint-test check used ordered vertices $s,u,v,t$. Each of the six forward pairs was absent or had weight 0, 1 or 2, at most $Q$. I varied $Q$ from 1 to 4 and $(\pi(u),\pi(v),\pi(t))$ over $[0,3]\times[0,5]\times[0,7]$ on integers. Retain only positive prices and graphs where every vertex lies on a route of weight at most $Q$. A shortest-path search on two copies of the four vertices remembered whether any backward move or same-port attempt had occurred. The endpoint test agreed on all 300,265 cases meeting the edge hypothesis, including 51,186 safe price assignments. Of the 21,327 other cases, 1,053 passed the endpoint inequalities while admitting a spurious record.

## 7. Limits of the transfer

The machine is reversible outside its acceptance test. It does not autonomously execute commands, enforce a one-way transition or make a player choose a good path. Settlement makes a motion budget expose the right bounded algorithm records. It does not preserve the visible cost of finishing without reading the checkpoint.

A withdrawn tool, a ball moved through a service hole, a warped sheet joining two rows and a switch occurring halfway through an unobserved stroke can all change the result. In particular, a partial probe that flips a hidden latch is an event for that puzzle even if the ball returns through the same opening. Use the [physical projection and lifting obligations](../background/lifting.md) again when changing the reader, allowed handling or observations.
