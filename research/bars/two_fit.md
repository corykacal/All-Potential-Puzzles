# Two fit, three never do

**Three straight bars can forbid one three-way combination although any two of the bars still fit. The smallest such lock has eight bar positions and three studs, and nothing smaller works.** Two rigid parts either overlap or they do not, so every contact rule is about two parts. A rule about three parts has to be assembled from pairs. Three bars that collide only in pairs realize every rule on three switches. Four equal bars realize every rule on four switches.

## Try it with three counters

Bar $x$ has positions 0 and 1. Bars $y$ and $z$ have positions 0, 1 and 2. A bar is **on** in its top position and **off** below it. Every two bars share one window. The cell named by their two positions must be free, and `#` is blocked.

~~~
x across, y up    x across, z up    y across, z up
2   .  .          2   .  .          2   .  .  .
1   .  .          1   .  .          1   .  #  .
0   #  .          0   #  .          0   .  .  .
    0  1              0  1              0  1  2
~~~

Start with all three on, at $(1,2,2)$. Move one bar by one position at a time. You can turn off any two bars you like. Now try to get all three off. That never works. When $x$ is off, the first two windows hold $y$ and $z$ at position 1 or higher, and the third window does not let both be at 1.

As a small task, go from "only $x$ on" at $(1,0,0)$ to "only $z$ on". The quickest way is $z,z,y,x$.

The lock can also be one marker in a box of $2\times3\times3$ cells from which three full rods were removed, one rod for each blocked cell. Eleven cells remain.

## Bars, studs and exact machines

A *bar* has a row of positions on a straight track. A *step* moves one bar to a neighboring position. A *stud* is a pair of positions on two different bars that collide. A pose is *legal* when it contains no stud. Any set of studs between two crossing bars can be cut as a peg on one bar in a flat window of the other. [Crossbar](../universal/crossbar.md) lays this out for two layers of bars, and its [retraction theorem](../universal/crossbar_retract.md) says when continuous motion adds nothing to the grid of steps. Guides for three mutually crossing bars are not worked out here.

A *visible* bar has one cut in its track. It reads 0 below the cut and 1 above it. Other bars are *hidden*. A *rule* is a set of allowed settings of the visible bars, written as words such as 011. A machine is **exact** for a rule when

1. every legal pose reads an allowed setting,
2. the legal poses with a given allowed setting are nonempty and connected by steps that keep the setting, and
3. whenever two allowed settings differ in one switch, some step leads from one to the other.

From every pose the player can then make every change of switches that the rule allows, after moves the switches do not show, and no other change.

**The lock is exact** for "not all off". With $x$ off the legal pairs $(y,z)$ are $(1,2),(2,1),(2,2)$, one for each allowed setting. With $x$ on every pair except $(1,1)$ is legal. Setting 100 has the pairs $(1,0),(0,0),(0,1)$, which form a path. Settings 110 and 101 have two neighboring pairs each, and 111 has one. Bar $x$ can switch at $(1,2),(2,1),(2,2)$. Bar $y$ can switch at $z=2$ for both values of $x$ and at $z=0$ for $x$ on, and bar $z$ likewise. These are all nine changes between allowed settings.

## Nothing smaller works

**Theorem.** Let three bars, with any travel and no hidden bar, be exact for "not all off". Then every two of them share a stud between off positions, and at most one of them has a single off position. So there are at least three studs and at least $1+2+2$ off positions. With one on position per bar this makes eight.

**Proof.** Take two bars $x,y$ and let $t$ be the top off position of the third bar $z$. By (3) bar $z$ can be switched on from "only $y$ on". This uses a legal pose with $x$ at some off position $a$ and $z$ at $t$. It can also be switched on from "only $x$ on", at a legal pose with $y$ at some off position $b$ and $z$ at $t$. So $(a,t)$ and $(b,t)$ do not collide. If $(a,b)$ did not collide either, the pose $(a,b,t)$ would be legal with all three off. Hence $(a,b)$ is a stud. If $x$ and $y$ had one off position each, these would be $a$ and $b$, and the allowed setting 001 would have no pose. $\square$

## Plain switches need two hidden bars

Let every switch have just two positions. Then **one hidden bar is never enough, whatever its travel**. No two switches share a stud, because every combination of two switches occurs in an allowed setting. Let $D_x$ be the positions of the hidden bar in legal poses with $x$ off. The settings 001, 011, 010 are joined by steps of switches, which leave the hidden bar in place, so $D_x$ has no gap. The same holds for $D_y$ and $D_z$. Every two of these intervals meet, for instance $D_x$ and $D_y$ in the positions used at 001. Three intervals that meet in pairs have a common position. There none of the three off switches collides with the hidden bar, and all off is legal.

Two hidden bars $s,t$ with positions 0, 1, 2 are enough. Let $x$ off block $s=0$ and $t=0$, let $y$ off block $s=2$, let $z$ off block $t=2$, and let $s=t=1$ collide. A single hidden cam on a **circle** of three angles also works, where each switch blocks its own angle while off. Three arcs can meet in pairs without a common point. The count for more switches is in [two hidden bars for every three switches](hidden_two_thirds.md).

## Every rule on three switches

**Computed.** Every set of allowed settings of three switches has an exact machine with three bars and no hidden bar. One kit serves all 256 sets, with tracks of $1+1$, $2+2$ and $2+2$ off and on positions. Only the windows change. Ten positions are least for a fixed kit, since the lock needs five off positions and its mirror image "not all on" needs five on positions.

The least number of positions for each rule separately is as follows. Rules are listed up to reordering the switches and exchanging on and off.

| Allowed settings | Rules like it | Least total | Tracks |
|---|---:|---:|---|
| 001 010 100, exactly one on | 8 | 7 | 2, 2, 3 |
| 001 010 011 100 | 24 | 7 | 2, 2, 3 |
| 000 010 011 100 101 | 24 | 7 | 2, 2, 3 |
| 000 011 101 110, an even number on | 2 | 8 | 2, 2, 4 |
| 000 001 011 101 110 | 8 | 8 | 2, 2, 4 or 2, 3, 3 |
| 000 001 010 011 101 110 | 12 | 8 | 2, 2, 4 or 2, 3, 3 |
| all except 000, the lock | 8 | 8 | 2, 3, 3 |
| all except 000 and 111, never alike | 4 | 10 | 2, 4, 4 or 3, 3, 4 |
| the other 14 classes | 166 | 6 | 2, 2, 2 |

**Never all three alike** is the dearest. It uses six studs. Off is positions 0 for $x$ and 0, 1 for $y,z$, and the studs are

$$x{=}0:\ y\ne0,\ z\ne0,\qquad x{=}1:\ y\ne3,\ z\ne3,\qquad (y,z)\notin\{(1,1),(2,2)\}.$$

**Theorem.** Every exact machine of three bars for this rule, with no hidden bar, has at least six studs and at least ten positions.

**Proof.** Switching $z$ between 010 and 011 uses legal poses with $x$ off at $a$, $y$ on at $b'$ and $z$ on both sides of its cut. Switching $z$ between 100 and 101 uses $x$ on at $a'$ and $y$ off at $b$. As before $(a,b)$ is a stud, and by the mirror argument so is $(a',b')$. So every two bars share two studs. If $x$ and $y$ both had a single off position, 001 would have no pose. If both had a single on position, 110 would have none. Hence there are at least five off and five on positions. $\square$

## Four equal bars for four switches

**Computed.** All 65,536 sets of allowed settings of four switches have exact machines with four bars, no hidden bar, and two off and two on positions on every bar. Up to reordering the bars and reversing tracks there are 402 classes, and the [constructor](../../lab/pair_gates.py) stores one window set for each. Sixteen positions are again least for a fixed kit, because "at least one of four" needs [eight off positions](or_bars.md#how-many-positions-are-needed).

A fixed kit cannot stay this small. If its tracks have $s$ positions in total, its windows have fewer than $s^2/2$ cells, so it makes at most $2^{s^2/2}$ machines. Serving all $2^{2^n}$ rules on $n$ switches needs $s\ge2^{(n+1)/2}$. Whether $n$ bars with enough travel always suffice is open. [Hidden bars](three_positions.md#every-rule-on-any-number-of-switches) settle every rule at once.

## Reproduce

~~~console
python -B lab/pair_gates.py
python -B lab/pair_gates.py --allow 001 010 011 100 101 110
python -B lab/test_pair_gates.py
~~~

The first two commands print the windows of the lock and of "never alike". The checker rebuilds all poses from the studs and tests conditions (1) to (3) without using the constructor's reasoning. It enumerates every machine of three bars with at most eight positions in total, which gives all entries of the table up to total eight. For "never alike" a separate complete enumeration in C++ of all machines of shapes 2, 2, 5 and 2, 3, 4 and 3, 3, 3 found none, in agreement with the proof. It tests all 256 and all 402 stored machines.

## Evidence and scope

The lock, both lower bounds, the statements on one and two hidden bars, and the counting bound are proved here. The table, the two kits and the coverage of all rules are finite computations. The stored windows were found with a SAT solver, which the checker does not use.

Conditions (2) and (3) are the conditions on connected witnesses used by [Gopalan, Kolaitis, Maneva and Papadimitriou, Definition 3.1](https://arxiv.org/pdf/cs/0609072#page=6) for Boolean formulas. Encoding a larger constraint by hidden variables is standard ([Dechter 1990](https://cdn.aaai.org/AAAI/1990/AAAI90-084.pdf), star decomposition and Theorem 4), see the discussion in [Crossbar](../universal/crossbar.md). A short targeted search did not turn up the three-bar lock or these minimum tables. Parts are rigid, each moves on its own track, and touching is allowed. Nothing has been printed or played. The lock has one unavoidable side effect, a [loop of moves that changes nothing](idle_loop.md).
