# Hidden pieces that ride

**Plain switches with two places each may show everything except "all off". On fixed rails this takes $\lceil2k/3\rceil$ hidden pieces for $k$ switches. If hidden pieces may ride across on the switches, exactly one is needed for three switches and exactly $\lceil2k/5\rceil$ for $k\ge4$. If they may also ride on each other, exactly two are needed for four or five switches and three for every larger number, however large. A piece that rides in the same direction as its carrier gains nothing. The machines given here have no idle loop. For every $k$ one of them is a closed box of sliding blocks with three hidden blocks.**

| Hidden pieces slide | $k=3$ | 4 | 5 | 6 | 7 | all $k$ |
|---|---|---|---|---|---|---|
| on fixed rails, or along their carriers | 2 | 3 | 4 | 4 | 5 | $\lceil2k/3\rceil$ |
| across on switches | 1 | 2 | 2 | 3 | 3 | $\lceil2k/5\rceil$ from $k=4$ |
| on each other, but not on switches | 2 | 2 | 3 | 3 | 3 | 3 from $k=5$ |
| on switches and on each other | 1 | 2 | 2 | 3 | 3 | 3 from $k=6$ |

All entries of the table are checked in Lean, in [RidingPieces.lean](../../proofs/RidingPieces.lean). The rows are the theorems `least_along`, `least_riders`, `least_upon` and `least_stacked`. [What is checked](#what-is-checked) says what else rests on a written proof or on a program.

## Try two hands

Lay out a row of switches 1 to $k$, for example coins with heads for on. Two counters stand below the row, each under some switch. They are the left and the right hand. One of them holds.

* The hand that holds must be at a switch that is on, and this switch cannot be turned off.
* The other hand moves freely along the row. If it is at a switch that is on, the hands can change roles.

Start with only switch 1 on and finish with only switch $k$ on. Turn on $k$, move the free hand there, change roles, turn off 1. You can reach every setting except all off. The two hands and the thing that says which one holds are three hidden pieces. They serve every $k$.

## Try five switches

Switches 1 to 5 are on or off. Counters A and B stand on two strips of three squares.

~~~text
 strip A, carried by switch 4      3  E  1
 strip B, carried by switch 5      3  E  2
~~~

While switch 4 is off, A may stand on a number only if that switch is on. While switch 5 is off, the same holds for B. While both are off, A and B may not both stand on E. While switch 4 or 5 is on, its own counter is out of reach of everything. Start with only switch 2 on, A on E and B on 2. Finish with only switch 1 on. Four moves are enough, and there is just one way to do it. Turn on 1, A to 1, B to E, turn off 2.

## The model

A *switch* has the places 0 (off) and 1 (on). A *hidden piece* has a row of own places and slides on its *carrier*, which is the room, a switch or another hidden piece. Each part slides in a fixed direction. Its **place in the room** is its own place plus the places of everything below it, added as vectors. A step moves one part by one place, and everything that rides on it goes along and keeps its own place.

A rule concerns two parts, or one part and the room. It forbids some pairs of their places in the room. Two cases have to be kept apart.

* **Along.** The rider moves in the direction of its carrier. Then only the sum of the two places is seen. A rule between the rider and its carrier sees the own place of the rider.
* **Across.** The rider moves in another direction. Then its place in the room shows its own place and the place of the carrier. So a rule between the rider and a third part can depend on three parts.

If a stroke along is longer than one place, its riders pass all places in between, and all of them have to be legal. *Exact* has the three conditions of [two fit, three never do](two_fit.md#bars-studs-and-exact-machines). The legal poses show exactly the allowed settings, the poses of one setting are connected by moves of hidden pieces, and every change between allowed settings can be made from some pose.

For $k\ge3$ two switches never exclude each other, since any two places of two switches occur together in a setting where a third switch is on.

## Three switches

Switch 2 carries a rider with the own places 0 and 1. While 2 is off, the rider at 0 needs 1 on and at 1 it needs 3 on. While 2 is on, it needs nothing. With 1, 2, 3 all off it has no place. There are 12 legal poses. With 2 on all eight combinations are legal. With 2 off the four poses form a path. This is the conditional lock of railway practice, in which [a movable piece on lever 2 comes between levers 1 and 3](https://mysite.du.edu/~etuttle/rail/lock.htm) while lever 2 is normal.

## Along the carrier nothing is gained

**Theorem 1.** Let every hidden piece move along its carrier, in any number of layers. An exact machine for "at least one of $k\ge3$ switches is on" has at least $2k/3$ hidden pieces.

**Proof.** Describe each hidden piece $b$ by its room place $z_b$. Now every rule is a rule for pairs, also the one between a rider and its carrier. The only news is that a stroke can shift several $z_b$ at once, each through all values on the way. The count in [two thirds](hidden_two_thirds.md#fewer-hidden-bars-never-work) uses motion only once. The values of $z_b$ over all poses in which every switch except $i$ and $j$ is off form an interval. This is still true, because these poses are connected and $z_b$ skips no value. All else is a statement about poses. In particular, let only $i$ be on, and put $i$ at 0 while all $z_b$ stay. The result shows all off, so it is illegal. All its pairs without $i$ occur in the first pose, and a pair of switches is never excluded. So some $z_b$ never occurs with $i$ off. These are the properties collected in `Frame` in [HiddenThirds.lean](../../proofs/HiddenThirds.lean), and its theorem `count` gives $2k\le3m$. $\square$

Pieces on rails are the case without carriers, so $\lceil2k/3\rceil$ is the exact number here too.

## Riding on switches

**Theorem 2.** Let $k\ge4$ and let $m$ hidden pieces slide on the room or on switches, in any directions. If the machine is exact for "at least one of $k$", then $5m\ge2k$.

**Proof.** At most $m$ switches carry something. Let $k'\ge k-m$ be the number of the others, and look only at the poses in which all carriers are off. Each hidden piece then moves on a fixed track, and all rules are rules for pairs. This smaller machine is exact for "at least one of $k'$". Its legal poses show only settings of the first machine in which the carriers are off. The poses over each such setting are the same as before and are connected by moves of hidden pieces. A change of one of the other switches uses a pose that is still there. If $k'\ge3$, [two thirds](hidden_two_thirds.md) gives $3m\ge2k'\ge2(k-m)$. If $k'\le2$, then $m\ge k-2$, which is at least $2k/5$ for $k\ge4$. $\square$

For $k=3$ one rider is needed, since two switches alone never exclude each other.

**The machine.** Let $k\ge4$, $m=\lceil2k/5\rceil$ and $n=k-m$. Then $n\le m+\lfloor m/2\rfloor$. Each of $m$ pieces rides across on a switch of its own, its carrier. Divide the pieces into two teams of $\lceil m/2\rceil$ and $\lfloor m/2\rfloor$ and number them inside each team. The places of a piece are those of [two teams](hidden_two_thirds.md#two-teams), in the order P, E, then S, L, R as in an arrow chain of its team, then N. A piece whose carrier is on is *away* and meets nothing. For the other pieces the rules are these.

1. Inside a team piece $i$ at R collides with piece $i+1$ at L and with piece $i+2$ at S.
2. E collides with E in the other team.
3. The remaining $n$ switches block while they are off. The first $m$ of them, or all if there are fewer, block N on one piece each. Number $m+j$ blocks P on piece $j$ of both teams. N and P are closed where such a switch is missing.

**Theorem 3.** This machine is exact for "at least one of $k$".

**Proof.** *All off.* Nobody is away, at N or at P. A team with nobody at E would be an arrow chain with all bars off, which cannot be. So both teams have a piece at E, a collision.

*A switch that is on blocks nothing.* So every switch can be turned on at every legal pose. Conditions 1 and 3 follow once every allowed setting has a pose.

*One setting.* Call a piece *free* if it is away, or if its N or its P is open. Every switch that is on makes a piece free. Pieces that are away can stand anywhere. Put them at E and leave them out of the count.

(i) If nobody of the other team is at E, a team can be brought to E. Take the lowest numbered piece at S, L or R. No piece before it is at R, so it can step down to E. Repeat. Then pieces at N come down one after another and pieces at P step up.

(ii) Under the same assumption a team with a free piece $b$ can go from all at E to one fixed pose with nobody at E. Send $b$ to N or P, unless it is away. Raise the later pieces to L, then the earlier ones to R, beginning next to $b$. While a piece passes S and L no earlier piece is at R. When piece $i<b$ arrives at R, each of the next two is $b$, away, at R, or at L behind $b$, so nothing collides.

*Both teams have a free piece.* In a legal pose some team has nobody at E. Bring the other team to E and to its fixed pose, then do the same with the first. The result depends only on the setting.

*Only team $X$ has one.* Then all of the other team $Y$ is in reach and nobody there is at N or P, so $Y$ always has a piece at E and $X$ never has. No piece of $X$ is at P, because the switch for P would also make a piece of $Y$ free. A team of one piece then has one place, N, if it is not away. Otherwise $X$ moves as an arrow chain in which the pieces that are away count as standing at N, and of the others just those whose switch is on may stand there. By [the theorem on arrow chains](or_bars.md#the-arrow-chain) every setting of the chain is connected and every change between allowed settings can be made. So these poses are connected, and $Y$ can be brought to E by (i) whatever $X$ does. A pose exists, since $X$ can take the fixed pose of (ii) while all of $Y$ is at E. $\square$

Theorems 2 and 3 give the exact number $\lceil2k/5\rceil$ for $k\ge4$. For $k=4$ each of the two riders has two places, E and N.

## Riding on each other

**Theorem 4.** If hidden pieces may ride across on hidden pieces, three of them are enough for every $k$. Two are enough exactly for $k\le5$ if the lower one may ride on a switch, and exactly for $k\le4$ if it may not. One is enough exactly for $k\le3$.

**Three pieces.** A base has the places 0 and 1 and carries two riders $v$ and $u$ side by side, each with the places 1 to $k$. At base 0 the pose is legal when switch $v$ is on, and at base 1 when switch $u$ is on. Both rules are between a rider and a switch, and the rider's place in the room shows the base. All off is impossible, and on blocks nothing. Take a setting with the set $S\ne\emptyset$ of switches on. At base 0 the rider $v$ rests at a place of $S$ and $u$ is free. At base 1 it is the other way round. From $(0,v,u)$ move $u$ to any $j\in S$, change the base, and $v$ is free. So all poses of the setting are connected.

**Two pieces.** The lower piece has three places and the rider on it has three, so the rider reaches nine squares. Draw four countries on them.

~~~text
 1 1 1
 2 4 3
 2 2 3
~~~

On a square of country $i$ switch $i$ has to be on. Every country is connected and every two have a common border. So for a set $S\ne\emptyset$ of switches that are on, the countries of $S$ form one connected region, and the machine is exact for four switches. Put the lower piece across on a fifth switch that lifts the rider off the map. While it is on all nine squares are open. So the machine is exact for five.

**Two pieces do not serve six.** If neither rides on the other, Theorem 2 gives $2k\le10$. Otherwise let $B$ ride on $A$. If $A$ rides on a switch, look only at the poses where this switch is off. There are at least five other switches. The hidden places are now points $(a,b)$ of a plane grid, and a move is a step in this grid. For each $i$ choose a legal point $v_i$ with only switch $i$ on. For $i\ne j$ let $A_{ij}$ be the points that are legal with $i$, with $j$ or with both on and nothing else. By exactness $v_i$ and $v_j$ are joined by steps inside $A_{ij}$. Let $i,j,l,h$ be different. A point in $A_{ij}$ and in $A_{lh}$ would be legal with all off. For a rule with a switch sees only the point and this switch, and in one of the two poses this switch is off. The other rules see only the point, and two switches never exclude each other. So $A_{ij}$ and $A_{lh}$ are disjoint. Five points of the plane grid cannot be joined in this way, by `no_drawing` in [OneKey.lean](../../proofs/OneKey.lean). The same argument without the switch below $A$ gives $k\le4$ there.

**One piece.** On the room it fails for $k=3$ and on a switch for $k=4$, by the restriction in Theorem 2 and [the theorem on one hidden bar](pair_gates_lean.md). $\square$

So the number of pieces stops growing at three. What grows is the travel, $k$ places for two of the pieces. Something has to grow. For a hidden piece $h$ let $F_h$ be its number of places times the numbers of places of all hidden pieces below it.

**Remark.** An exact machine for "at least one of $k\ge3$" with $m$ hidden pieces has $k\le m+\sum_hF_h$. So with at most $p$ places on each piece and at most $d$ hidden layers it has at least $k/(p^d+1)$ hidden pieces.

**Proof.** Take a switch $j$ that carries nothing, and a pose in which only $j$ is on. Turning $j$ off breaks a rule between $j$ and some hidden piece $h$. In this pose $h$ has one of $F_h$ places in the room, since all switches below it are off. At this place $h$ blocks no other switch that is off and carries nothing. So $h$ and its place determine $j$. At most $m$ switches carry something. $\square$

The lock for three has $3=1+2$.

## No idle loop

An [idle loop](idle_loop.md) is a closed play that cannot be shrunk inside the machine although what the switches show can be shrunk. Every machine with pieces on tracks and rules for pairs that is exact for "at least one of $k\ge3$" has one. The proof needs pairs. If in a pose any two of several steps span a legal square, then all of them span a legal cube. This fails for a rider. In the lock for three, let all switches be on and the rider be at 1. Any two of the steps "turn off 1", "turn off 2" and "move the rider to 0" span a legal square. All three together end at a pose where 1 and 2 are off and the rider is at 0, which is not legal.

As in the note on loops, $|P|$ is made of all segments, squares, cubes and so on whose corners are legal.

**Lemma.** If a legal pose stays legal when any switch is turned on, $|P|$ shrinks to the poses with all switches on.

**Proof.** Push the switches to on, one after the other. If a cell has legal corners and switch $j$ rests in it, the cell swept by $j$ has legal corners too. So the straight push stays inside. $\square$

**Theorem 5.** The machine for three switches, the machines of Theorem 3 and all machines of Theorem 4 have contractible $|P|$. So every closed play in them can be shrunk, and reading the switches keeps the whole shape of the rule.

**Proof.** In all of them on blocks nothing. With all switches on every rule is lifted. The hidden places that remain are all of a box: two places for three switches, all combinations of places in Theorem 3 because all pieces are away, the nine squares, and $2\times k\times k$ for two hands. A filled box shrinks to a point. The space of allowed settings shrinks to "all on" in the same way. $\square$

So the least number of riders on switches can be reached without an idle loop, while on rails no number is enough. The place where the collisions are lifted matters. If in the machine for five switches a carrier that is on opens N for its piece and the two pieces still collide at E, the machine is still exact, and it has one idle loop.

**Theorem 6.** Let a rule on $n$ switches be given by clauses of at most three literals. Take one rider with two places for each clause of three literals. Let it ride across on the switch of one literal. While this literal is false, its two places need the other two. Clauses of two literals are collisions of two switches, and clauses of one are stops. This machine is exact for the rule, and the reading $|P|\to K_A$ is a homotopy equivalence. No two riders meet.

**Proof.** Let $\sigma$ be a cell of settings with allowed corners, and take a clause of three. In a product of sets $\{0\},\{1\},\{0,1\}$ of values some literal is true all over $\sigma$, or else the corner with all three false would belong to it. If it is the middle one, both places of the rider are legal over $\sigma$. If it is an outer one, its place is legal over $\sigma$. So the legal places over $\sigma$ are one place or the whole segment. Over $\sigma$ the riders therefore fill a product of points and segments, which is not empty and contractible, and it can only grow when $\sigma$ is replaced by a face. For a corner this is condition 2, and for an edge it gives condition 3. By Quillen's theorem (`quillen_fibre` in [known results](../../index/known.md)) the reading is a homotopy equivalence. $\square$

So every rule loses its idle loops with one rider per clause. The same job is done by [one translating plate per clause](../universal/triangle_selector.md). A rider needs no plate that moves in two directions on its own.

## The lock for three as blocks

All parts are unions of unit cubes. The cube $(x,y,z)$ fills $[x,x+1]\times[y,y+1]\times[z,z+1]$, and $a\ldots b$ stands for all whole numbers from $a$ to $b$. Each part moves by one cube.

| Part | Cubes when its switch is off | When it is on |
|---|---|---|
| Pin 1 | $(0,0,-7\ldots0)$ and the collar $(-1,0,-4)$ | one down |
| Pin 3 | $(4,0,-7\ldots0)$ and the collar $(5,0,-4)$ | one down |
| Sleeve 2 | $(1\ldots3,-1\ldots1,-1\ldots1)$ without $(1\ldots3,0,0)$, and the handle $(2,2\ldots6,0)$ | one in $y$ |
| Rider, left | $(0\ldots3,0,0)$, in the bore of the sleeve | goes with the sleeve |
| Rider, right | $(1\ldots4,0,0)$ | goes with the sleeve |
| Housing | $(-2\ldots6,-2\ldots4,-6\ldots2)$ without the hollow | rests |

The hollow consists of $(1\ldots3,-1\ldots2,-1\ldots1)$, $(0\ldots4,0\ldots1,0)$, $(2,2\ldots4,0)$, $(0,0,-6\ldots0)$, $(-1\ldots0,0,-5\ldots-4)$, $(4,0,-6\ldots0)$ and $(4\ldots5,0,-5\ldots-4)$.

The rider is a bar of four cubes in a row of five places. In the row $y=0$ a pin that is off fills the place at its end. With both pins in, only three places are left.

**Theorem 7.** The four blocks can stand in the housing exactly at the 12 legal poses of the rule. Steps of one cube, also by groups of blocks that move together, lead from any of these poses to all others and to no other arrangement. In each of the four other combinations two blocks share at least one full cube.

This is a finite check, done by flooding all arrangements. The sleeve surrounds the rider on four sides and the housing stops it at both ends, so the rider cannot leave its carrier. By `grid_motion` in [the index](../../index/theorems.md) continuous sliding reaches the same arrangements. If the blocks only slide in their guides, the space of all positions is the set of $(t_1,t_2,t_3,t)\in[0,1]^4$ with $t_2=1$, or with ($t=1$ or $t_1=1$) and ($t=0$ or $t_3=1$). This is $|P|$ itself. So the blocks have no idle loop either.

*Assembly.* Cut the housing at the planes $z=-3$ and $z=1$ into three layers of one piece each. Put both pins into the lower layer, lower the middle layer over them, slide the rider into the sleeve, lower both, and close the lid. Every part comes straight down.

*Size for printing.* The [guide to fits](../../guides/print_fit.md) asks for 0.35 mm of gap on each side of a sliding part. Set every face of the moving blocks back by this amount. Then two moving blocks are 0.7 mm apart. Four blocks and five gaps of 0.7 mm add up to 3.5 mm. By `printed_iff_whole` in [GridMotion.lean](../../proofs/GridMotion.lean) blocks that do not turn reach only the 12 arrangements if the cubes are larger than that, for example 4 mm. The housing then measures 36 by 28 by 36 mm, and a forbidden pose would need an overlap of 3.3 mm in each direction. Tilting in the gaps and bending are not covered.

## Two hands as blocks

The machine with three hidden pieces is a closed box for every $k$. Switch $j$, for $j=0,\ldots,k-1$, is a fork that moves down by one cube when it is on. The base is a plate with two windows along $x$ and moves by one cube in $y$. A rider hangs in each window with a tooth below the plate and a head above it.

| Part | Cubes with all switches off, base and riders at 0 |
|---|---|
| Fork $j$ | $(j,0,-3\ldots0)$, $(j,4,-3\ldots0)$, $(j,0\ldots4,-3)$ and the stem $(j,2,-9\ldots-3)$ |
| Plate | $(-1\ldots k,-1\ldots4,1)$ without the windows $(0\ldots k-1,0,1)$ and $(0\ldots k-1,3,1)$ |
| Rider $v$ | $(0,0,0\ldots2)$ and $(0,-1\ldots1,2)$ |
| Rider $u$ | $(0,3,0\ldots2)$ and $(0,2\ldots4,2)$ |
| Housing | $(-3\ldots k+2,-3\ldots7,-6\ldots4)$ without the hollow |

The hollow consists of $(-1\ldots k,-1\ldots5,1)$ for the plate, $(0\ldots k-1,-1\ldots5,2)$ for the heads, $(0\ldots k-1,1,0)$ and $(0\ldots k-1,3,0)$ for teeth out of the locks, and for each $j$ the cells $(j,0,-4\ldots0)$, $(j,4,-4\ldots0)$, $(j,0\ldots4,-4\ldots-3)$ and $(j,2,-6\ldots-3)$.

**Theorem 8.** For every $k$ these $k+3$ blocks stand in the housing exactly at the legal poses of two hands. If they only slide in their guides, the space of all positions is $|P|$ and shrinks to a point.

**Proof.** The forks stand side by side and fill their chamber in $x$ and $y$, and their bridges have two levels. The plate fits its chamber in $x$ and $z$ and has two places $w$ in $y$. The windows hold the riders in $y$, and their heads lie between plate and lid. The tooth of $v$ fills $(v,w,0)$ and that of $u$ fills $(u,3+w,0)$. The only cubes of two blocks that can meet are those of a tooth and a prong. For all real places in between, tooth $v$ overlaps the prong of fork $j$ in the row $y=0$ exactly when $|v-j|<1$, $w<1$ and the fork is not all the way down. Tooth $u$ overlaps the other prong exactly when $|u-j|<1$, $w>0$ and the fork is not all the way down. At whole places this is the rule of two hands. A point inside a cell is free exactly when all corners of the cell are legal. So the space is $|P|$, and Theorem 5 applies. $\square$

The flood with all group steps confirms the first part for $k=3$ and $4$, with 72 and 256 arrangements. The planes $z=-2$ and $z=2$ cut the housing into three layers, and every part drops in from above. For $k=3$ there are six moving blocks, and seven gaps of 0.7 mm ask for cubes of 5 mm.

*Walls between the locks.* Forks in the columns $2j$ with walls between them are guided better, and the machine is still exact. But then a hand that holds cannot move on to the next switch even if both are on. With all switches on the hidden places form $k$ segments for each place of the base, joined by $k^2$ steps of the base. By the lemma above $|P|$ then has $(k-1)^2$ independent loops.

## What the searches say

For one hidden piece all machines with few places were tried. At every room place each other switch may be blocked when it is off, when it is on, or not at all, or the place may be closed.

| | across | along |
|---|---|---|
| $k=3$ | none with one place, some with two | none with up to four places |
| $k=4$ | none with up to four places | none with up to four places |

Holding a switch off turns a machine for $k$ into one for $k-1$. So one piece fails for $k=5$ as well. Two and more pieces were not searched. There the theorems give the lower bounds, and along the carriers the least numbers 2, 3, 4 for $k=3,4,5$. With the machines above the least number of riders across is 1, 2, 2 for $k=3,4,5$, as the theorems say. A separate test written from the plain rules confirms the machines for three, four and five switches, two hands for $k\le5$ and the map.

## What is checked

| Statement | Lean | Written proof | Program |
|---|---|---|---|
| Rails, or along the carriers | `least_hidden`, and `least_along` when a step shifts a hidden piece by at most one room place | Theorem 1, also for longer strokes | one piece with up to four places fails |
| Across on switches | `least_riders` for every $k\ge3$ | Theorems 2 and 3 | the machines for $k\le9$ |
| On each other, not on switches | `least_upon` for every $k\ge3$ | Theorem 4 | the map, two hands for $k\le5$ |
| On switches and on each other | `least_stacked` for every $k\ge3$ | Theorem 4 | the same |
| No idle loop | no | Theorems 5 and 6 | ranks for the small machines and for 60 random lists of clauses |
| Blocks for three switches | no | the space of positions | all arrangements |
| Blocks for two hands | no | every $k$ | all arrangements for $k=3,4$ |

In Lean the machine with $\lceil2k/5\rceil$ pieces is the variant in which a carrier that is on opens only N, and the pieces can still meet. This is `crew_exact`. That the machine of Theorem 3 is exact, where pieces on a switch that is on meet nobody, is proved here by hand and tested for $k\le9$. In `least_stacked` each hidden piece sits on the room, on a switch or on one other hidden piece, and a rule sees the places of a piece and of everything below it.

## Reproduce

~~~console
python -B lab/riding_pieces.py
python -B lab/test_riding_pieces.py
~~~

The first prints the searches, the families and the blocks. The second checks exactness of the machines of Theorem 3 through $k=9$, the numbers of loops, 60 random lists of clauses with the ranks of both spaces, and the blocks.

## Limits

Hidden pieces are counted, not their travel. The rules of Theorem 3 between two riders see both carriers. They were not laid out as blocks for $k\ge4$, and two riders that move in parallel would show a contact only their difference. Two hands need no contact between hidden pieces. Switches have exactly two places. The proofs of Theorems 1 to 4 use the order of places on straight tracks. A piece with a turning freedom can do better, as [the cam with three angles](hidden_two_thirds.md) shows. A hidden piece needs tilting, a magnet or a slot to be moved, which is not treated. Friction and strength are not treated, and nothing has been printed.

## Prior work

Tappet locking with conditions is described by [Tuttle](https://mysite.du.edu/~etuttle/rail/lock.htm). When lever 2 is normal a movable piece comes between the tappets of levers 1 and 3, and when it is reversed these levers are free. This is the machine for three switches up to naming. The source treats practice and counts nothing. The bounds build on the count for fixed rails and on the drawing theorem of van Kampen, Hanani and Tutte in the form proved in `OneKey.lean`. We found no earlier count of riding pieces in a targeted search.
