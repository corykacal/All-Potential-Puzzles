# Three Sills

A carriage runs across a row of ridges. Slide it sideways to choose where to cross, then lift each of its pins just enough to clear its own ridge. Finish with all pins down at the far right corner. The challenge is to **turn one successful crossing into another continuously**, keeping every intermediate crossing within the travel limits.

The [twelve-setting game](axis_gap.md) needs only one sideways slide, one forward rail and three independent lifts. A second design adds one common solution and uses two lifts. The designs use different fixed ridge profiles. Each design keeps its hardware throughout all twelve challenges.

## Try the left three passes

The sideways positions 0, 2 and 4 are three passes through the same set of ridges. Give the three travel meters limits $(29,25,25)$. All three passes work, but none can be deformed into another.

* Give the second meter two more units. You can slide the crossing continuously between positions 2 and 4. Position 0 stays separate.
* Return the second meter to 25 and raise the third to 27. This time 0 and 2 join and 4 stays separate.
* With limits $(29,29,25)$ another origin opens. Find all four families. The new origin never joins the old one.

Each successful crossing can be replayed from the same start. Reverse a completed stroke to reset, outside the charge for the next play. Travel units can be read from a scale drawing. A meter is a rule for scoring motion.

## The carriage and the score

Use a slide $s\in[0,L]$ on a rail $q\in[0,3]$. The slide carries independently adjustable pins of heights $z_j\in[0,P]$. Each pin rides over its own sill in a separate lane. The lanes share $s$ and $q$ through a common rigid yoke. A sill occupies the open rail strip $1<q<2$ below its top profile $f_j(s)$, with vertical end faces. Inside that strip require $z_j\ge f_j(s)$. Touching the top or either end face is legal. Other positions in the travel box are free. This assumes ideal point tips, exact guides and all pin supports clear of the sills.

Start at $(q,s,z)=(0,0,0)$ and finish at $(3,L,0)$. Allow continuous timed motions on the unit interval, with pauses, repeated attempts, simultaneous movements and reversals. Use uniform distance on plays. For grade $b$ with $0\le b_j<P$, the meters charge total variation. Require

$$
P\,\operatorname{Var}(q)+\operatorname{Var}(s)+\operatorname{Var}(z_j)
\ \le\ 3P+L+2b_j
\quad\text{for every pin } j.
$$

A simple crossing at $u$ moves the slide to $u$ and raises the pins to $f(u)$, crosses straight, then lowers the pins and moves the slide to $L$. Use linear motion on each third of the time. The slide always costs exactly $L$. A different design returning the slide to zero would charge distant passages extra.

**Claim.** The space of all successful plays is homotopy equivalent to

$$
S_b=\{u\in[0,L]\mid f_j(u)\le b_j\text{ for every }j\}.
$$

Simple crossings give the equivalence from $S_b$ into the plays, commuting with all increases of the limits.

**Proof.** Apply the [gate deformation](filtration.md#how-to-cut-a-path-with-multiple-attempts) with outer box $[0,L]\times[0,P]^d$ and gate $Z=\{(s,z): z\ge f(s)\}$. Two adjustments account for the different endpoints of the slide. First, every play pays at least $L$ for it, so the maximum backward rail drop is at most $b_j/P<1$ for each $j$. The continuous cut therefore selects a setting $(u,w)$ in the gate. Since the pins start and finish down, $f(u)\le w\le b$. Second, straightening the two outer segments through this setting takes exactly $u+(L-u)=L$ of slide travel, and $2w_j$ of lift travel for pin $j$. Both are lower bounds for travel through that setting. Thus the same rail deformation, followed by linear straightening in the outer box, never exceeds a budget. Lower $w$ linearly to $f(u)$ throughout the resulting three-segment description. This is legal and decreases lift travel. The cut returns $u$ on every simple crossing, completing the proof.

## Ridge coordinates

Use the grade vectors $g$ from [the fork generator](../../lab/fork_gap.py). For the ordinary game take the three-coordinate table from `cube()`, $P=3$ and $L=16$. For the common solution game take `PLANE`, $P=29$ and $L=18$. Read each entry below as the entire vector of sill heights. Interpolate linearly between consecutive integer positions.

| Origin $i$ | Near marker $H$ | Far marker $K$ | Positions | Heights in order |
|---|---|---|---|---|
| $\ell$ | $D$ | $T$ | 0 through 4 | $g_\ell,g_{\ell T},g_\ell,g_{\ell D},g_\ell$ |
| $r$ | $T$ | $E$ | 6 through 10 | $g_r,g_{rE},g_r,g_{rT},g_r$ |
| $x$ | $D$ | $E$ | 12 through 16 | $g_x,g_{xE},g_x,g_{xD},g_x$ |

Put all pins at height $P$ in the profile at 5 and 11. These barriers separate origins. In each row the three even positions represent $H$, blank and $K$, respectively. The ridge next to $H$ uses the setting for **the other marker** $K$. Thus on the way to $K$ the $H$ pass joins blank. The opposite ridge keeps the $K$ pass isolated. At the top, the second origin enters with the same two-way split. In the first challenge the critical section at $s=3$ has heights $(2,1,0)$, while $s=1$ requires $(2,0,1)$.

For the common solution add heights $(12,12)$ at 17 and $(2,2)$ at 18. The last position is always affordable at the listed grades. The ridge at 17 opens exactly at $\ell T,rT,T$. At these settings both internal ridges of the $x$ row are already open. Its three passes all join the reference, implementing exactly the nine extra maps of the [two-coordinate extension](axis_gap.md#why-two-limits-suffice-with-compatible-reference-solutions). Raising the ridge at 17 to $(13,13)$ preserves the answer at $T$ but creates a spurious fourth component at both $\ell T$ and $rT$.

Every linear segment runs from a valley to a coordinatewise higher ridge or the reverse. Its affordable portion is empty or attached to the valley. Adjacent valleys connect precisely when the intervening ridge is affordable. Consequently there are no unlisted components. Each component is a closed interval or point, so collapsing to the component names is a homotopy equivalence at each grade. The collapse commutes with inclusions. The [two-axis obstruction](axis_gap.md#why-every-two-axis-attempt-fails) therefore applies even to this small implementation of the ordinary game.

## Which tables fit a single slide?

Suppose the specification gives finitely many named landmarks and a list of nonnegative integer grade vectors. At each grade it partitions some subset of the names into blocks. The other names are inactive. A physical landmark is one fixed slide position, active precisely when affordable. Require every affordable component to contain a landmark and its active names to be exactly one listed block. Transfers under increasing grades follow the landmarks.

**Criterion.** A continuous vector profile exists exactly when both tests pass.

1. There is one order of the landmarks making every listed block consecutive, including across positions of inactive landmarks. This is the consecutive ones problem for the incidence matrix of blocks. [Booth and Lueker, Section 4](https://www.cs.uoi.gr/~loukas/courses/grad/Algorithmic_Graph_Theory/index.files/Booth-Lueker-PQtrees.pdf#page=33) give a fast order test.
2. For each pair $a,c$, including $a=c$, the grades where the two belong to one block are exactly the listed grades dominating a single vector $h_{ac}$. To test this, take the coordinatewise minimum of all positive grades for that pair and check that it admits no negative example. If there are no positive examples, use the vector with all coordinates $P$, taking $P$ larger than every listed coordinate.

**Necessity.** A connected set on a line includes all positions between any two of its members. For each pin take the maximum of its profile between the two landmarks. The vector of these maxima gives the exact threshold for the whole interval to be affordable. For a repeated landmark this is its own height.

**Sufficiency.** The second test is independent of the order. Take any order passing the first. Put height $h_{aa}$ at landmark $a$ and height $h_{ac}$ halfway to its next neighbor $c$. Generate the thresholds by the minimum rule above. Every neighboring threshold dominates both endpoint heights since a pair is together only where each endpoint is active. Linear interpolation now connects exactly the requested neighboring pairs with no orphan intervals. Consecutiveness assembles the full blocks.

Both tests matter. The [two-resource square](filtration.md#try-two-travel-limits) demands four different adjacent pairs on four landmarks. A line has room for three. Conversely two landmarks can easily be consecutive but be asked to merge at $(0,1)$ and $(1,0)$ while staying separate at $(0,0)$. Their threshold would force the forbidden merger. These obstructions apply to fixed landmarks on a single slide. More general gates are available.

## Deciding a diagram without named landmarks

Given finite sets of outcomes at $n$ stages and prescribed maps respecting a partial order, one can decide whether **any** number of meters suffices for a single slide. The moves, meter formula and range $0\le b_j<P$ stay as above. Only the profiles, grades and number of pins are free.

1. Give each stage outcome one fresh landmark name. Enumerate assignments of every name at each stage to an outcome or to inactive. Require each name to occupy its own outcome at its home stage. Along every prescribed arrow an active name must stay active at exactly the indicated image.
2. Keep assignments whose outcome blocks pass the common consecutive order test. If none remain, no such slide exists.
3. For any surviving assignment, $n$ meters suffice. Index them by stages. Give stage $y$ grade $g_j(y)=0$ if $y\le j$ and 1 otherwise. For each pair of names, the set $U$ of stages where they share an outcome is upward closed by the arrow rule. Set $h_j=1$ if $j\notin U$ and zero otherwise. A stage in $U$ cannot be below any excluded stage, while a stage outside $U$ fails its own coordinate. Thus $g(y)\ge h$ exactly on $U$. This proves the second profile test for every pair.

For necessity, choose one representative in each affordable component of an existing slide and follow its actual position at every stage. Coincident representatives can be ordered consecutively in any order since they always have identical membership. The assignment and all block tests follow. For sufficiency, the synthesized profile represents every outcome because each has a home name. Every inclusion carries those representatives to the specified images. All components are contractible. The all-empty diagram can be made with a single impassable sill.

For a prescribed smaller number of meters, enumerate coordinate orders of stages with ties, retaining orders respecting every required comparison. Use ranks starting at zero. The pair test uses only comparisons with coordinatewise minima, so it is unchanged by this replacement. Equal grade vectors must have identical partitions of the active names up to relabeling. Testing one through $n$ meters gives the exact minimum when a solution exists. These finite searches can be large. The provided code implements the test and construction for a supplied landmark order and grade table.

An immediate obstruction concerns permutations. Suppose two stages each send a list of $k$ outcomes bijectively onto the same $k$ components at several common upper stages. Fix representatives at the two source stages, ordered by position. At every upper stage the disjoint intervals must match the first list to the second in order. Any two upper stages inducing different matchings rule out a single slide, regardless of the meter count.

## Error margin and replay

For the integer designs, replace each nominal $b_j$ by $b_j+1/2$. Permit grade error at most $\epsilon$ and knot-height error at most $\delta$, keeping heights in the box and using straight segments. If $\delta+\epsilon<1/2$, every coordinate comparison at every knot is unchanged. An inactive valley fails some test also failed by the adjoining ridge, so interpolation cannot create an orphan. At an active valley the feasible part of each incident segment remains an interval touching that valley. This preserves all blocks. The recorded maps apply where budget comparisons are maintained, for example with one common calibration offset per meter. At equality, lowering the second height at 3 by $1/2$ already joins two passes at the shifted left bottom setting.

~~~console
python -B lab/fork_mechanism.py
python -B lab/fork_mechanism.py --pointed
python -B lab/test_fork_mechanism.py
~~~

The [constructor](../../lab/fork_mechanism.py) gives the profiles and travel limits. Its `synthesize` function checks a supplied order and constructs the profile from a landmark table. The [independent tests](../../lab/test_fork_mechanism.py) intersect the linear segments exactly, recover every component and transfer, reconstruct both profiles, reject all 24 square orders and replay the error and failure cases. The argument concerns ideal trajectories. No finite-radius contacts, linkage clearances, physical drop test or player trials have been verified.
