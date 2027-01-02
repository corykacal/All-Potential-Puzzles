# How many slots when every button undoes itself?

**Every finite table of reduced words has a simultaneous minimum for all slot colors.** An exact compiler pairs opposite demands between classes of slots. For a finite-state rule on reduced words, a second algorithm either builds the smallest machine for every radius or detects a missing branch. A missing branch forces exponential growth with three or more buttons.

## Six positions and a coin

Draw six circles numbered 0 through 5. Mark 0 green and the others red. Put a coin on green. A command exchanges the two ends of every pair in its row. Follow the pair containing the coin.

| Flip | First pair | Second pair | Third pair |
|---|---|---|---|
| a | 0 ↔ 1 | 2 ↔ 4 | 3 ↔ 5 |
| b | 0 ↔ 2 | 1 ↔ 4 | 3 ↔ 5 |
| c | 0 ↔ 3 | 1 ↔ 4 | 2 ↔ 5 |

Find a shortest nonempty return to green without pressing the same button twice in a row. **abca** follows $0,1,4,1,0$. No return uses three or fewer presses. Six is the fewest slots that can exclude every such early return. To reset from any position, play the moves in reverse.

Allow any finite alphabet of $k$ buttons, each a permanent matching. An unpaired slot stays put. One coin starts at a designated slot. The observation is its terminal color. A referee limits the number of commands. The cost counts slots with no additional memory, clock or changing connections. This abstracts away route crossings, fabrication and user testing.

Two consecutive equal letters cancel, so every word acts like its reduction. A **reduced** word has no consecutive equal letters. Let $B_H$ be the reduced words of length at most $H$, including the empty word. The input gives a color on every vertex of $B_H$. Equivalently every word through length $H$ must report the color at its reduction. In the full tree, button $a$ takes a vertex $x$ to $x\cdot a$ by appending $a$ and cancelling if necessary. Each direction is its own reverse. The finite ball itself works by fixing all missing directions on its boundary.

## Count the ends of each pair

At stage $n$ label each vertex of $B_n$ by its **profile**, the colors after every continuation of length at most $H-n$. Everything queried lies in $B_H$. Compute these labels backwards starting with colors at stage $H$. At each earlier stage use the current vertex color and the ordered tuple of next-stage profiles of the $k$ neighbors. This is a recursive encoding of exactly the requested observations, including moves back toward the root.

Start with one slot on the stage-zero label. Given counts $c_P$ at stage $n<H$, each profile $P$ has a well-defined truncation $U$ at stage $n+1$ and a well-defined destination label $V$ after command $a$ at that stage. Write $D_a(U,V)$ for the sum of $c_P$ over these sources. For $k>0$ set

$$
c'_U=\max_a\sum_V \max\{D_a(U,V),D_a(V,U)\}.
$$

Count the diagonal once. For $k=0$ keep just the start. At stage $H$ the labels are colors. These are their simultaneous minima.

**Lower bound.** In any candidate, label the slots reachable through $n$ commands by the corresponding profiles. Words reaching the same slot cannot disagree on any remaining observation. For each $a$, count the stage-$(n+1)$ slots labeled $U$ with an $a$-partner labeled $V$, including fixed points. At least $D_a(U,V)$ are needed by the forward requests of old slots and at least $D_a(V,U)$ by their reverse requests. The sets for different $V$ are disjoint. Summing, taking the maximum and using monotonicity gives the lower bound inductively.

**Construction.** Relabel old slots by truncation and keep installed pairs. Such pairs remain valid in both directions. When first installed from profile $P$, the target label is a true neighbor profile, so taking the same command back gives the required source label at the next shorter radius. Later truncations preserve this condition.

For each letter, an existing pair of distinct labels consumes one request each way. Same-label pairs consume two diagonal requests and fixed points one. Pair off remaining opposite requests greedily, using fixed points on the remaining diagonal. The surplus targeting $U$ needs exactly

$$
\sum_V\max(0,D_a(V,U)-D_a(U,V))
$$

fresh $U$ slots. Different buttons can share these fresh slots. Adding the maximum surplus to the old $U$ population gives exactly the displayed recurrence. Every added slot is reachable. At the end fix unused directions. Extra slots of any colors can be fixed too.

The distinction from the [permutation compiler](delay_colors.md) matters even when total incoming and outgoing counts balance. For instance, take five different colors at the root and its neighbors $a,b,c,d$. Prescribe a swap of the root with each button's own neighbor and otherwise fix colors, except that $a$ cycles the colors of $b,c,d$. This specifies the answers through two steps. A directed permutation uses five slots. Flips need eight, since each color on the three-cycle owes one additional reverse endpoint. The [single-goal calculation](delay_slots.md) also allows directed permutations.

The [implementation](../../lab/flip_colors.py) uses vertex indices as profile representatives. At each stage the slot count is at most $|B_n|$ by the tree witness and the lower bound. With indexed vertices and ordinary constant-time hashing, the work is $O(k\sum_{n=0}^H |B_n|)$ for $k>0$, hence $O(k|B_H|)$ for $k\ge3$ and $O(H^2)$ for two buttons. Explicit word keys also cost their total length. The ball can be exponentially large.

## Decide all radii from one finite rule

Suppose a fixed deterministic machine with state set $Q$ reports the desired colors **on reduced inputs only**. Its transitions need not be reversible. Let $N(H)$ be the minimum total slot count. Bounded $N(H)$ is equivalent to a finite exact machine for all radii by monotonicity and finiteness of the possible machines at any bounded size. Zero or one button gives a finite tree. Assume $k\ge2$.

At a nonroot vertex reached by a reduced word, delete its edge toward the parent. The remaining rooted branch is an **outward cone**, with the missing letter marked. There are at most $k|Q|$ types before minimization, given by the incoming letter and rule state. Collect reachable types and refine by color, blocked direction and the tuple of child classes until stable. This identifies exactly the equal rooted colored cones with fixed letter directions. Indeed refinement records successive finite depths, and any difference occurs at a finite word. Call the resulting number of types $m$.

A full view consists of a center color and the $k$ cones based at neighboring vertices, each excluding the direction back to the center. At the original root these are known. Explore full views in breadth-first order.

1. To move along $a$, remove the $a$ branch at the current center. Look up the resulting cone by its center color, blocked letter $a$ and remaining child types.
2. If absent, report failure. Otherwise move into the previous $a$ branch, filling its missing direction with this newly identified cone.
3. Record the edge, merging identical full views. There are at most $1+m^2$ views before termination since each move specifies its result by the two cone types across the cut edge.

On success reversing a move restores the same view. The resulting machine is exact and minimal since two different full views disagree after some continuation. If its size is $M$, then $N(H)=M$ for $H\ge 2M-2$. Every slot is reached within $M-1$ steps and every pair is distinguished by that many further steps, by ordinary partition refinement.

**Failure rules out every exact finite machine.** In such a machine take the current vertex $x$ and choose $b\ne a$. Appending $(ba)^j$ for a large multiple of the order of that permutation returns to the same slot. Choose $2j>|x|$ so the reduced result ends in $a$. Deleting direction $a$ there gives an outward cone identical to the one that failed lookup, a contradiction.

## A missing cone forces growth

For $k=2$ unbounded size implies $N(H)=\Theta(H)$. The upper bound is $1+2H$. To compare any candidate with the reference, augment both by a filter tracking the last letter, the start or permanent rejection of a repeated letter. Return a common special color on rejection. If not exact, the two augmented machines have a distinguishing word shorter than the size of their disjoint union, at most $(k+2)(N(H)+|Q|)$ for an optimum candidate. This follows by refining the color partition until stable. The distinguishing word must be reduced and longer than $H$.

For $k\ge3$ failure implies

$$
N(H)=\Omega((k-1)^{H/2}),\qquad N(H)\le |B_H|=1+k\sum_{i=0}^{H-1}(k-1)^i.
$$

To see this, the failed cut at $x$ must remove a child $y$, since removing the parent always leaves an outward cone. The missing cone differs from every outward type through some common finite depth $D$. Viewed from $y$, this is the branch toward the parent. At a descendant $z$ at distance $r$ below $y$, the branch toward its parent differs from every outward type through depth $D+r$. Induct down the path. Each next reverse cone contains the preceding one a single step in, while every child of an outward cone is outward. The other branches at $z$ are all outward.

Thus a view of radius $D+r+1$ at $z$ singles out its incoming letter. If $H\ge |y|+D+2r+1$, two such descendants reaching the same slot must have the same incoming letter. Applying it puts their parents in the same slot. Repeating to $y$ recovers the entire path. All $(k-1)^r$ descendants require distinct slots. Taking the largest admissible $r$ gives the bound.

## Both exponential rates occur with just two colors

**Green only at home.** For $k\ge2$ require green only at the empty reduced word. Then

$$
N(2r)=|B_r|,\qquad N(2r+1)=|B_r|+(k-1)^r.
$$

All vertices of $B_r$ need distinct slots. If two coincide, reversing one path after the other gives a nonempty reduced return through $2r$. Conversely the ball with missing directions fixed has no such return. Before a reduced walk can turn back it must reach the boundary and take a missing direction, costing at least $2r+1$ steps in total to return.

For odd radius, each letter has $(k-1)^r$ missing directions on the boundary, one when $r=0$. For each such command the target must lie outside $B_r$, since otherwise following its reverse access path gives a return through $2r+1$ with nonempty reduction. Targets of the same command are distinct. Match each letter's deficits bijectively to the same fresh red slots. A reduced return now needs at least $2r+2$ steps. The opening challenge is $k=3,r=1$ at odd radius.

**Green on cyclic successors.** Number buttons modulo $k\ge3$. Report green just when the final two letters of the reduced input are $i,i+1$ for some $i$. This requires only finite memory on reduced words. All vertices of $B_{H-1}$ need different slots for $H\ge1$. Otherwise cancel the common suffix of two coincident paths by applying the inverse permutation to both slots. This infers a coincidence at the two shorter prefixes. Run the distinguishing test from those prefixes directly. If only one path remains nonempty, append the successor of its last letter to distinguish it from the root. For two distinct last letters $i,j$, at least one of $i+1,j+1$ lies outside $\{i,j\}$. Appending that letter distinguishes the paths. These tests stay within the horizon. Thus $N(H)=\Theta((k-1)^H)$. The bounds do not classify all intermediate rates.

## Relation to earlier work

[Kim and Lim, Theorem 1](https://arxiv.org/pdf/1212.3064#page=5) characterize periodic colorings of a regular tree by bounded complexity of colored balls up to tree isomorphism. Our views preserve every button name. We also count the finite slots needed around a **single** start, allowing different residual radii at different vertices.

The tree is the Cayley graph of the free product of $k$ groups of order two. The finite-rule hypothesis means the color classes are rational subsets, consistent with [Carvalho and Silva, Corollary 3.13](https://arxiv.org/pdf/2410.20412#page=11) on geodesic languages in virtually free groups. A finite exact realization means every color class is recognized by a finite group quotient. Indeed take the finite permutation image in one direction and the product of all recognizing quotients in the other.

Decidability alone can also be deduced from [Silva, Corollary 4.8, crediting Sénizergues](https://www.numdam.org/article/ITA_2004__38_1_49_0.pdf#page=15) on free groups. Fix a letter $a$. The even subgroup is free on $x_b=ba$ for $b\ne a$, since substituting $b=x_b a$ leaves just $a^2=1$ and $a x_b a=x_b^{-1}$, the semidirect product presentation. Rewrite any word into the free part followed by its parity bit by tracking parity and outputting $x_b$ or $x_b^{-1}$ for each $b\ne a$. Thus each color class yields two rational subsets of the free subgroup. Recognizability restricts to these subsets and conversely finite-index recognizing kernels there have a common finite-index normal subgroup in the whole group by intersecting their finitely many conjugates. The direct cone test additionally returns a minimal exact device or a specific obstruction that proves growth. No priority claim is needed for the decision problem.

The [extremal calculation](flip_peak.md) determines how often the entire ball is necessary, including a single rule attaining that cost at every sufficiently large radius.

## Verification

Use `compile_ball(letters, colors)` for a complete dictionary keyed by reduced words. For a deterministic reference `Machine` from the permutation compiler, use `through(rule, H)` for a finite radius or `global_cover(rule)` for all radii. The latter returns `None` exactly in the unbounded case.

```text
python -B lab/flip_colors.py 3
python -B lab/test_flip_colors.py
```

The [tests](../../lab/test_flip_colors.py) enumerate involutions independently of folding and compare both color minima on all 128 binary tables for two letters through radius three and all 1,024 for three letters through radius two. Each smaller machine embeds in the full ball's slot budget by fixing unused slots. The enumeration renumbers the first neighbors by order of appearance and discards slots unobserved through the radius, since their incidences can be fixed on the frontier.

For two buttons the full tree is a line. The tests compare cone closure against periodicity for 2,187 rules with three states, start 0 and one green state. Each two-step transition enters a cycle within three iterations, with period dividing six. Hence the two tails each repeat after twelve edges. An exact device makes the full line periodic with some even period, so the twelve-shift must then hold everywhere by translating into one tail. Conversely a twelve-periodic line wraps onto a twelve-slot alternating cycle. The test checks this shift across the join and both tails. These are model checks, with no physical trial or formal proof assistant verification.
