# When the legal grid captures every continuous route

**Mathematical result.** For the slider model below, the continuous legal space strongly deformation retracts onto the cubes with legal corners. Every legal motion between integer states can be deformed into that complex with its endpoints fixed. The retraction fixes *every point* of the complex throughout the deformation. It can change the distance traveled. Any of the coordinates may be [a wheel instead of a slider](#wheels-as-well-as-sliders).

The [crossbar construction](crossbar.md) concerns realization. Here we assume the sliders are independent coordinates except for the stated collision sets. We prove a result about the resulting configuration space.

## From collisions to cubes

Take a finite box $B=\prod_{a=1}^n[0,m_a]$, with positive integer $m_a$, in units of station pitch. A grid cell is a product of closed unit intervals and integer singletons. A forbidden pattern $f$ specifies a nonempty set of coordinates $A_f$ and one integer position $q_{fa}$ for each participating coordinate. There are finitely many patterns. A grid vertex is forbidden exactly when it matches an entire pattern. Let $K$ be the union of the grid cells with all vertices legal, including lower-dimensional faces.

A pair of crossed sliders gives patterns with two participating coordinates. For example, a rectangular collision at $(i,j)$ removes all configurations satisfying both $|x-i|<\alpha$ and $|y-j|<\alpha$. The common-radius result holds for **$1/2<\alpha\le1$** with these strict collision inequalities. Use $\alpha<1$ for positive separation from the neighboring integer.

### Unequal bump errors

For each pattern and each participating coordinate allow a separate forbidden interval $(l_{fa},r_{fa})$ containing $q_{fa}$ and containing no other integer. A pattern collides when all its intervals apply. In every axis cell $[k,k+1]$ choose one pivot $c_{ak}$ satisfying

$$
\max\big(\{k\}\cup\{l_{fa}:q_{fa}=k+1\}\big)
<c_{ak}<
\min\big(\{k+1\}\cup\{r_{fa}:q_{fa}=k\}\big).
$$

The extrema use **all patterns involving that axis**, including interactions with different other sliders. One shared pivot is essential to this construction. It may differ between cells. Strict overlap suffices even when individual intervals reach less than half a pitch on one side. With independent bounded errors use the most restrictive possible endpoints for the overlap test and check the widest intervals for neighboring integer exclusion.

For example, with center errors of magnitude at most $e$ and half-widths in $[a_-,a_+]$, midpoint pivots work if $a_- - e>1/2$ and $a_+ + e<1$. These inequalities are sufficient. The theorem also permits collisions including their boundary when the inclusion and exclusion conditions below hold.

## Theorem with general collision shapes

Fix one pivot inside each unit interval on each axis. Write $J_a(q)$ for the closed interval from the pivot immediately left of $q$ to the pivot immediately right. Use the box endpoint on a missing side. For pattern $f$, let $F_f$ be its forbidden set in its participating coordinates, clipped to their travel box. Set

$$
X=\{x\in B:x_{A_f}\notin F_f\text{ for every }f\}.
$$

Assume the following conditions for each pattern.

1. **Inner coverage.** $F_f$ contains the entire closed box $\prod_{a\in A_f}J_a(q_{fa})$.
2. **Outer exclusion.** $F_f$ is contained in $\prod_{a\in A_f}(q_{fa}-1,q_{fa}+1)$.
3. **Convexity inside cells.** Its intersection with each closed unit box in those coordinates is convex, possibly empty. The set itself may be open or closed.

Then $K\subseteq X$ and there is a strong deformation retraction of $X$ onto $K$. Rectangular collisions with the pivot inequalities above satisfy all three hypotheses.

### Proof

A point belongs to a unique smallest grid cell. At an integer coordinate take the singleton, elsewhere take the enclosing unit interval. If the point collides, outer exclusion puts every specified integer among the endpoints of its corresponding factor. A vertex of this smallest cell then matches the pattern. This proves $K\subseteq X$.

**Measure how far a cell is from being legal.** On each axis let $\phi_a$ fix every integer and send every pivot to its cell midpoint, interpolating linearly on each side of the pivot. Put

$$
h_{fa}(x)=\max\big(0,1-|\phi_a(x_a)-q_{fa}|\big),
\qquad
d(x)=\max_f\min_{a\in A_f}h_{fa}(x)
$$

with empty outer maximum zero. These functions are continuous. A hat $h_{fa}$ is positive exactly when the specified integer belongs to the corresponding factor of the smallest cell. Consequently $d=0$ exactly on $K$. If $d\ge1/2$, every participating coordinate for some pattern lies in its closed interval $J_a(q_{fa})$. Inner coverage forbids that point. Thus $0\le d(x)<1/2$ on $X$.

**Expand from the pivots.** For $x\in X$ and $s\in[0,1]$ take the common factor $\lambda=(1-2s\,d(x))^{-1}$. In each cell $[k,k+1]$ containing $x_a$, set

$$
H_s(x)_a=\operatorname{clamp}_{[k,k+1]}
  \big(c_{ak}+\lambda(x_a-c_{ak})\big).
$$

Clamping replaces values beyond either end by that endpoint. Since $\lambda\ge1$, integer coordinates remain fixed whichever incident cell is used. The continuous formulas on the finitely many closed cells agree on overlaps. They start at the identity and fix $K$ for all $s$.

**The motion stays legal.** Fix an initial point and one pattern. In its participating coordinates the motion stays in a single closed unit box. Suppose at some factor $\lambda_*\ge1$ it belongs to $F_f$. Outer exclusion forces the specified integers to be a corner of this box.

Split $[1,\lambda_*]$ at the finitely many factors where additional coordinates reach endpoints. On one resulting interval $[u,v]$ the coordinates already clamped are constant. The others follow affine rays from their pivots. If the point at $v$ belongs to $F_f$, every constant endpoint must equal its specified integer by outer exclusion. Form $p$ by taking those constant endpoints and the pivots in the other coordinates. This puts $p$ inside the inner box, hence in $F_f$. For the projected motion $z$ we have

$$
z(u)=(1-u/v)p+(u/v)z(v).
$$

Cellwise convexity gives $z(u)\in F_f$. Work backward through the intervals. This would put the initial point in $F_f$, a contradiction. This argument also covers simultaneous clamping and contact exactly at a clamping time.

**The final point is in the complex.** In normalized cell fraction $t=\phi_a(x_a)-k$, the final formula becomes

$$
t\longmapsto \operatorname{clamp}_{[0,1]}
       \left(\frac{t-d(x)}{1-2d(x)}\right).
$$

Indeed expansion stays on the same side of the pivot, where $\phi_a$ is affine until clamping. For each pattern at least one hat is at most $d(x)$. If it is already zero, the specified integer stays outside that coordinate's smallest cell. Otherwise the fraction lies within $d(x)$ of the endpoint **opposite** the specified integer and moves exactly to that opposite endpoint. Either way the new hat is zero. Thus $d(H_1(x))=0$, completing the proof. ∎

The same formula works simultaneously for every fixed perturbation obeying the same pivots and the same pattern list. It therefore also retracts the intersection of their legal spaces onto $K$.

## What breaks the conclusion?

**Touching intervals.** On $[0,1]\times[0,2]$ forbid the pairs $(0,1)$ and $(1,1)$ with the open rectangular rule of common radius $\alpha$. For $0<\alpha\le1/2$ the line $x=1/2$ joins the bottom and top. The legal cubical complex consists of two disconnected horizontal edges. Thus the strict lower threshold is sharp for a uniform guarantee under the open collision rule. For $\alpha<1/2$ the passage also works with closed collisions.

**Rounded corners.** For a circular open collision disk at an integer pair, midpoint pivots require $\sqrt{2}/2<r\le1$. More generally the disk must contain its closed pivot box and avoid the neighboring integer lines. At radius $0.6$ the projections on both axes have half-width greater than $1/2$, yet four such disks at the corners of the unit square leave its center legal while the grid has no legal vertex. Even equality at $r=\sqrt2/2$ leaves the center legal for open disks. Axis projections alone do not establish inner coverage.

**A second obstruction inside a cell.** In the unit square use the forbidden corner $(0,0)$ and put $m=\max(x,y)$. Forbid $m<0.6$ and $0.7<m<0.8$ together as one set. It satisfies inner coverage and outer exclusion for midpoint pivots. The extra band breaks convexity and separates a legal inner region from the connected top and right grid edges.

## Wheels as well as sliders

**The theorem holds when any axis is a circle with at least two stations.** A wheel with $m\ge2$ clicks a turn has the coordinate circle $\mathbb R/m\mathbb Z$ and the cells $[k,k+1]$ with $k$ taken mod $m$. Read $J_a(q)$ and $(q-1,q+1)$ as arcs, and $|\phi_a(x_a)-q|$ as distance round the circle. The pivots and the three conditions stay as they are.

The proof carries over because each step takes place inside one closed cell. For $m\ge2$ the two ends of a cell are different stations, so a cell is still an ordinary unit interval. A specified integer is an end of the smallest cell exactly when the point lies in its open arc $(q-1,q+1)$. The expansion formulas agree at every station, also where the circle closes. Two cells that meet share a vertex, so reachability by unit edges follows as below. With a single station the two ends coincide and no collision set meets the conditions.

**When does a notched wheel qualify?** Let a tooth slide parallel to the axle past a wheel whose rim has the same outline at every height. Measure angles in clicks. If a tooth is $w$ wide and a single notch is $n$ wide, a solid click blocks the tooth up to $1-(n-w)/2$ on either side. Midpoint pivots work when the play $n-w$ is positive and less than one click. Along the axle, half the sum of the thickness of tooth and wheel, divided by the tooth spacing, must lie strictly between one half and one. Teeth 5 mm tall, wheels 6 mm thick and a spacing of 6.5 mm give 0.846.

`test_wheels` in [`test_crossbar.py`](../../lab/test_crossbar.py) compares the continuous space with the whole steps on 75 random mixtures of lines and circles. At radius 3/4 the components and the Euler numbers always agree. At radius 1/2 some do not.

**This covers parts moved separately.** It says nothing about one action that moves several parts to their stops, such as turning a toy over so that every loose bar falls. A wheel halfway between two clicks holds a bar when either click would hold it. It can therefore hold two bars that no single click holds together, and a flip can end in a position no whole click gives. [Hourglass](../puzzles/puzzle_ideas_turning.md#hourglass) shows both sides. With wheels allowed to rest halfway its shortest solution stays at 14 moves. If a wheel can also be spun past a click before a bar drops, it falls to 11, while either freedom alone leaves it at 14. These figures come from one program, [`hourglass_half.py`](../../lab/engine/search/hourglass_half.py). A detent that never rests between clicks removes the shortcut.

## Reachability, loops and cost

For integer endpoints, reachability in $X$ agrees with connectivity by legal unit edges. Each retained cube connects its vertices by edges, and intersecting grid cubes share a face. In a finite complex the unions belonging to different edge components are disjoint closed sets. The higher-dimensional cells matter for loops. An unblocked square fills its boundary cycle.

**Travel can be strictly cheaper off the grid.** In $[0,2]^2$ forbid the open square centered at $(1,1)$ with half-width $1/2<\alpha<1$. Go from $(0,1)$ to $(2,1)$ and charge total variation of both coordinates added together. Every path crosses $x=1$, so it needs vertical travel at least $2\alpha$ and horizontal travel at least two. A rectangular detour along $y=1-\alpha$ attains $2+2\alpha$. The retained complex is the outer boundary, where the minimum is four. The retraction preserves path classes relative to retained endpoints. It gives no general equality of travel, time, action counts or observed histories.

## Related results

[Abrams and Ghrist, *State Complexes for Metamorphic Robots*](https://arxiv.org/pdf/cs/0307004#page=5) attach cubes for collections of commuting moves. [Prue and Scrimshaw, *Abrams's Stable Equivalence for Graph Braid Groups*](https://arxiv.org/pdf/0909.5511#page=3) prove a deformation retraction for configuration spaces of points on sufficiently subdivided graphs. Here the coordinates range independently over intervals and collision sets remove prescribed neighborhoods of integer patterns. [Alpert and coauthors, Theorem 3.5](https://arxiv.org/abs/2010.14480), retract the placements of unit squares in a rectangle onto the whole placements and the slides between them. The explicit formula above uses those geometric hypotheses directly. No general claim about arbitrary configuration spaces or historical priority follows.
