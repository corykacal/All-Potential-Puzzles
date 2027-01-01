# A shared controller with no prescribed joints

**Two loose moving solids and one connected enclosure suffice for any finite system of partial injections.** One solid is a controller, the other remembers the state. When the state has $r$ separately specified displays we can instead use $r$ followers, keeping the same controller. Every moving part may translate and rotate in three dimensions. Only solid interference limits its motion.

Starting at a registered seat, the controller's exposed post alone decodes every play between seats. The player may twist the parts, move them simultaneously, stop halfway or back out. Every legal signed word has a positive-clearance realization with the same controller trajectory for every input on which the word works. Minimum metered travel is exactly proportional to shortest signed word length. These conclusions survive a specified nonzero shape tolerance.

This removes the planar guide assumption of the [shared plate](lane_plate.md). It does not require spontaneous following. The player can manipulate every body independently. Cost is travel of the specified marker, excluding force, time, and travel of other parts. The enclosure supplies the reference frame. It can be held fixed or the entire puzzle can move, in which case all observations are relative to that frame.

## What to build

Use the [lane drawings](lane_plate.md#drawing-the-tracks) for $r\ge1$ displays with at most $n$ readings each and $k\ge1$ commands. Each command acts by a partial injection on every display, and its inverse is also available. Write

$$S=12(n+1),\quad L=12n+4,\quad M=(2k-1)S,\quad \delta=1/8.$$

The nominal translations needed for the exact plays are the boxes

$$I_0=[0,L]\times[0,M]\times\{0\},\qquad
I_i=\{0\}\times[0,4n]\times[-4n,0]\quad(1\le i\le r).$$

These are design data, **not** restrictions on play. Build the [relative rods](relative_rods.md) on the larger boxes used there and in the lane drawing, allowing one unit extra in both directions of the two moving coordinates. For follower $i$ with $s_i$ track segments the grid pitch is $h_i=\delta/(384s_i)$. We use two properties of this core.

1. Exact track motions have clearance at least $2h_i$ at each paired rod field.
2. If nominal relative displacement is at least $\delta$ away from the drawing, one paired field has tip cubes of radius $h_i$ whose centers differ by at most $h_i/2$ in sup norm.

Choose $D\ge10$ bounding the sup norms of padded translations. Take the common spacing parameter $B>D+10$ of that construction large enough for all its grid centers. To shorten the lever arms, arrange the fields in a grid instead of a single row. Write $f_i$ for the number of fields for follower $i$, reserving a blank field if necessary. If its displacement box has largest side $\Delta_i$, then $f_i\le(\Delta_i/h_i+3)^3$. Set

$$F=\sum_i f_i,\qquad w=\lceil\sqrt F\rceil.$$

Use $w$ rows, with field origins on a horizontal grid of pitch $100B$ starting at $(0,0)$. Give each follower $\lceil f_i/w\rceil$ consecutive columns, filling from the first row, and leave a blank column between followers. This uses at most $w+2r$ columns. Every pair of fields is separated along at least one horizontal axis, which is all the rod proof requires. The controller's backing is centered at height $-20B$ and the separate follower backings at $20B$. All backings are rectangular with thickness $B$, spanning their required field centers with $30B$ margins in both horizontal coordinates.

### One ring on each body

Add a square annulus to each moving solid at reference center $o_i=(0,0,z_i)$ with

$$z_0=-30B,\qquad z_i=(30+10(i-1))B\quad(1\le i\le r).$$

At zero translation it occupies

$$R/2\le\max(|x|,|y|)\le R,\qquad |z-z_i|\le1.$$

Each follower gets a vertical post of square half-width $1/4$ through the first field center of its own backing, at horizontal coordinates $(a_i,0)$. It runs from the backing midplane up to $z_r+8B$. A radial bridge of half-width and half-thickness $1/2$ at $x=a_i,z=z_i$ runs from $y=-1/2$ to $3R/4$, joining that post to its ring. The controller has the same bridge at its own level and a post at the first field center on the lower backing, running **down** from that midplane to $z_0-8B$. These joins have positive volume. The ends are handles. Use a reference marker on the axis of each post one unit in from its outer end.

Take $C\ge D$ bounding the sup distance from each $o_i$ to every point of its original rod core and its post. For instance $C=120B(w+2r+1)$ suffices, independently of $R$. Put

$$h=\min_i h_i,\qquad \eta=h/100,\qquad \sigma=\eta/16,\qquad
R\ge 100 DC/\eta.$$

All dimensions can be rational. This deliberately generous choice makes the error at any core point small even after multiplying an angular error by the length of its lever arm.

### One fixed solid

Use an outer box with horizontal bounds $\pm(R+3B)$ and vertical interval $[z_0-4B,z_r+4B]$. Remove the open central shaft $\max(|x|,|y|)<R/3$ straight through both ends. At each ring center remove the open interior of the rectangular tray

$$o_i+([-R,R]^2\times[-1,1])+I_i+[-\eta,\eta]^3.$$

The shell has connected interior. Thick walls run the full height, and the shelves between trays meet them all around. The shaft is open for the core and posts. Although the trays are all horizontal, their free dimensions differ. In particular each follower has vertical room but almost no extra room along the first horizontal axis.

**Feature count.** For $q=r+1$ moving bodies, the added moving material uses $6q$ boxes, four per annulus, one bridge and one post. The enclosure is a union of at most $8q+4$ boxes. Slice at every tray floor and ceiling. Each of the $2q+1$ resulting layers is a rectangular ring made of four bars. Adjacent layers meet across full wall patches. These counts exclude the original contact fields.

At the nominal translations with no rotation, the rings and bridges fit their own trays with clearance at least $\eta$ to the shell. The posts and core fit far inside the shaft because $C+D+1<R/3$. The moving rings are in disjoint height intervals outside the core. Posts pass through the other rings' holes. Bridges in the upper stack miss every other post by the first-coordinate separation of their backing groups. The controller post is on the opposite side of the core. Nothing new interferes with the exact track motions. All new interbody gaps on those motions exceed $\eta$ except that a tray margin may equal $\eta$.

## Why twisting cannot unlock a shortcut

For a nominal solid $A$ allow any rigid replacement containing its erosion by the closed sup ball of radius $\sigma$ and contained in its enlargement by the same ball. This applies to the enclosure as well. Use the same registered body coordinates and marker references. At the canonical orientations the original gaps lose at most $2\sigma$, leaving positive clearance. We prove the converse even when touching is allowed, forbidding only interior overlap.

Write the actual pose of any mover relative to the enclosure as

$$a\longmapsto o_i+t+U(a-o_i),\qquad U\in SO(3).$$

Here $t$ is the displacement of the **ring center**, and $U$ may change freely along the path. Use the sup norm and its induced matrix norm. In coordinates relative to $o_i$ take all eight points

$$(\pm(R-2\sigma),\ \pm(R-2\sigma),\ \pm(1-2\sigma)).$$

Each lies strictly inside the guaranteed material. Starting at a canonical seat, consider a possible first time that $\|U-I\|_\infty=1/8$ or $\|t\|_\infty=R/8$. Up to that time both horizontal coordinates of every marked corner have absolute value greater than $R/2$, by the triangle inequality. Thus no corner can pass through the central shaft. Each stays in its own tray enlarged by $2\sigma$. At a first exit from this enlarged box it would be inside the guaranteed shell material, since the other trays, the shaft and the outside of the shell are farther away than $2\sigma$. The wall and shelf dimensions give those gaps even at a tray edge. Interior overlap is impossible.

Let $u_{jl}$ be the entries of $U$. The half extent of these eight points in coordinate $j$ is

$$E_j=(R-2\sigma)(|u_{j1}|+|u_{j2}|)+(1-2\sigma)|u_{j3}|.$$

Containment gives $E_1,E_2\le R+2D$ and $E_3\le2D$. Consequently

$$|u_{31}|+|u_{32}|\le 3D/R,\qquad
u_{13}^2+u_{23}^2=u_{31}^2+u_{32}^2\le(3D/R)^2.$$

The diagonal entries are positive before a first exit. Put $v=|u_{12}|$. The first extent bound and $1-u_{11}\le v^2+u_{13}^2$ give

$$v-v^2\le \frac{2D+2\sigma}{R-2\sigma}+(3D/R)^2\le 3D/R.$$

Since $v\le1/8$, it follows that $v\le4D/R$, and likewise $|u_{21}|\le4D/R$. Each diagonal loss is at most $32D^2/R^2$ by the unit row lengths. Hence

$$\|U-I\|_\infty\le 9D/R,\quad
E_1,E_2\ge R-2\sigma-32D^2/R,\quad E_3\ge1-2\sigma.$$

The last inequality follows since every unit row has one-norm at least one. Comparing both extremes with the enlarged tray now puts $t$ within $\eta+4\sigma+32D^2/R<2\eta$ of $I_i$ in each coordinate. Both proposed first-exit thresholds are therefore impossible. All bounds hold throughout every continuous play from a seat, including arbitrarily many small alternating turns.

### What the exposed posts report

The displacement of each end marker differs from $t$ by at most $9DC/R<\eta$. The upper ends remain above the entire shell and the lower end below it by the chosen vertical margins. For the controller keep the marker's horizontal components and replace the vertical component by zero. For a follower keep its last two components and replace the first by zero. These projected translations lie in the original padded boxes and differ from $t$ by at most $2\eta$. Thus every nominal core point under the actual pose is within $3\eta$ of its location under the projected translation.

If a projected displacement violated a drawing by at least $\delta$, the offending tip centers would now have Euclidean separation at most

$$\sqrt3\,(h_i/2+6\eta)<2(h_i-\sigma).$$

But each rotated tip still contains the Euclidean ball of radius $h_i-\sigma$ about its actual center. The interiors must overlap, a contradiction. So every projected play satisfies the same lane inequalities as the [original decoder](lane_plate.md#why-unplanned-motion-cannot-cheat).

## What is preserved

Read $(x,y)$ from the controller's lower marker displacement. Between $x=1$ and $x=L-1$ the separated bands in $y$ identify one lane and prevent a change of strand. At the left end the tuple is fixed, and at the right end the command and output tuple are fixed. Successive full strokes in different lanes of one command implement its forward or reverse partial injection. Two identical lanes undo each other. This is the same extraction for simultaneous motions and for moves made by pulling a follower directly. Every signed word lifts by using the original translations and no rotation.

For seated endpoints with shortest signed word length $d$, the minimum variation of $x$ clipped to $[1,L-1]$ is therefore

$$2(L-2)d.$$

Unreachable endpoints remain unreachable. For raw horizontal travel one can instead start with $\delta=\rho/8$ for $0<\rho\le1$ and recalculate all dimensions. Clipping at $\rho,L-\rho$ gives $2(L-2\rho)d\le\inf V_x\le2Ld$. If there are $P$ tuple states, take $2P\rho<L$. Then $d<P$ implies $d=\lceil\inf V_x/(2L)\rceil$.

The homotopy retract of the subdivided graph also survives on the path components containing seats, by projecting the markers and then applying the old graph map. The canonical graph paths still lift. Distinct reduced walks therefore cannot be joined by continuously deforming a seated play with endpoints fixed. This does not exclude extra play components introduced by slack and rotations.

Using one follower for all states gives the stated two movers, at the price of writing the full state graph. If the controller must have the same **full pose** at every registered seat and the frame is fixed, two movers are minimal for more than one distinguishable state. With only the controller moving, all registered configurations would coincide. This lower bound does not cover encodings that allow the controller's orientation itself to store a state.

For example, one command exchanging two readings uses two moving solids and one enclosure. The drawing has 16 segments, $L=28$ and $h=1/49152$. The twelve added moving boxes and at most twenty enclosure boxes keep the exact exchange price of 52. The original grid of contact fields and the required ring radius can be enormous. Compact manufacture remains open.

Here is a scale check using the crude field count bound, without materializing the fields. The largest side of the displacement box is 48, from $y-p$ ranging over $[-10,38]$. This gives an upper bound of about $1.31\cdot10^{19}$ fields and one sufficient half-width of about $7.91\cdot10^{23}$ in the same units as the track drawing. Neither is a lower bound.

~~~python
from fractions import Fraction
from math import isqrt
from lab.lane_plate import compile_tracks, shortest
tracks = compile_tracks(((2, 1),))
assert len(tracks) == 16
assert len(shortest((tracks,), (1,), (2,))) * 26 == 52
h = Fraction(1, 8*384*len(tracks))
eta, sigma = h/100, h/1600
D, B = 37, 100
fields = (48//h+3)**3
w = isqrt(fields-1)+1
C = 120*B*(w+3)
R = 100*D*C/eta
assert eta + 4*sigma + 32*D*D/R < 2*eta
assert 3*(h/2+6*eta)**2 < 4*(h-sigma)**2
~~~

## Scope

The confinement argument is in the spirit of [Rimon and Blake's caging problem](https://doi.org/10.1177/02783649922066222), where a part can move inside a region without escaping. Here the dimensions give a uniform rotation bound for a family of spatial mechanisms. The exact interfaces remain the [relative displacement tracks](relative_rods.md). The stronger [no-extra-pockets theorem](exact_rods.md) uses ideal orientations and is not asserted for these loose parts.

The result starts from assembled seats and assumes rigid, calibrated bodies. It establishes geometric access for the posts and collision-free paths. It does not analyze assembly, grip sizes, forces, friction or deformation. No fabrication, human test or Lean verification is claimed.
