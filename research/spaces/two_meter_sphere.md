# Two travel limits and holes of arbitrary dimension

Move one point inside a closed three-dimensional ball-shaped maze. Count only total travel in $x$ and $y$. Height $z$ is free, even if the point reverses infinitely often. With five gates and limits **$(176,12)$**, the space of timed solutions has the homotopy type of $S^3$. At **$(178,12)$** it is contractible. The sphere also occurs throughout an open set of limits.

The [solid construction](../universal/solid_surface.md) uses three ordinary coordinate meters for these spheres and extra projections for general finite complexes. Here **two ordinary meters** give all simplex skeletons and their inclusion maps. The same proof gives weighted threshold complexes. It leaves open what arbitrary two-meter solids or a single meter can realize.

## A solid with two kinds of gates

Fix $n\ge2$, $H=n+1$, $M=3H$ and $g(y)=\max(0,y-1)$. The point starts at $(0,0,0)$ and finishes at $(0,0,4n)$. A gate of center height $a$ uses the closed height interval $[a-1/2,a+1/2]$, clipped to $[0,4n]$.

* **Reset gates** at heights $4i$, $0\le i\le n$, have square section $[-1,0]^2$. Nothing resets in the meters.
* **Peak gates** at heights $4i+2$, $0\le i<n$, have section
  $$
  0\le y\le H,\qquad M-g(y)\le x\le M+1 .
  $$
  Raising $y$ here can reduce the required $x$ excursion. The first unit buys no reduction.
* Fill each intervening closed height interval with a room of section $[-1,M+1]\times[-1,H]$. At a shared height the entire room face is legal.

Splitting each peak at $y=1$ gives $5n+1$ full-dimensional rational convex polytopes. The interior is connected through open patches of the joining faces. The solid is homeomorphic to a closed 3-ball. Each gate is a prism over a polygonal disk. Consecutive prisms or rooms meet along a boundary disk, with no other intersections. Gluing two balls along such a disk gives a ball. Indeed the complementary closed disk on each boundary sphere exists by [Jordan–Schönflies](https://www.math.stonybrook.edu/~mlyubich/Archive/Topology/Jordan.pdf). Map the two boundary spheres onto the boundaries of two half-balls, agreeing on the shared disk, then extend the boundary maps over the balls by coning. Iterate in height order.

Allow all continuous paths on $[0,1]$ inside this solid, with contact and waiting. Use the uniform topology. Give total coordinate variations the caps
$$
V_x\le 2(nM-c),\qquad V_y\le 2B,\qquad
0<c\le H,\quad 0<B\le H .
$$
Turn up the first physical limit by lowering $c$.

**Theorem.** The solution space is homotopy equivalent to the geometric realization of
$$
K_{B,c}=\{F\subseteq\{0,\ldots,n-1\}: |F|\le B-c\}.
$$
If no nonempty face qualifies the solution space is empty. A single comparison map works simultaneously for all these limits.

## The weights of a path

Clamp both horizontal coordinates below at zero by straight interpolation. This is legal in each room and reset, and nothing changes in peak interiors. Positive part is 1-Lipschitz, so neither variation exceeds its original value. Write $x,y$ for the clamped coordinates.

Stage $i$ lies between heights $4i$ and $4i+4$. Let $x_i,y_i$ agree with $x,y$ in that stage, and be zero elsewhere. The operation is continuous in the path. One can multiply by a fixed continuous height cutoff that changes from zero to one and back inside the reset slabs where both coordinates already vanish. Write
$$
X_i=\max_t x_i(t),\qquad u_i=\max_t y_i(t).
$$
Variations add over the stage functions, even with infinitely many reset visits. The triangle inequality gives one direction. For the other, combine finite partitions for the separate functions. Between consecutive samples in different stages with nonzero coordinates insert a reset sample of value zero. On this refinement every increment of the full coordinate has magnitude equal to the sum for the separate functions. Take suprema.

Each stage function starts and finishes at zero. A required peak crossing gives $X_i\ge M-g(u_i)$. Thus
$$
2\sum_i u_i\le V_y,\qquad
2\sum_i (M-g(u_i))\le 2\sum_i X_i\le V_x.
$$
The weights belong to
$$
U_{B,c}=\{u_i\ge0:\ \sum_i u_i\le B,\quad \sum_i g(u_i)\ge c\}.
$$

Conversely put
$$
\lambda_i(z)=\max(0,\min(1,3/2-|z-(4i+2)|)).
$$
At height $z$ use the horizontal point
$$
\sum_i\lambda_i(z)\,(M-g(u_i),u_i),\qquad z(t)=4nt .
$$
This path waits horizontally through each gate and joins consecutive positions by straight strokes in the rooms. It is legal, achieves both lower bounds for the given weights and extracts back to $u$.

## Straightening every affordable path

The difficulty is that maxima in $x$ and $y$ need not coincide, and a visit to a gate can be interrupted by retreats. In particular, picking a first arrival time would require a continuity argument. The following construction uses extrema over closed time intervals instead.

**A large excursion cannot be split.** Set $\alpha=H+1$ and $\beta=2H$. In any stage there cannot be two readings $x_i>\alpha$ separated by an $x_i=0$. Otherwise that stage spends more than $2(X_i+\alpha)$, by counting the excursion attaining the maximum and at least one other large excursion. Yet the total spare $x$ travel above $2\sum_i X_i$ is at most
$$
2\left(\sum_i g(u_i)-c\right)\le 2H .
$$
This contradiction uses only the cap range. Small false starts remain legal.

Form a continuous time profile for each stage:
$$
A_i(t)=\min\left\{\max_{s\le t}x_i(s),\ \max_{s\ge t}x_i(s)\right\},\qquad
\theta_i(t)=\max\left(0,\min\left(1,\frac{A_i(t)-\alpha}{\beta-\alpha}\right)\right).
$$
Each profile rises weakly to one and falls weakly to zero. A visit strictly inside a peak slab forces $x_i\ge M-g(H)>\beta$, so $\theta_i=1$ throughout every such visit and between them. When $\theta_i(t)>0$ there are values $x_i>\alpha$ on both sides, allowing equality of the times. The preceding argument forces $x_i(t)>0$. Thus positive profiles are confined to their own stages outside open reset slabs and cannot overlap.

**First gather the maxima.** Keep height fixed. Interpolate the horizontal path to
$$
\sum_i\theta_i(t)(X_i,u_i).
$$
On an open peak slab this increases both coordinates weakly, so the entire segment stays in its upward-closed section within the room bounds. On an open reset slab the horizontal point stays at zero. At every other height the room is convex. The target variations are $2\sum_i X_i,2\sum_i u_i$ since each profile has one rise and fall. Variation is convex under pointwise interpolation.

**Then lower the peaks.** Replace each $X_i$ by $M-g(u_i)$ by linear interpolation with the time profiles fixed. Now every open peak visit already has $y=u_i$, making the decrease legal all the way to its required boundary. Both caps are respected. Doing these two operations in order avoids interpolating across a nonconvex corner of the peak.

**Remove height reversals.** With these new horizontal positions fixed, move height linearly from $z(t)$ to $R(t)=\max_{s\le t}z(s)$. Check every height between them.

* If the interval contains an interior height of peak $i$, the original path visited that height before or at $t$ and visits it again at or after $t$, by the fixed endpoints. Hence $\theta_i(t)=1$.
* If some $\theta_i(t)>0$, the original height is within stage $i$ outside the open resets. The running maximum cannot have entered the following open reset. To do that earlier the path must have crossed peak $i$, with profile one, then reached the reset, with profile zero. The profile cannot rise again. Thus whenever the interval contains an open reset height, all profiles are zero.

This proves legality during the whole change. There is no height charge. With height now nondecreasing, interpolate each $\theta_i(t)$ to $\lambda_i(R(t))$. The profiles agree on open gate visits and the rooms allow the interpolation. Each target profile has the same single rise and fall, so convexity again controls both bills. Finally replace $R(t)$ by $4nt$ by interpolating nondecreasing clocks along the canonical path.

All operations are continuous for uniform distance. In particular running maximum and future maximum change by at most the uniform change of their input. The homotopy uses the original extracted weights throughout. It need not keep the maxima of every intermediate path fixed. Its endpoint is canonical realization after extraction, proving the two maps are homotopy inverses at all budgets.

## Trimming and stable limits

Send $u$ to the simplex point
$$
T_i(u)=\frac{g(u_i)}{\sum_j g(u_j)}.
$$
The denominator is positive. For $S=\{i:u_i>1\}$ we have $c\le\sum_i g(u_i)=\sum_{i\in S}u_i-|S|\le B-|S|$. Hence $T(u)$ lies in $|K_{B,c}|$.

Conversely send a simplex point $v$ supported in an allowed face $F$ to $Bv$. The gain is at least $B-|F|\ge c$. Straight interpolation from $u$ to $BT(u)$ stays affordable. On $S$ the sum of coordinates minus $|S|$ interpolates between two numbers at least $c$ and is always a lower bound for total gain. On the complex, interpolation from $v$ to $T(Bv)$ stays in its original supporting face. This proves the theorem. Although scaling by $B$ uses the chosen budget, the forward map from paths through extraction and $T$ is independent of both limits and commutes exactly with inclusions.

For $n-1\le B-c<n$ the complex is the boundary of the $(n-1)$-simplex, giving $S^{n-2}$. At $B-c\ge n$ the simplex fills. For $n=5$ the limits $(177,11.5)$ give $B-c=4.25$. Changing each limit independently by less than $1/4$ keeps the sphere. This is stability of the homotopy type under changes to the **two global limits** on the same exact housing.

### Unequal entry costs

Use any rational $0<a_i<H$ and replace 1 in the gain at stage $i$ by $a_i$. Split its peak at $y=a_i$. Every compulsory peak still requires $x>2H$, so the same proof works, replacing face cardinality by $\sum_{i\in F}a_i$. The resulting complexes are weighted threshold complexes. This prescription cannot realize two disjoint edges with no crossing edge on those four vertices. If both pairs fit the threshold, at least one crossing pair does too by adding their costs. This limitation concerns the prescription only.

## A box of positive volume and a sharp height limit

The point motion can be realized exactly by translating a rectangular box. Keep its orientation fixed. Let $S$ be the constructed solid, and give the box
$$
P=[-a,a]\times[-b,b]\times[-r,r]
$$
any positive half-widths. Use the larger housing $S+P$, the set of sums of a point of $S$ and a point of $P$. It is the union of the sums with the individual convex polytopes. **The legal box centers are exactly $S$ if and only if $r<1/2$.** This is a stepped version of the [probe tip argument](../universal/probe_tips.md) with no slope bound at the jumps.

The forward inclusion $q\in S\Rightarrow q+P\subseteq S+P$ is immediate. A legal center must fit the global coordinate bounds of $S$, by comparing coordinate extremes. Thus a spurious center could only violate a reset or peak section. Write $s$ for the height of the gate center. For such a point $q=(x,y,z)$ we have $|z-s|<1/2$. Inspect the horizontal slice of its box at the height $w$ in $[z-r,z+r]$ closest to $s$. Then
$$
|w-s|+r=\max(|z-s|,r)<1/2.
$$
Any point of $S$ that could contribute to the housing at height $w$ must be strictly in that gate's height band. The box slice must therefore fit the gate section expanded horizontally by the same rectangle. For a rectangular bound compare extremes. For a violated peak condition $x<M-g(y)$, use the slice corner $(x-a,y-b)$. Any contributing point would have coordinates $x'\le x,\ y'\le y$, impossible by monotonicity of $g$. This excludes every spurious center, including at the half gates at the start and finish.

Conversely, let $r\ge1/2$. Put the center at $(0,0,2)$ in the first peak. Every height of its box is within $r$ of one of the two adjoining room faces at $3/2$ and $5/2$. Both faces contain the horizontal origin. Their expansions cover the whole translated box, although its center violates the peak constraint. The equivalence thus fails at equality. Below this cutoff all reference trajectories are preserved, so the two travel limits and the maps between solution spaces need no adjustment.

## Reproduce

Run **python -B lab/test_two_meter_sphere.py**. The [rational checker](../../lab/test_two_meter_sphere.py) clips full segments against convex cells. It checks all 31 nonempty supports at five gates, rejects the axial shortcut and exercises a path with negative coordinates, repeated peak crossings and reset retreats. It samples each deformation after inserting the breakpoints of the running maxima and clipped profiles. It also checks coverage at the spurious box center on both sides of the height cutoff and at equality. The analytic argument handles arbitrary continuous motions between the sampled cases.

The ball statement concerns the center region $S$. It means a region homeomorphic to a ball, whose cross-sections can be nonconvex. These ideal contact models do not cover wall errors, free rotation of the box, friction, fabrication, player trials or a Lean verification.
