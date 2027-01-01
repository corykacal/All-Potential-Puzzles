# Reading every post height from one travel meter

Three posts of heights $2,3,5$ give a puzzle where loops of solutions appear at extra budget 3. At 5 **all the old loops die and new ones appear**. Counting loops separately at those settings can miss the replacement. Yet the first appearances of homology in successive dimensions and the final disappearance recover every height, even with repeated heights.

Use the [roof gate construction](roof_gates.md#the-grid-theorem). A fixed-orientation box translates through a sequence of rooms between marked positions. The solutions are all continuous timed motions under a vertical travel cap, with pauses, reversals and contact allowed. Use the uniform topology and the inclusion maps as the cap rises. For $n\ge1$ positive integer post heights set
$$
H=\sum_i h_i,\qquad D=12(2+H),\qquad V_z\le 2nD+2B,\qquad 0\le B\le H+1 .
$$
The grid theorem transfers this entire comparison to $Y_B$, the subcomplex of the unit cubical grid in $\mathbb R^n$ containing a cell exactly when the sum of the prices of its interval directions is at most $B$. Integer coordinates cost zero. Reorder the grid coordinates so $h_1\le\cdots\le h_n$. This does not require any physical rearrangement of rooms.

We compute the homotopy type of each component and all the maps on integral homology. The proofs also apply to the finite grid $Y_B\cap[-R,R]^n$ for any positive integer $R$. This truncation is a mathematical check and imposes no limit on winding in the original housing.

## The exact intervals

Write $h(\sigma)=\sum_{j\in\sigma}h_j$. Besides one permanent degree-zero generator, take the following list.

1. Choose $i\in\{1,\ldots,n\}$, and a nonzero integer $m$.
2. On the coordinates after $i$, choose any unit grid cell $c$, including a vertex. Write $\sigma$ for its set of interval directions.
3. Include one generator in degree $|\sigma|$ with lifetime
$$
\boxed{\quad [h(\sigma),h(\sigma)+h_i)\quad}.
$$
A representative is the oriented boundary of the box $[0,m]\times c$, with all coordinates before $i$ fixed at zero. Orient the first factor from zero to $m$, even for negative $m$. In degree zero this boundary is a difference of two vertices.

**Theorem.** The homology diagram is the direct sum of these interval diagrams over the integers. Each contributes one copy of $\mathbb Z$ throughout the interval, with identity maps inside and zero outside. The same splitting works with arbitrary coefficients. It is an explicit decomposition, so we need no finite-dimensionality assumption on the measured groups.

For a finite grid require the whole box to lie in $[-R,R]^n$. For fixed $i,\sigma$ the multiplicity is
$$
(2R)^{1+|\sigma|}(2R+1)^{n-i-|\sigma|}.
$$
There are $2R$ choices of $m$, $2R$ possible unit intervals per spanning axis and $2R+1$ possible coordinates per remaining vertex. In the full grid each listed type occurs countably infinitely often.

### A basis compatible with every budget

Use integral cellular chains of the whole grid with their usual product orientations. In one coordinate take the vertex $[0]$, vertex differences $[m]-[0]$ and oriented edge chains $[0,m]$ for all nonzero $m$. These are integral bases in degrees zero and one. An individual positively oriented edge from $j$ to $j+1$ is the difference of the two paths from zero, interpreting $[0,0]$ in degree one as zero. Independence in degree one follows by taking boundaries. All changes of basis preserve the filtration since each edge in one direction has the same cost.

Process coordinates from the first onward. In the first coordinate use that basis. Leave the later factors in the ordinary cell basis unless the first factor is the single vertex $[0]$. In that summand repeat with the next coordinate. This leaves the origin plus pairs, with earlier zeros suppressed,
$$
y=[0,m]\times c,\qquad v=([m]-[0])\times c .
$$
Replace $v$ by
$$
x=\partial y=v-[0,m]\times\partial c .
$$
The correction uses only retained $y$ chains. For every term an axis $j\in\sigma$ of price $h_j$ has been replaced by the earlier axis $i$ of price $h_i\le h_j$. Thus both directions of this triangular basis change preserve all budget subgroups, including at ties. The origin remains a cycle. Each pair now has $\partial y=x$ and $\partial x=0$, entering at the two stated prices. This proves the theorem simultaneously for all budgets. The origin gives the permanent summand, and the listed intervals alone describe reduced homology.

### The example

For heights $2,3,5$, the finite check with $R=1$ gives these multiplicities. The intervals also describe the full grid with infinite multiplicity.

| Degree | Extra budgets $B$ | Copies in the finite grid |
|---:|---|---:|
| 0 | $[0,2)$ | 18 |
| 0 | $[0,3)$ | 6 |
| 0 | $[0,5)$ | 2 |
| 1 | $[3,5)$ | 12 |
| 1 | $[5,7)$ | 12 |
| 1 | $[5,8)$ | 4 |
| 2 | $[8,10)$ | 8 |

At both 4 and 5 the full grid has countably infinite first Betti number. The inclusion induces the zero map in that degree. Every old component lies in a single plane parallel to axes 1 and 2, and the entire plane is filled at 5. So even the old loops themselves contract. The new cycles use axis 3. In physical units the baseline is 864 and these two settings are 872 and 874.

## Each component is a wedge of spheres

Fix $B$. Every axis with $h_i>B$ is frozen at an arbitrary integer. These values label the components exactly, since all remaining axis edges are available and each cell connects to a vertex. Let $a$ be the number of active axes. For a component use **the same list of intervals restricted to the first $a$ coordinates**, retaining only those alive at $B$. The component is homotopy equivalent to a wedge of one sphere of the indicated dimension per retained entry. The empty wedge is a point. There are no degree-zero entries in this restricted list.

**Proof.** Fix the inactive coordinates. Induct on the active axes, starting with the point when there are none. In the later active axes let $E$ be the grid at budget $B$ and $L$ the grid at budget $B-h_1$. Let $J$ denote the first coordinate line, clipped to $[-R,R]$ in the finite version. The space is
$$
(J\times L)\ \cup\ ((J\cap\mathbb Z)\times E).
$$
Begin with $A=(J\times L)\cup(\{0\}\times E)$, which retracts by sliding to the copy of $E$ at zero.

Each cell $c$ in $E$ outside $L$ has $B-h_1<h(\sigma)\le B$. Every proper face lies in $L$ because it loses at least $h_1$ in price. These cells have positive dimension. What remains to attach consists of the copies of these open cells at each $m\ne0$ in $J\cap\mathbb Z$. Every attaching map lands in $A$ and contracts there. Slide its boundary to zero in $J\times L$, then fill it at zero in $E$. Since $A$ is path connected, all attaching maps can be homotoped to the same constant. By [Hatcher, Proposition 0.18](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=25), this adds one sphere of dimension $\dim c$ per copy. The argument works for the entire disjoint union of attaching boundaries, with the usual CW topology for the infinite wedge.

In this equivalence the map from each new sphere traverses the attached cell on one disk and the chosen nullhomotopy on the other. Indeed, insert a collar carrying the homotopy of attaching maps. Reversing the collar gives an inverse up to homotopy by canceling the two consecutive traversals. The slide and filling above give precisely the rest of the boundary of $[0,m]\times c$, with a path to the common basepoint if needed. These spheres give exactly the live entries with first index one. Apply induction to $E$ for the remaining indices. This proves the component statement without requiring simultaneous wedge equivalences across budgets.

For equal unit heights and $1\le k<n$ with $k\le B<k+1$ this recovers the [countably infinite wedge of $k$-spheres](roof_gates.md#equal-costs). More generally, each of the listed sphere maps contracts once its interval ends, by the box itself.

### When can the entire old space contract?

For $B'\ge B$ within the supported range, the inclusion of the old solution space into the new one is nullhomotopic exactly when
$$
B'\ \ge\ \max_{\substack{1\le i\le n,\ \sigma\subseteq\{i+1,\ldots,n\}\\ h(\sigma)\le B}}
\big(h_i+h(\sigma)\big).
$$
If this fails, a reduced homology interval survives from $B$ through $B'$. Conversely the inequality with $\sigma=\varnothing$ ensures the target is connected. Every sphere in each source component contracts there by its box. A basepoint path preserves based nullity, so the contractions combine on the wedge. The components are open in the grid and the resulting constants can all be moved to the same point. The natural equivalences transfer this verdict to the motion spaces. In this family, vanishing of the map on all reduced homology therefore detects nullhomotopy of an inclusion.

## Inverting the experiment

**Theorem.** The pattern of nonzero reduced homology groups determines the entire multiset of prices. The observer needs the calibrated budget scale and the full range through the final transition. Integer settings suffice since every cell enters at an integer price. No basis, rank or inclusion map is required.

Use any nonzero coefficient field. Degree zero begins at $b_0=0$. For $q\ge1$ the first appearance in degree $q$ is
$$
b_q=h_2+\cdots+h_{q+1},\qquad 1\le q\le n-1.
$$
Indeed $\sigma$ contains $q$ distinct indices greater than some $i\ge1$. Their cheapest possible choice is $2,\ldots,q+1$, attained at $i=1$. All lifetimes are positive. The largest degree ever present is $n-1$, so this determines $n$. In that top degree the only index pattern has $i=1$ and spans every later direction. Its death is exactly $H$. This includes $n=1$, using reduced degree zero.

Recover $h_{q+1}=b_q-b_{q-1}$ for $1\le q<n$ and $h_1=H-b_{n-1}$. Thus within this family equal patterns of nonvanishing imply isomorphic filtered grids by coordinate permutation, and hence naturally equivalent solution diagrams via the grid theorem. In the example the beginnings are $0,3,8$ and the final death is 10. The recovered sorted prices are $2,3,5$.

This gives an inverse design rule. Request integer first appearances $0=b_0<\cdots<b_{n-1}$ and a final death $H>b_{n-1}$. They are attainable in this family exactly when the last gap $H-b_{n-1}$ followed by the successive gaps $b_j-b_{j-1}$ forms a nondecreasing list. Use that list as the post heights.

~~~python
from lab.roof_persistence import from_onsets, intervals, contraction_threshold

game = from_onsets([0, 3, 8], 10)
assert game.heights == (2, 3, 5)
assert contraction_threshold(game.heights, 4) == 5
print(intervals(game.heights, radius=1))
~~~

The [constructor](../lab/roof_persistence.py) returns the same room model as the [geometric experiment](roof_gates.md). Its finite interval multiplicities use a clipped winding grid. The entrance and exit settings do not depend on that radius.

## Context and checks

[Panov and Veryovkin, Example 2.3(2)](https://arxiv.org/pdf/1603.06902#page=4) describe this lattice polyhedral product $(\mathbb R,\mathbb Z)^K$. Here $K$ consists of direction sets of weight at most $B$. [Pakianathan and Winfree, Theorem 1.3](https://arxiv.org/pdf/1104.4324#page=2) give the related cheapest-vertex sphere calculation for the scalar quota complex itself, using a strict quota. The lattice adds winding coordinates and a dimension shift.

The [cone-product splitting of Iriye and Kishimoto, Theorem 1.2](https://arxiv.org/pdf/1412.4866#page=3) and [their fillability criterion, Corollary 7.3](https://arxiv.org/pdf/1412.4866#page=20) give another route to wedge decompositions. The line with marked integers is an instance of [the discrete group pair compared with a cone](https://arxiv.org/pdf/1603.06902#page=10), using integer translations. In a nonempty induced quota complex on active vertices choose a cheapest vertex. Every face that cannot add it can do so after dropping any one member. Adding those minimal missing faces makes a cone. The direct cubical proof here also tracks the integer offsets, finite truncations and all homology inclusions. No priority claim is made.

Run **python -B lab/test_roof_persistence.py** for the [finite checks](../lab/test_roof_persistence.py). Independent binary boundary reductions on the three-vertex grid per axis reproduce the intervals, last surviving deaths and inverse reconstruction for all 125 sorted lists of one through five prices in $1,2,3,4$. Three additional integral calculations verify that the proposed signed chains give unimodular bases. The example tests all 27 combinations of switch endpoints and midpoints against the travel readings.

~~~python
from lab.test_roof_persistence import from_onsets, intervals
rooms = from_onsets([0, 3, 8], 10)
print(rooms.heights, rooms.baseline)
print(intervals(rooms.heights, radius=1))
~~~

The physical comparison uses the ideal geometry of the grid theorem. These calculations certify no manufacturing tolerances or player trials. There is no Lean verification.
