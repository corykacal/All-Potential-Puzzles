# A finite experiment can force one more hidden dimension

An interval can be the exact reading of a circle, if the player specifies only the initial pose and one path. Now request a sweep of paths depending on one continuous parameter. Even prescribing only the start costs a second dimension. Prescribing both ends for every such family costs a third. These prices extend to the nonmanifold targets in the [section theorem](section_links.md).

## The finite parameter test

Let $K$ satisfy the link conditions and PL four-sphere hypothesis of that theorem. Assume $d=\dim K\ge1$ and there is a boundary ridge. Use the same semialgebraic decoder on a second-countable manifold without boundary with a continuous section. For every finite polyhedron $A$ of dimension at most $q$, prescribe a continuous map $\gamma:A\times[0,1]\to K$ and a continuous choice of initial hidden poses. In one version also prescribe final poses continuously. In either case all endpoint data have the required readings. Ask for a continuous family of physical paths with exactly those data and the same clock. Reverse a chosen motion to reset. There is no speed or hidden travel limit.

**The minimum source dimensions are as follows.**

| Parameter spaces | Initial poses only | Both endpoint maps |
| --- | ---: | ---: |
| Finite polyhedra of dimension at most $q$ | $d+q$ | $d+q+1$ |
| All compact metric spaces of covering dimension at most $q$ | $d+q+1$ | $d+q+1$ |

For the upper left entry with $q=0$ we require in addition that doubles of contractible four-dimensional boundary links are PL standard spheres. This extra condition is automatic through target dimension four, where those links do not occur. The other three entries need no such extra assumption.

The second row and the upper bound for both endpoints are the [compact family theorem](section_extension.md). The new issues are whether a finite parameter space suffices to prove its lower bound, and how to save a dimension when the final pose is left free.

## A disk and a sphere suffice for the lower bounds

Let $n$ be the source dimension. Near a point of a boundary ridge, take a convex half-ball target chart. In any source coordinate ball mapping there let $F$ be the inverse image of the flat side. It has empty interior by departure. At a regular point on a piece of maximum dimension, flatten $F$ to $y=0$ with $y\in\mathbb R^c$.

**Disk test.** If $c\le q$, take the closed unit $c$-disk as parameter space. Use the tiny transverse disk $a\mapsto(0,\delta a)$ as starting poses. Request linear interpolation of each reading to one common interior reading. Even a prescribed final pose can be constant. By compactness a continuous lift stays in the chart on a short common initial time interval. At every positive time the normal vector $y$ must be nonzero. On the boundary of the disk its normalization starts at the identity of $S^{c-1}$. Hence at a small positive time it is still homotopic to the identity, but now extends to the entire disk. This is impossible, including for $c=1$.

It follows in every such ball that $\dim F\le n-q-1$. Their images cover the open ridge patch using countably many charts, so $n-q-1\ge d-1$ by semialgebraic dimension and Baire. This proves $n\ge d+q$.

**Sphere test.** Suppose equality and require both endpoints. Some ball has a point $p$ in a smooth piece of dimension $d-1$ where the map on $F$ has rank $d-1$ and the piece is locally all of $F$. Indeed stratify the semialgebraic map into smooth constant-rank pieces. Lower-dimensional pieces and deficient ranks have nowhere dense images in the ridge. A countable union of such images cannot cover it. At $d=1$, $F$ is locally discrete and this conclusion is immediate.

Near $p$, the restriction to $F$ is one-to-one by the inverse function theorem. Thus a small closed coordinate ball $U$ centered there has no point on its boundary reading $r(p)$. By compactness choose a convex open neighborhood $V$ of that reading in the half-ball, missing $r(\partial U)$.


Here $c=q+1$. Start on a tiny normal sphere $(0,\delta u)$, $u\in S^q$, inside $U$ with all readings in $V$ off its flat side. Request linear interpolation to the reading of one of these poses and prescribe that same final pose for everyone. A lift cannot reach $\partial U$, nor can it meet $F$. Normalizing $y$ gives a homotopy from the identity of $S^q$ to a constant, impossible even for $S^0$.

These arguments use neither the section nor any bound on how quickly the hidden poses can move.

## A direction lemma for finite polyhedra

Let $A$ be a finite polyhedron of dimension at most $q$ and $O$ any open subset. **Every continuous map $f:O\to S^q$ is homotopic on $O$ to the restriction of some $h:A\to S^q$.** The homotopy need not extend to the closure. This distinction is why oscillations near an omitted point do not spoil the construction.

For $q=0$ extend directly on the finite set. Otherwise fix a triangulation of $A$. The open set $O$ has a locally finite triangulation with $O\cap A^{(q-1)}$ a subcomplex. For instance exhaust $O$ by compact subpolyhedra each in the relative interior of the next. Take successively finer subdivisions and include the closed simplices contained in $O$, refining enough to cover the preceding stage and the points at distance at least $1/j$ from the complement by interiors of the new stages. Triangulate successive closed layers compatibly with the original faces, subdividing the interfaces in common before extending the triangulations. For $O=A$ use the original triangulation.

On the indicated subcomplex homotope $f$ to a fixed direction by connectivity of the sphere, then extend this homotopy to all of $O$. On every original closed $q$-simplex contained in $O$ keep the resulting map. Define $h$ to have these values and be constant at the fixed direction elsewhere. The definitions agree on the entire lower skeleton wherever both apply.

It remains to deform the map on $W=O\cap\sigma$ for each remaining closed $q$-simplex $\sigma$, relative to $O\cap\partial\sigma$. The latter is the manifold boundary of $W$. Each component of $W$ is noncompact, since a compact component would be open and closed in $\sigma$, which has a point missing from $W$.

Here are details using the [homotopy extension property and the degree theorem](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf) for spheres. Triangulate $W$ locally finitely as above. Prescribe the homotopy at the bottom by the current map and at the top and on the manifold boundary by the constant. Extend across the prisms on faces of dimension at most $q-1$ in increasing order, using $(q-1)$-connectivity. Each remaining $q$-simplex prism has an integer obstruction, the degree on its boundary $S^q$. One may add any integer to the degree from an interior side face prism, fixing its boundary. Pinch off a small interior ball to insert a sphere map of the desired degree. The adjacent prism receives the opposite change by consistent orientations.

On each component the interior dual graph is connected, locally finite and infinite. Indeed join two interior points by a PL path missing the codimension-two skeleton and crossing faces transversely, and use noncompactness for infinitude. Choose a rooted spanning tree and set all corrections off the tree to zero. In every finite descendant subtree cancel degrees from the leaves inward, sending the residual to the parent. Every vertex with infinitely many descendants has at least one child with infinitely many descendants. Process these vertices by increasing depth, sending the remaining imbalance to one such child and zero to the others. Every vertex is balanced after finitely many incident choices. Realize the corrections and fill each degree-zero prism. Local finiteness gives continuity. Gluing over the finitely many original simplices proves the lemma.

## Saving a dimension with a free final pose

Use the [collapsing sphere construction](section_extension.md#sphere-directions-give-the-matching-extension) with $k=q$, one lower than in the compact family theorem. Write $D$ for the boundary subcomplex. Given the visible family and initial poses, on
$$O=\{a:\gamma(a,0)\notin D\}$$
we know the initial directions in the cubical $q$-sphere. Use the lemma to homotope them to $h|_O$. Run this homotopy over duration $\min(1,\operatorname{dist}(a,A\setminus O))$ on $O$, taking duration one if $O=A$. Elsewhere and after that duration use $h(a)$. Multiply by the profile $g_K(\gamma(a,t))$. The direction is continuous away from $(A\setminus O)\times\{0\}$ and the multiplier vanishes there. This gives the requested lift on the original clock. A constant direction supplies the section.

For $q\ge1$ the source is a closed PL manifold by the compact family construction. For $q=0$ it is the double of $K$ across $D$. Here are the extra details. A boundary ridge has doubled link $S^0$. For every positive-dimensional boundary link $L$ of dimension $l$, its doubled link is the double along $D_L$ by the [same local model](section_links.md#the-local-model). Inductively this double is a closed PL manifold. The [large sphere argument](section_links.md#reduce-the-sphere-to-a-circle) gives $L/D_L$ the reduced integral homology of $S^l$, and $L$ is contractible. Thus $D_L$ has the reduced homology of $S^{l-1}$, and the double has the homology of $S^l$ by Mayer–Vietoris. At $l=1$ it doubles an interval. For $l\ge2$ it is simply connected by van Kampen since $D_L$ is connected. Use [PL sphere recognition](https://www.math.stonybrook.edu/~jack/hedrick-notices.pdf#page=3) and the additional assumption for $l=4$. This completes the induction.

The [physical closed target lift](section_extension.md#one-continuous-choice-for-a-closed-pl-target) applies to either intermediate source. For a free final endpoint choose the section there after finding the intermediate lift. This is an existence theorem with full input data. It does not give a control law from past readings only.

## An interval separates all three requests

For $K=[0,1]$ the doubled source is a circle, and the construction with directions $S^q$ is a $(q+1)$-sphere. A one-parameter finite graph of initial poses therefore needs just a two-sphere. Fix final poses as well and the minimum rises to dimension three. A compact parameter consisting of a convergent sequence and its limit already defeats the circle even with free final poses. All dimension statements concern abstract manifolds. They do not count physical pieces or bound travel, effort or print tolerances.

[Two exact tests](../../lab/test_finite_lifts.py) wind a starting direction once around a square in every dyadic interval accumulating at zero. The shrinking duration gives a continuous lift. Keeping the full unit duration while assigning the final direction at the omitted point introduces a jump at time $3/4$. These samples check the construction and this failure mode. They do not verify the topological theorem.
