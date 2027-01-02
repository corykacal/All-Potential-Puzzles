# When every hidden pose can follow the clock

An open chamber can implement a visible surface with an edge, a handle or a twist. It cannot provide an immediate choice of three different pages along a common spine. In dimension three an additional obstruction appears. A cone on a torus fails even if every small physical neighborhood displays all nearby readings. A cone on the projective plane works, but one cannot continuously assign a preferred pose to every reading.

## Rules and classification

Let $K$ be a connected finite simplicial complex with at least one vertex, of dimension $d$. Use continuous plays with the exact prescribed time parameter on $[0,1]$. Reversal resets the play. No force, speed, path length or hidden effort bound is imposed. A device is a second-countable manifold $P$ without boundary with a continuous surjection $r:P\to |K|$. Require open Euclidean charts in which $r$ is semialgebraic. Finite PL manifolds with semialgebraic readings and open components of strictly collision-free poses with semialgebraic readings meet this condition. An arbitrary topological triangulation need not give such charts.

* **Departure.** Every continuous target path lifts with its exact timing from every specified initial pose over its start.
* **Both endpoints.** In addition one can prescribe any final pose over its finish.
* **Section.** There is a continuous choice $j(x)$ of a pose over every $x$. This is one possible registration for each reading. We do not ask for a continuous choice of all path lifts.

A pause at the start counts as extra time if the prescribed reading moves immediately. See [the graph theorem and the different result with endpoint waits](departure.md). All claims concern existence of some device. Individual lifts may depend on the full hidden state.

**Classification through dimension three.** Departure and both endpoints have exactly the same existence test.

| Dimension | Possible targets |
| --- | --- |
| 0 | A point |
| 1 | An interval or circle |
| 2 | A compact surface, allowing boundary |
| 3 | A compact PL three-manifold allowing boundary, with the further option of capping some projective-plane boundary components by cones |

Requiring a section in addition removes exactly the projective-plane cone points in this list. This describes abstract pose manifolds. A closed PL source permits a separate translation to physical parts whenever the source itself has a physical decoder with both endpoints and a section. The [local control construction](collar_lift.md) supplies this physical decoder in dimensions at least two. In particular five loose solids suffice for every compact connected surface.

## The dimension of an exit fiber

For a nonempty face $\sigma$ take its link $L$. Its faces are the disjoint faces which can be joined to $\sigma$ inside $K$. Near an interior point of $\sigma$ a chart is a product of an open piece of $\sigma$ with the cone on $L$. The link describes all transverse directions. Suppose $\dim L=c-1\ge0$. In an open ball $B$ in the source mapping to this chart put $F=r^{-1}(\mathrm{relint}\,\sigma)\cap B$, a relatively closed set. Take a ball meeting $F$.

On $B\setminus F$ record the transverse direction in $L$ by normalizing the barycentric coordinates outside $\sigma$. Its graph $\Gamma$ has dimension at most $n=\dim B$. Every point of $F$ must admit departure along every radial segment with the tangential position fixed. Continuity of a lift at its start implies
$$
 F\times |L|\subseteq\overline\Gamma\setminus\Gamma .
$$
By the semialgebraic [dimension and frontier inequalities](https://perso.univ-rennes1.fr/michel.coste/polyens/SAG.pdf#page=57),
$$
 \dim F+c-1<n,\qquad \dim F\le n-c.
$$
This uses only local data and also follows from openness. In fact departure implies openness. If a neighborhood of a pose misses lifts of points tending to its reading, pass to a sequence in a common target simplex and join successive points by segments on time intervals tending to zero. The resulting path cannot lift from that pose.

**General position inside the ball.** The complement of $F$ is $(c-2)$-connected for $c\ge2$. For a continuous sphere map of dimension $i\le c-2$ into the complement, first approximate it by a finite PL map there, homotoping along short segments. Its image $A$ has dimension at most $i$. A cone from a point $b\in B$ hits $F$ only if $b=a+\lambda(f-a)$ for some $a\in A$, $f\in F$ and $\lambda\ge1$. These bad points have dimension at most $i+(n-c)+1<n$. Cone to any other point in the ball. The same argument for two points gives path connectivity.

## Necessary link tests in every dimension

1. **Purity.** If maximal faces of different dimensions meet, choose an intersection maximal by inclusion among all such pairs. In its link, facets from different dimensions cannot share a vertex, by maximality. The link is disconnected and has dimension at least one. This contradicts connectedness of $B\setminus F$, which must display every direction. Connectedness of $K$ now implies purity, so $c$ is the codimension of $\sigma$.
2. **Ridges.** A codimension-one face has at most two incident facets. At a regular point of $F$ a small ball in flattened coordinates has at most two complementary components. Each can display only one of the discrete directions. This is the [local fork obstruction](departure.md#the-local-obstruction) applied to the entire face fiber.
3. **Higher links.** All links at codimension at least two are connected. At codimension at least three each link has **finite fundamental group**. Indeed $B\setminus F$ is then simply connected, so its direction map lifts to the universal cover of $L$. Above any chosen direction this lifted map can visit only finitely many sheets. Its original direction fiber is semialgebraic and has finitely many connected components, each going to a single point above that direction.
4. **With a section.** Every link of codimension $c\ge2$ must be $(c-2)$-connected. Choose $B$ about the preferred pose at the base of the cone. By continuity and compactness the section takes a sufficiently small copy of the link into $B\setminus F$. Composing this map with direction gives the identity of the link. Thus the connectivity just proved for the complement descends to the link. The section need only be continuous.

To finish step 3 suppose the fundamental group is infinite. In the universal cover choose infinitely many distinct points over the given direction. Connect consecutive points by paths, projecting to loops in $L$. Read these on intervals $[2^{-j-1},2^{-j}]$ with the designated points at the joins, using successively smaller positive radial distances toward time zero. The target path is continuous at the tip because radius tends to zero. A physical lift from a pose in $F$ stays inside $B$ for some initial interval. For positive times its directions must lift through the map above. By uniqueness of path lifting for a covering, up to one deck transformation this follows the prescribed infinite sequence of distinct sheets. This is impossible. The argument needs no element of infinite order. One can even give the target path finite length by using PL loops and making each interval's maximum radius small relative to the length of its loop.

## Why these tests settle dimensions two and three

In dimension two each vertex link is a connected finite graph of maximum degree two, hence a circle or an interval. These are exactly the local surface models. In dimension three each vertex link is a connected surface by the same argument applied to its vertices and edges. Its fundamental group is finite. By the classification of compact surfaces it is a sphere, disk or projective plane. Removing disjoint small open cone neighborhoods of the last kind leaves a compact three-manifold. A section rules out the projective plane by step 4.

For the converse we give a single involution with the target as quotient. For a closed manifold just use the identity map. Otherwise cut off the singular cone tips as above and take the orientation double of the resulting compact manifold $N$. This may be disconnected. Denote the deck involution by $\tau$.

* At the ordinary boundary of $N$, identify each lifted boundary point with its mate. Two half-charts glue to one ordinary chart. The induced involution is reflection across that seam.
* Over each removed tip the projective-plane boundary lifts to a sphere. Cap it by a ball, extending the deck action by coning the antipodal involution. Its quotient is the required cone.

This gives a closed PL manifold $Y$ with a PL involution and quotient $K$, using subdivisions for the gluings. The folded boundary joins the two copies if the orientation cover was disconnected. For the closed singular case the branched orientation construction already appears in [Galaz-García and Guijarro, Lemma 1.7](https://arxiv.org/pdf/1307.3929#page=4) for Alexandrov spaces. We use the topological construction after deducing the links from path lifting. No metric curvature assertion is needed.

Every path lifts to $Y$ from either starting representative. Away from the seam and tips use a covering chart. At a seam keep the prescribed starting side and lift by reflection. In a cone chart lift the direction by the sphere cover separately on every component of the times of positive radius. Use the center at zero radius. This is continuous even at accumulations of visits, since the radius controls distance to the center. A finite subdivision of the time interval into chart visits suffices.

For **both endpoints** take the closed PL manifold
$$
 P=(Y\times S^1)/((y,z)\sim(\tau y,-z)).
$$
The diagonal action is free. The reading ignores the circle and takes the quotient of $y$. Lift the target path to $Y$ starting with a representative of the prescribed initial pose. The final pose has a representative with exactly the resulting final $Y$ coordinate. Join the two circle coordinates by any path on the same clock. This gives the prescribed endpoints. The circle and antipodal map can use a centrally symmetric polygon.

If there are only ordinary boundary points, use the ordinary double instead of the orientation double in this last construction. A chosen copy in the double and a fixed circle coordinate supply a section. For a closed manifold its identity already gives both endpoints and a section. This proves the classification. It costs at most $d+1$ abstract source dimensions, and $d$ suffices if only the start is specified.

**Sharpness for both endpoints.** Source dimension cannot be below $d$ by semialgebraic dimension applied to a countable atlas. In equal dimension apply the exit bound to the fiber of a single point by making it a vertex after subdivision. Every fiber is locally zero dimensional and hence discrete. The constant path with arbitrary hidden endpoints forces each fiber to be path connected, so the decoder is bijective. Being open it is a homeomorphism. Therefore a target that is not a boundaryless topological manifold really needs the additional dimension in this model.

## An open map that misses a finite-length path

This distinction concerns even compact semialgebraic devices with connected fibers. Take the torus $T=S^1\times S^1$ as a semialgebraic group. Choose a semialgebraic surjection $g:S^2\to T$. For example project a cube boundary onto a square, run each interval once around a polygonal circle and normalize the two circles radially. Write $\Sigma$ for suspension, with the two ends collapsed separately. Use
$$
 T\times \Sigma S^2\longrightarrow\Sigma T,\qquad
 (a,[u,t])\longmapsto [a\,g(u),t].
$$
The source is a closed five-manifold. The map is continuous and open. Away from the poles varying $a,t$ already gives an open neighborhood. At a pole every neighborhood contains all directions $u$ at a fixed $a$ for a short interval of heights. The fibers are spheres away from the poles and tori there. Use semialgebraic triangulations if a simplicial target is desired.

By [Tam, Lemma 2.3](https://arxiv.org/pdf/2612.03004#page=4) every **semialgebraic** path lifts with prescribed endpoints. But even departure fails for some continuous paths by the infinite fundamental group of the torus link. Wind once around a fixed generator on each dyadic interval at radius proportional to time. In cone coordinates this has bounded speed for a piecewise linear angular loop, since shrinking radius compensates increasing angular speed. Thus restricting visible total length alone cannot repair the gap. The counterexample concerns exact timing throughout, with all continuous paths allowed.

## A finite decision procedure

The [classifier](../../lab/exit_links.py) checks purity, ridge counts and connectivity. For three-dimensional input, the remaining links are connected surfaces. Positive Euler characteristic recognizes finite fundamental group. Among these, Euler characteristic one with no boundary detects the projective plane. Run **python -B lab/test_exit_links.py** for [explicit examples](../../lab/test_exit_links.py) including the two different cone tests and a pinch.

These results use topological dimension arguments and PL constructions outside Lean. No physical trial, mechanical readout or claim of historical priority is implied.
