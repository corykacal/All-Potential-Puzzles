# How fast the pose dimension for departure grows

**Question.** A device is a space of poses with a reading, and departure means that every requested path of readings can be followed on time from every hidden pose. If a complex of dimension $d$ has such a device at all, how many dimensions of poses may be needed as $d$ grows: a linear number, or exponentially many?

**Answer.** This is not settled. The known gluing construction gives exponentially many dimensions, at best about $7\cdot2^{d-2}$ so far, and a dimension count shows that no choice of its parts gets below $5\cdot2^{d-2}-1$. A draft of a different gluing reaches order $d^2$, and the same count shows that every construction that keeps the whole earlier source over each new face needs at least $(d^2+d+2)/2$ dimensions. So a linear bound would need a third idea, while no complex is known that forces more than linear growth.

Status: Proposition 1 (spheres of dimension $2n$ suffice, so $(3^d-1)/2$) written, and superseded for $d\ge3$ by Theorem 3 of [departure_movers.md](departure_movers.md). Theorem 2 (bound from the dimension of the singular part) written, as a list of changes to the proof in [departure_criterion.md](departure_criterion.md). Proposition 3 (the floors $5\cdot2^{d-2}-1$ and $(d^2+d+2)/2$ for two kinds of construction) written. Proposition 4 (one step of the gluing with the least possible sphere, for groups) written. Proposition 5 (no continuous section through a tip pose) written. Proposition 6 (products) written, and its numerical example rests on Theorem 1 of [departure_dimension.md](departure_dimension.md). The recursions are Lean-accepted in [DepartureGrowth.lean](../../proofs/DepartureGrowth.lean), which contains no topological statement. The routes in Section 6 are unchecked ideas and failed attempts. None of the written proofs has had a second reading.

## How the bounds compare

| bound | $d=3$ | $d=4$ | $d=5$ | $d=6$ | where | status |
|---|---|---|---|---|---|---|
| $(9\cdot5^{d-2}-1)/2$ | 22 | 112 | 562 | 2812 | [departure_dimension.md](departure_dimension.md) | written |
| $(3^d-1)/2$ | 13 | 40 | 121 | 364 | Proposition 1 | written |
| $7\cdot2^{d-2}-3$ | 11 | 25 | 53 | 109 | [departure_movers.md](departure_movers.md), Theorem 3 | written |
| $(3d^2-d-2)/2$ | 11 | 21 | 34 | 50 | [departure_quadratic.md](departure_quadratic.md) | draft |
| floor when each step steers the whole slice: $5\cdot2^{d-2}-1$ | 9 | 19 | 39 | 79 | Proposition 3 | written |
| floor when each step keeps the slice over the tip: $(d^2+d+2)/2$ | 7 | 11 | 16 | 22 | Proposition 3 | written |

The floors limit constructions. They are not lower bounds for devices. In dimensions three and four, six pose dimensions suffice by [bridge_atlas.md](../departure/bridge_atlas.md), which lies below both floors, so better constructions do exist there. The best lower bound for devices that is known here is $d+1$, from Theorem 4 of [departure_dimension.md](departure_dimension.md) for $d\ge5$.

## Definitions

The model and the words device, departure and both ends are those of [departure_criterion.md](departure_criterion.md), and condition (*) is the test on links stated there. $C^\circ L$ is the open cone on $L$, with points $[y,\rho]$. The *tip fiber* is the set of poses that read the tip. For a complex $K$ of dimension $d$, the *singular part* $\Sigma$ is the set of points without a neighborhood that is PL homeomorphic to $\mathbb R^d$ or to a closed half-space. All points of an open face have PL homeomorphic neighborhoods, and the manifold points form an open set, so $\Sigma$ is a subcomplex. Under (*) the links of faces of codimension one and two are one or two points, circles and arcs, so $\dim\Sigma\le d-3$.

The *gluing scheme* is the construction in Section 4 of [departure_criterion.md](departure_criterion.md). It starts with a manifold of dimension $d+2$ over the part of $K$ outside the faces of codimension at least three. It then adds the faces of dimension $i=d-3,\dots,0$. At step $i$ the slice $N$ over the link of an $i$-face is a closed manifold of dimension $n_i=D_i-i-1$, where $D_i$ is the current source dimension. The step multiplies the source by a sphere $S^{k_i}$ and glues in $N\times\mathbb R^{k_i+1}$, which reads the open cone $C^\circ N$ and has tip fiber $N$.

**The accounting.** From $D_{i-1}=D_i+k_i$ one gets
$$n_{i-1}=n_i+k_i+1,\qquad D=d+2+\sum_{i=0}^{d-3}k_i .$$
So the growth is decided only by how $k_i$ depends on the slice. If $k_i$ is bounded by a polynomial in $d$, so is $D$ (`bounded_step` is the version with a constant). If $k=an+b$ with a fixed $a>0$, the result grows like $(a+1)^d$.

## 1. Spheres of dimension 2n suffice

**Proposition 1.** In Proposition 8 of [departure_dimension.md](departure_dimension.md) the condition $k\ge4n+1$ can be replaced by $k\ge2n$ when $n\ge3$. So a finite connected complex of dimension $d\ge2$ that has a device with departure has one with both ends and a closed connected source of dimension at most
$$\frac{3^d-1}{2}:\qquad 4,\ 13,\ 40,\ 121\quad\text{for } d=2,3,4,5.$$

*Proof.* Keep the notation of that proof. $M$ is the simply connected cover of $N$, triangulated, and the set $A$ consists of the top simplices $s$ of $M$ together with pieces $t\times[0,1]$ that join the copies of $t=s\cap s'$ in $s$ and $s'$. Use these pieces only when $t$ has dimension $n-1$.

*The fibers stay connected.* The fiber over $y$ has one point for each top simplex containing $y$ and an arc for each pair of them that share an $(n-1)$-face containing $y$. Let $y$ be interior to a face $\tau$. If $\dim\tau\ge n-1$ the claim is clear. Otherwise the link of $\tau$ is a homology manifold with the homology of a sphere of positive dimension. It is connected, and so are all its links of positive dimension. Hence any two of its top simplices are joined by a chain in which neighbors share a face of codimension one. So the fiber is connected.

*$A$ embeds in $\mathbb R^n$.* Put each $s$ in $\mathbb R^n$ as a regular simplex and erect on each facet $t$ the outward prism $t\times[0,\frac13]$. A point of a prism outside $s$ has its nearest point of $s$ in $t$, in the normal direction of $t$. So two prisms of the same simplex meet only in $s$, and the far ends $t\times\{\frac13\}$ are disjoint discs. Place these bodies for all $s$ far apart in $\mathbb R^n$, each with the orientation that it has in $M$, which is orientable because it is simply connected. What is left of $A$ is a middle piece $t\times[\frac13,\frac23]$ for each shared facet, which is a tube joining two of these discs. Since $n\ge3$ the tubes can follow disjoint arcs outside the bodies. The orientations that $s$ and $s'$ induce on $t$ are opposite, so the prescribed identification of the two discs is realized by a tube.

*Conclusion.* Each $O_i$ is an $n$-simplex, so $\hat A=\bigsqcup_iO_i\times A_i$ embeds in $\mathbb R^{2n}$ and hence in $S^k$ for $k\ge2n$. Nothing else in that proof uses $k$. The slices in the scheme have dimension at least four. With $k_i=2n_i$ the recursion is $n_{i-1}=3n_i+1$ from $n_{d-3}=4$, so $2D+1=9\cdot3^{d-2}=3^d$ (`full_three`). $\square$

This is the bound announced without proof in [departure_dimension_review.md](departure_dimension_review.md), which names the same handlebody. The proof above supplies what that note leaves out. That reading also points out that in Proposition 8 the open cubes $(-1,1)^n$ must already cover $N$, which is assumed here as well. Compared with $(9\cdot5^{d-2}-1)/2$, which is $4,22,112,562$, the base drops from five to three. Proposition 4 of [departure_movers.md](departure_movers.md) does better for $n\ge3$: it uses $k=n+2$, by letting one plate serve all nearby tip poses, and the base drops to two.

## 2. Only nested singular faces cost more than a linear amount

**Theorem 2.** Let $K$ be a finite connected complex of dimension $d\ge2$ that satisfies (*), and let $s=1+\dim\Sigma$, with $s=0$ when $\Sigma$ is empty. Then $K$ has a device with both ends whose source is a closed connected manifold of dimension
$$D=2^s(d+5-s)-3 .$$
For $s=0$ this is $d+2$, for $s=1$ it is $2d+5$, and for the largest possible $s=d-2$ it is $7\cdot2^{d-2}-3$. So for bounded $\dim\Sigma$ the growth is linear in $d$. This form uses the spheres of dimension $n+2$ of [departure_movers.md](departure_movers.md), Proposition 4. With Proposition 1 alone the value is $(3^s(2d+5-2s)-1)/2$.

*Proof.* Run the gluing scheme with $\Sigma$ in place of the skeleton of codimension three. Let $K_i=|K|\setminus|\Sigma^{(i)}|$, start with $i=s-1$ and stop at $i=-1$. The changes to the proof in [departure_criterion.md](departure_criterion.md) are these.

* *Start.* $K_{s-1}=|K|\setminus\Sigma$ is a PL manifold with boundary, and its boundary is $B\setminus\Sigma$, where $B$ is the subcomplex generated by the ridges in only one facet. The space $\{(x,v):|v|^2=b(x)\}$ is defined by the same formula and has the same properties. The scalings preserve every open face, so they preserve $B$ and $\Sigma$.
* *Slices.* They are needed only for faces $\tau$ of $\Sigma$. At the start the slice lies over $|L_\tau|$ without the faces $\lambda$ for which $\tau*\lambda$ lies in $\Sigma$. This is a PL manifold with boundary, because the link of $\lambda$ in $L_\tau$ is the link of $\tau*\lambda$ in $K$. The set $|L_\tau|\setminus|L_\tau^{(l-3)}|$ of (*) arises from it by removing a closed polyhedron of codimension at least three, which changes neither connectedness nor the fundamental group. So the slice is connected with finite fundamental group.
* *Step.* At step $i$ glue only over the $i$-faces $\sigma$ of $\Sigma$. Every other face in the open star of $\sigma$ is present already: it either is not in $\Sigma$ or lies in $\Sigma$ with larger dimension. So the slice $N_\sigma$ is compact without boundary. A face $\tau$ of $\Sigma$ has an open star that meets $\sigma^\circ$ only if $\tau<\sigma$, as before. The rest of the step is unchanged.

The first slice has dimension $n_{s-1}=d+2-s\ge4$. There are $s$ steps, and after the last one the slice is the whole source. With $k_i=n_i+2$ they read $n_{i-1}=2n_i+3$, so $D+3=2^s(d+2-s+3)$ (`base_two`). With $k_i=2n_i$ they read $n_{i-1}=3n_i+1$, so $2D+1=3^s(2(d+2-s)+1)$ (`base_three`). $\square$

With spheres of dimension $4n+1$ in place of $2n$ the same argument gives $(5^s(2d+5-2s)-1)/2$ and uses only [departure_dimension.md](departure_dimension.md). Any family that forces faster than linear growth must therefore have singular parts of unbounded dimension.

## 3. Floors for two kinds of construction

**Proposition 3.** Let $N$ be a closed semialgebraic manifold of dimension $n$ and let $E\to C^\circ N$ be a device with departure whose tip fiber has dimension $\tau$. Then $\dim E\ge n+1+\tau$. In particular, if the tip fiber is $N$ and $E=N\times\mathbb R^{k+1}$, then $k\ge n$. So the gluing scheme, with the best conceivable choice of the spheres $S^{k_i}$ and its start in dimension $d+2$, has source dimension at least $5\cdot2^{d-2}-1$ when all steps are carried out.

Now allow any way of steering, but suppose that each step still multiplies the source by a sphere $S^{k_i}$ and keeps the whole slice $N$ over the new open face, with normal space $\mathbb R^{k_i+1}$. Then at a face of codimension $c$ one has $k_i\ge c-1$, and the source has dimension at least $(d^2+d+2)/2$.

*Proof.* Triangulate $N$ semialgebraically and give $C^\circ N$ the cone triangulation. The tip is a face of codimension $n+1$. The estimate for an exit fiber in [exit_links.md](../departure/exit_links.md) says that near every pose the fiber over a face of codimension $c$ has codimension at least $c$ in the source. This is the first claim. For $E=N\times\mathbb R^{k+1}$ it reads $n+k+1\ge2n+1$. In the scheme this gives $n_{i-1}+1\ge2(n_i+1)$ with $n_{d-3}+1=5$, and $d-2$ steps lead to $D+1\ge5\cdot2^{d-2}$ (`full_floor`).

For the last claim apply the estimate to the face itself. The poses that read the open face form a set of codimension $k_i+1$ in the source, so $k_i+1\ge c$. By the accounting formula $D\ge d+2+\sum_{c=3}^{d}(c-1)=(d^2+d+2)/2$ (`keep_floor`). $\square$

If the complex has no boundary ridges, the start can be $K$ without its faces of codimension three, in dimension $d$. The first slice then has dimension two, and the same count gives $3\cdot2^{d-2}-1$. This is still exponential.

The bound $7\cdot2^{d-2}-3$ of [departure_movers.md](departure_movers.md) is already within a factor $7/5$ of the first floor, so the scheme in this form is nearly exhausted. The draft [departure_quadratic.md](departure_quadratic.md) gets below this floor because it steers only toward the requested point of the link, through the pieces glued in before. It is subject to the second floor.

The reason for the first floor is plain. The scheme insists that near a singular face the whole slice $N$ can be steered, although only the link, of dimension at most $d-1$, is read. Every pose of the slice then needs a sphere large enough to sweep the slice again. This is a limit of the scheme and not a lower bound for devices.

**Proposition 4.** The bound $k\ge n$ is attained when $N$ is a simply connected compact Lie group $G$ of positive dimension $n$. There is a semialgebraic $q:S^n\to G$ such that $G\times\mathbb R^{n+1}\to C^\circ G$, $(g,w)\mapsto[q(w/|w|)\,g,\,|w|]$, has both ends.

*Proof.* Here $n\ge3$. Triangulate $G$ and let $A$ be the set of Proposition 1 for $M=G$. Let $q:A\to G$ be the inclusion on each top simplex and the projection to $t$ on each $t\times[0,1]$. It is onto with connected fibers. $A$ lies in $\mathbb R^n\subset S^n$ and has the homotopy type of a graph, so $q$ is homotopic to a constant because $G$ is simply connected. Hence it extends to $S^n$, and the extension can be taken semialgebraic without changing it on $A$. For a direction path $\theta$ and a tip pose $g_*$, the approximate lifting of Lemma A in [departure_criterion.md](departure_criterion.md) gives a path $u$ in $A$ with $q(u)g_*$ as close to $\theta$ as desired. Then $g=q(u)^{-1}\theta$ is as close to $g_*$ as desired and reads exactly $\theta$. Off the tip the map $(g,u)\mapsto(q(u)g,u)$ is a homeomorphism of $G\times S^n$, so the coordinate $u$ is free and the ends are treated as in Section 1 there. $\square$

For a general $N$ the least $k$ is $n$, $n+1$ or $n+2$ by Proposition 3 and by Proposition 4 of [departure_movers.md](departure_movers.md). Even the best value leaves the scheme exponential.

## 4. Sections cannot replace the sweep

A tempting way to sweep only the link, and not the slice, is to choose continuous sections of the reading over closed cells. This fails at every singular tip with homology in a middle degree.

**Proposition 5.** Let $L$ be a compact polyhedron of dimension $l\ge2$ with $\tilde H_j(L)\ne0$ for some $j<l$, and let $X\to C^\circ L$ be a device with departure. Then no continuous section of the reading is defined on a neighborhood of the tip.

*Proof.* Let $\varsigma$ be such a section and $p=\varsigma(\text{tip})$. Let $B\cong\mathbb R^D$ be an open chart ball about $p$ and $T\subset B$ the part of the tip fiber in it. For small $\rho$ the map $y\mapsto\varsigma[y,\rho]$ sends $L$ into $B\setminus T$, and the direction of the reading brings it back to $y$. So $\tilde H_j(L)$ is a direct summand of $\tilde H_j(B\setminus T)$. By the exit estimate $\dim T\le D-l-1$. Alexander duality gives $\tilde H_j(B\setminus T)\cong\check H^{D-j-1}_c(T)$, which is zero because $D-j-1>D-l-1$. This is a contradiction. $\square$

For example no device for the cone on $S^2\times S^2$ has a section near the tip. Departure there must use lifts that depend on the whole path and not only on the point that is read.

## 5. Products stay linear

**Proposition 6.** If $K_1$ and $K_2$ have devices with departure, or with both ends, of dimensions $D_1$ and $D_2$, then $K_1\times K_2$ has one of dimension $D_1+D_2$. The open cone on a join of two links is the product of their open cones, so the same holds there.

*Proof.* Take the product of the devices and lift each coordinate by itself. $\square$

The most direct candidate for fast growth is a complex with singular faces nested to every depth. The product of $m$ cones on $S^2\times S^2$ is one: it has dimension $5m$ and singular part of dimension $5m-5$. By Theorem 1 of [departure_dimension.md](departure_dimension.md) and Proposition 6 the closed manifold $(S^6)^m$, of dimension $6m$, is a device for it. So depth of nesting alone does not force more than a linear number of dimensions. Whether $6m$ is least is not known here.

## 6. Routes that were considered and where they stop

None of the following is proved.

1. **Steer the link and not the slice.** In the scheme, replace $C^\circ N$ by $C^\circ L_\sigma$ and let the sphere sweep only a subset $T\subset N$ of dimension about $\dim L_\sigma$, with connected fibers over the link. Then $k_i$ would be proportional to the codimension and $D$ quadratic in $d$. Taken by itself this stops at the exact correction. A path in $T$ approximates the requested readings, but one needs a pose of $N$ that reads exactly the requested point, moves continuously and stays close to the path in $T$. That the reading $N\to L_\sigma$ has both ends does not give lifts close to a given approximate lift. By Proposition 5 the set $T$ also cannot be assembled from sections over closed stars of singular faces. The draft [departure_quadratic.md](departure_quadratic.md) proposes an answer to exactly this step: near a singular face of the link it finds the exact lift inside the piece glued in there before, by recursion on the codimension (its Property T). That argument was not checked here.
2. **Small tip fibers.** By Proposition 3 a cone device with a tip fiber of dimension $\tau$ needs only dimension $n+1+\tau$, and for the cone on $S^2\times S^2$ the six-dimensional device of [departure_dimension.md](departure_dimension.md) has a single point there. A step that adds a bounded number of dimensions would give linear growth. The gluing stops this: off the tip the piece must match a bundle that extends over the rest of the current source. The scheme ensures this with the product $N\times S^k$. The reading from the five-sphere is not a bundle, since its fibers change, and no extension of it over neighboring cells is known.
3. **Joins as in Milnor's model of a classifying space.** A join of $k$ copies has dimension linear in $k$, and it would provide a highly connected space of parameters. This does not help within the scheme, because connectedness of the parameter space is not what costs dimension there. Proposition 3 forces $k\ge n$ for every parameter space.
4. **Lower bounds from the homology of fibers.** Let $T$ be the tip fiber near a pose $p$. The space $B\setminus T$ is $(l-1)$-connected by general position. If its map to a simply connected link $L$ of dimension $l$ were a fibration with fiber $\Phi$, then $\Phi$ would have the homology of the loop space of $L$ up to degree $l-2$. Nonzero homology in degree $j$ would force the device to have dimension at least $l+1+j$, so at most the bound $2l-1$ can come out. For $S^2\times S^2$ this would give seven, and the six-dimensional device shows that the assumption of a fibration is essential. So this method reaches at most a linear bound for one cone, and it needs an argument that replaces the fibration. Rationally hyperbolic links do not change this, since only degrees up to $l-2$ are seen.

## What was checked

The recursions and their closed forms are proved in [DepartureGrowth.lean](../../proofs/DepartureGrowth.lean) for all $d$: `base_five`, `base_three`, `base_two`, `full_three`, `doubling_floor`, `full_floor`, `keep_floor` and `bounded_step`. The table was also recomputed by iterating the recursions directly. No topological step was tested by program, and no search of the literature was made for the growth question. The proofs of [departure_movers.md](departure_movers.md) and [departure_quadratic.md](departure_quadratic.md) were not checked here, only compared.

## Open steps

* A second reading of this note. The weakest step is Theorem 2, since it lists changes to a long proof and does not repeat it. Next comes the embedding in $\mathbb R^n$ in Proposition 1.
* Settle the quadratic draft, starting with its own list of open steps. If it holds, the exponential bounds are obsolete, and the growth is between linear and quadratic.
* After that, linear growth needs pieces whose tip fiber is smaller than the slice, by the second part of Proposition 3. The smallest test is a complex with one singular edge, or the product of two cones on $S^2\times S^2$.
* Find the least dimension for the product of two cones on $S^2\times S^2$, which is at most twelve. A lower bound of twelve would suggest that the excess over $d$ adds up over nested faces.

## Sources

[Departure criterion](departure_criterion.md), [departure dimension](departure_dimension.md), its [second reading](departure_dimension_review.md), [movers](departure_movers.md), the [quadratic draft](departure_quadratic.md), [four-complexes](../departure/bridge_atlas.md) and [exit links](../departure/exit_links.md). Alexander duality for closed subsets of Euclidean space is the standard textbook form with Čech cohomology with compact supports.
