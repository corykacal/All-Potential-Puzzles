# How far does one loose part reach in dimension three?

**One loose rigid part in one room can have every shape that fits into four-dimensional space.** More exactly, for every nonempty compact polyhedron $Q\subset\mathbb R^4$ there is a connected polyhedral body in a connected polyhedral room whose entire captive region is homotopy equivalent to $Q$. If $Q$ is made of cells of the cubical lattice, the free poses at zero clearance are an exact copy of $Q$.

Three more facts frame the open case.

* **Contacts cannot cut out every shape in pose space.** There is a trap. A small hollow tetrahedron of right-handed screw motions cannot be cut out by any contacts at all, because its centre stays enclosed at every station. Small changes of the tetrahedron do not help.
* **Some three-dimensional complexes need all six dimensions of pose space**, and one body does realize the standard one, a product of three figure eights.
* **Dimension four is out of reach for one body.** In general $N$ bodies can only serve every complex of dimension $d$ if $N\ge d/3$.

Whether one body serves **every** finite complex of dimension three is open. The simplest example we cannot do is the suspension of the projective plane. All statements here are written proofs without a second reading, and the finite parts were checked in exact arithmetic. Nothing was built.

## Try it: seven squares with one side

Take a box of two by two by one unit cubes and glue seven unit squares on its faces and its middle wall. Three lie on the floor in an L. One stands in the middle wall, on the inner edge of the last square of the L. Two lie on the ceiling next to each other, and one stands in the outer wall and closes the ring. In doubled coordinates their centres are
$$(1,1,0),(3,1,0),(3,3,0),(2,3,1),(1,3,2),(1,1,2),(0,1,1).$$
Follow the strip once around with a finger on its left edge and the finger arrives on the right edge. It is a Möbius band. Now add a fourth coordinate. Keep the band at level 0, push only its rim up to level 1, and allow the whole box at level 1. The rim can be contracted there, so this set is a projective plane up to homotopy. It uses only cells of a $2\times2\times1\times1$ box. The theorem turns it into 246 contacts for one body whose free poses are exactly this set. It needs none of the windows used in the [first construction](one_body.md#five-groups-of-contacts).

## Contacts and poses

As in [the note on dimension two](one_body.md#one-body-read-at-distant-places), a pose near setup is $\xi=(q,\omega)\in\mathbb R^6$, and contacts placed far away around $Rs$ read $L_s(\xi)=q+\omega\times s$. A **field** is a station $s$, an open convex polyhedron $O\subset\mathbb R^3$ and a direction $e\ne0$ with $O+[0,\infty)e\subset O$. It blocks $\xi$ when $L_s(\xi)\in O$. The hardware theorem of that note says: if finitely many fields leave a compact nonempty set $P$, then one connected body in one connected room has an entire captive region homeomorphic to the interior of a regular neighborhood of $P$ in $\mathbb R^6$. So the question is which $P$ can be left.

**Escape test.** If a field blocks $\xi$ and no pose of $P$, then the ray $L_s(\xi)+[0,\infty)e$ misses $L_s(P)$. So every pose outside $P$ needs a station from which it can run away to infinity along a ray without meeting the image of $P$.

## The trap

Let $V=\{(\omega,\omega)\}$, the poses with $q=\omega$. These are right-handed screw motions, a turn about an axis together with an advance along the same axis. Take a tetrahedron in $V$ with centre zero and let $\rho$ be the least length $|\omega|$ on its surface $S$.

**Theorem 1.** Let $f:S\to\mathbb R^6$ be continuous with $f(\omega)=(\omega+\delta,\omega+\epsilon)$ and $|\delta|,|\epsilon|<\rho/3$. If $P$ contains $f(S)$ but not the pose $0$, then no family of fields, finite or infinite, leaves exactly $P$.

*Proof.* Put $f_\tau(\omega)=(\omega+\tau\delta,\omega+\tau\epsilon)$ for $0\le\tau\le1$, and $w=\omega+\tau\epsilon$. Since $w\times s$ is perpendicular to $w$,
$$L_s(f_\tau(\omega))\cdot w=(\omega+\tau\delta)\cdot(\omega+\tau\epsilon)\ \ge\ |\omega|^2-\tfrac23|\omega|^2-\tfrac19|\omega|^2>0 .$$
So $L_s\circ f_\tau$ never takes the value zero, for any station $s$. At $\tau=0$ it is the map $\omega\mapsto\omega+\omega\times s$, which is linear with determinant $1+|s|^2$. It sends $S$ to the surface of a tetrahedron around zero. Hence $L_s\circ f$ has degree one or minus one around $L_s(0)=0$. A map into the complement of a closed ray from zero has degree zero around zero. So every ray from $L_s(0)$ meets $L_s(P)$, and by the escape test no field blocks the pose $0$. $\square$

The same holds at every pose and every scale, and for left-handed screws. So no open set of $\mathbb R^6$ is free of traps, and the cleanest hope, that every compact polyhedron in pose space can be left after a small change, is false. The form $q\cdot\omega$ decides. It vanishes on the kernel of every $L_s$, so a three-dimensional space on which it is definite is read without loss from everywhere. The next construction stays inside a five-dimensional space that contains no such definite space.

## Everything in four-space

Use the lattice $2\mathbb Z$ in each of four coordinates $(X,Y)=(x_1,x_2,y_1,y_2)$. A planar cell is a point, an open edge or an open square of the planar lattice, and a cell of $\mathbb R^4$ is a product of two planar cells.

**Theorem 2.** Let $Q$ be a finite nonempty union of closed cells. There is a finite list of fields that leaves exactly
$$P=\big\{\,X,\ Y,\ d=\lambda(Y),\ \omega_z=-Lx_2\ :\ (X,Y)\in Q\,\big\}.$$
Here $(X,Y,d,\omega_z)$ with $Y=(x_1+\omega_y,\,x_2-\omega_x)$ are the coordinates of the earlier note, $L>0$ is a small constant, and $\lambda$ is the convex function below. So $P$ is a PL copy of $Q$.

**A surface with a corner at every cell.** Let $g$ be the function on the line which is $t^2$ at integers and linear between them. Put
$$\lambda(u,v)=g(u)+g(v)+4g\big(\tfrac{u+v}2\big)+4g\big(\tfrac{u-v}2\big).$$
It is convex. It is linear exactly on the triangles cut out by the lines $u\in\mathbb Z$, $v\in\mathbb Z$, $u\pm v\in2\mathbb Z$. This is the barycentric subdivision of the lattice $2\mathbb Z\times2\mathbb Z$, and the integer points are the barycentres $c_\tau$ of its cells $\tau$. At integer points $\lambda=3(u^2+v^2)$ if $u+v$ is even and $3(u^2+v^2)+2$ if it is odd. Hence shifting by a lattice vector changes $\lambda$ by an affine function.

**Caps.** For every planar cell $\tau$ there are at most eight affine functions $a$ with
$$\lambda(c_\tau)<a(c_\tau),\qquad \lambda\ge a\ \text{ at all other integer points},$$
such that every point of $\tau$ satisfies $\lambda<a$ for one of them. By the shift it is enough to give them for three cells.

* For the vertex $(0,0)$ take $a=1$. All other integer points have $\lambda\ge5$.
* For the edge with barycentre $(1,0)$ take $a=6u$. At even points $\lambda-a=3((u-1)^2+v^2-1)$, and at odd points it is two more. So it is $-1$ at $(1,0)$, zero at the four neighbors $(0,0),(2,0),(1,\pm1)$ and positive elsewhere, and $\lambda<a$ on the whole open star of $(1,0)$. Exchange $u$ and $v$ for the other edges.
* For the square with barycentre $(1,1)$ and each of its eight triangles, let $a$ agree with $\lambda$ at the two outer corners and be $\lambda+1$ at $(1,1)$. For the corners $(0,0),(1,0)$ this is $a=5u+2v$. There $\lambda-a=(3u^2-5u)+(3v^2-2v)$ at even points and two more at odd points. At integers the first bracket is at least $0$ except for the value $-2$ at $u=1$, and the second is at least $0$, with values $0,1$ at $v=0,1$ and at least $5$ otherwise. So $\lambda-a$ is $-1$ at $(1,1)$ and nonnegative elsewhere. The other triangles are images of this one under the symmetries of the square, which preserve $\lambda$ up to affine terms.

As $\lambda-a$ is linear on every triangle, it can be negative only at points with positive weight at $c_\tau$. These form the open star of $c_\tau$ in the subdivision. They lie in lattice cells that have $\tau$ as a face. So, writing $\operatorname{St}(\tau)$ for the union of these cells,
$$\tau\subset\bigcup_a\{\lambda<a\}\subset\operatorname{St}(\tau).\tag{1}$$

**The fields.** Let $[l_1,h_1]\times\dots\times[l_4,h_4]$ be a lattice box containing $Q$.

1. Tie. At station $(1/L,0,0)$ forbid $x_2+\omega_z/L\ne0$ by two half spaces.
2. Ranges. Forbid $x_i<l_i$ and $x_i>h_i$ at station $0$, and the same for $y_i$ at station $(0,0,1)$, each by a half space that escapes outward.
3. Surface. Station $(0,0,1)$ reads $(Y,d)$. Inside the box $\lambda$ is the maximum of the affine functions $\ell$ of its triangles. Forbid each half space $d<\ell(Y)$, escaping downward, and the convex set $\{d>\ell(Y)\text{ for all }\ell\}$, escaping upward. These leave exactly $d=\lambda(Y)$.
4. Cells. For every cell $\sigma\times\tau$ of the box outside $Q$, and every cap $a(Y)=\beta\cdot Y+c$ of $\tau$, forbid
$$X\in\operatorname{St}(\sigma),\qquad d-\beta\cdot Y<c .$$

Group 4 uses the station $(\beta_1,\beta_2,0)$. With the tie its reading is $(x_1+L\beta_2x_2,\ (1-L\beta_1)x_2,\ d+\beta\cdot X-\beta\cdot Y)$. All slopes $\beta$ in the box are bounded, so for small $L$ this is an invertible linear function of $(X,\,d-\beta\cdot Y)$. The open star of a planar cell is an open rectangle, hence convex. The escape direction lowers $d-\beta\cdot Y$ at constant $X$. So these are fields.

**Nothing else is left and nothing is lost.** After groups 1 to 3 the free poses are the points $(X,Y)$ of the box with $d=\lambda(Y)$ and the tie. If $(X,Y)\notin Q$, its cell $\sigma\times\tau$ is not in $Q$. By (1) some cap of $\tau$ has $\lambda(Y)<a(Y)$, and $X\in\sigma\subset\operatorname{St}(\sigma)$. So the pose is blocked. Conversely suppose a field of group 4 for $\sigma\times\tau$ blocks a pose with $(X,Y)\in Q$, in the cell $\sigma'\times\tau'$. Then $X\in\operatorname{St}(\sigma)$ and, by (1), $Y\in\operatorname{St}(\tau)$. So $\sigma\times\tau$ is a face of $\sigma'\times\tau'$. As $Q$ is closed it contains $\sigma\times\tau$, a contradiction. $\square$

**Corollary.** For every nonempty compact polyhedron $Q\subset\mathbb R^4$ one body has an entire captive region homotopy equivalent to $Q$.

*Proof.* A compact polyhedron has a compact smooth neighborhood $W\subset\mathbb R^4$, a manifold with boundary, which deforms onto it. Let $W_\delta$ be the union of all closed cubes of side $\delta$ of the scaled lattice that meet $W$. We show that $W_\delta$ deforms into $W$ for small $\delta$. Let $\nu$ be the outward unit normal, extended smoothly to a neighborhood of $\partial W$. Near a boundary point where $|\nu_i|\ge c$, the set $W$ consists of the points on one side of a graph over the other coordinates. In every column of cubes in direction $i$ the cubes meeting $W$ near this point are therefore all those up to some last one. So $W_\delta$ is mapped into itself by small moves in direction $-\operatorname{sign}(\nu_i)e_i$. Take $c=\frac14$ and the vector field $v=-\sum_i\psi(\nu_i)e_i$, where $\psi$ is smooth and odd with the sign of its argument, $\psi(t)=t$ for $|t|\ge\frac12$ and $\psi(t)=0$ for $|t|\le\frac14$. Some $|\nu_i|$ is at least $\frac12$, so $v\cdot\nu\le-\frac14$. Small moves in several of the allowed directions can be made one after another, so the flow of $v$ keeps $W_\delta$ inside itself. It moves $W_\delta$ into the interior of $W$ in a short time, and it keeps $W$ inside $W$. Hence the inclusion $W\to W_\delta$ is a homotopy equivalence. Apply Theorem 2 to $W_\delta$ and then the hardware theorem. $\square$

## What this covers

* **Dimension two again.** By a theorem of Stallings, with a short proof by [Dranišnikov and Repovš](https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/embedding-up-to-homotopy-type-in-euclidean-space/3F82F7BCD77CD94F5C17F90A70BD9766), every finite $n$-dimensional complex is homotopy equivalent to a polyhedron in $\mathbb R^{2n}$. For $n=2$ this gives a second proof that [one body serves every finite two-dimensional complex](one_body.md).
* **Dimension three inside four-space.** The three-sphere takes 27 fields and a circle times a two-sphere takes 163 with the program below.
* **What is not covered.** If $Q\subset S^4$ is a compact polyhedron then $H^3(Q)$ is isomorphic to the reduced group $\tilde H_0(S^4\setminus Q)$ by Alexander duality, so it is free and $H_2(Q)$ has no torsion. The suspension of the projective plane has $H_2=\mathbb Z/2$. So it does not fit into four-space, and we do not know a body for it.

## All six dimensions, and dimension four

Let $E$ be the figure eight and $E^n$ the product of $n$ copies, a complex of dimension $n$. [Bestvina, Kapovich and Kleiner](https://arxiv.org/abs/math/0010141) bound from below the dimension of a contractible manifold on which a group acts properly discontinuously. For a product of $n$ nonabelian free groups the bound is $2n$.

**Theorem 3.** If the captive region of $N$ loose bodies is homotopy equivalent to $E^d$, then $6N\ge2d$. For $d=3$ one body suffices.

*Proof.* The captive region is an open manifold of dimension $6N$. If it is homotopy equivalent to $E^d$, its universal cover is a contractible manifold of dimension $6N$ with a free properly discontinuous action of the product of $d$ free groups of rank two. So $6N\ge2d$. For $d=3$ use the [three planar graph tests on a single part](../departure/surface_limit.md#three-planar-graph-tests-on-a-single-part) with three figure eights. $\square$

So one body cannot serve all complexes of dimension four. In dimension three the count is exactly tight. Any method for all three-dimensional complexes must use all six dimensions, while Theorem 2 uses a surface of dimension four in pose space. This is why the gap is real and not only a matter of bookkeeping.

## Reproduce

Run **python -B lab/test_one_body_three.py** for the [checker](../../lab/test_one_body_three.py) of the [constructor](../../lab/one_body_three.py). It takes about two seconds and uses exact rational arithmetic. It checks the caps and the linear pieces of $\lambda$ at every cell of a window, compares the full list of fields with membership in $Q$ on 1,360 poses on, near and off the sets for the three-sphere, the circle times the two-sphere and the projective plane made from seven squares, computes the homology of these sets modulo two and three, and checks the determinant $1+|s|^2$ of the trap.

## Limits and the next step

The theorems concern shape and the whole captive region. They give no bound on the lever arm or the clearance and no timed reading.

The trap does not exist everywhere. In the five-dimensional space of tied poses $\omega_z=-Lx_2$ the form $q\cdot\omega$ has two positive and two negative directions and one null direction. So it contains no definite space of dimension three, and the trap of Theorem 1 cannot be built there. A good next question is whether every compact polyhedron of dimension three in $\mathbb R^5$ can be left inside the tied space, starting with the suspension of the projective plane. That would settle all three-dimensional complexes that fit into $\mathbb R^5$. By a classical theorem, which we did not recheck, these include all closed three-manifolds. The product $E^3$ shows that it would still not settle all of dimension three.

Of the first linked paper we read the abstract, of the second the abstract and Theorem 1 with its example. The closest earlier theorem we know on groups of moving rigid objects is named in the [review](one_body_review.md#2-earlier-work) of the first construction. We did not find Theorems 1 and 2 in a targeted search and make no priority claim.
