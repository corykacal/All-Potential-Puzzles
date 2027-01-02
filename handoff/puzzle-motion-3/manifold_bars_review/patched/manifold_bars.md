# Bars whose positions form a closed surface

**Take straight bars that object only in pairs. With N bars the space of legal positions has no holes of dimension above N/2. With 2d bars this space, or a separate piece of it, can be a closed d-dimensional manifold only if it is a torus, and then it is a product of d flat rings. So a torus needs four bars. Every closed orientable surface of genus two or more needs exactly five bars, and five always suffice. A sphere is never possible, by [the guide theorem](guide_limit.md).**

**One very simple rule on more bars, "two bars that are not joined are never both halfway", gives closed manifolds in every dimension. Five bars in a ring give a surface of genus five. Twelve bars, one for each face of a dodecahedron, give a closed hyperbolic three-manifold.**

## Try it

**Five switches in a ring.** Each switch is in, halfway or out. Two neighbors may be halfway together, two others may not. All switches start in. *Flip 3* means push switch 3 from one end through halfway to the other end. Here are two plays. Both end where they began and flip every switch twice.

~~~
A   1 5 2 1 3 2 4 3 5 4
B   1 5 2 3 1 2 4 3 5 4
~~~

Flips of neighbors can be exchanged, because both switches may be halfway at once. Two equal flips in a row cancel. One of the plays can be shrunk in this way to doing nothing. The other can never be shrunk, whatever you try. In B the flips of 1 and 3 take turns (1, 3, 1, 3), and 1 and 3 are not neighbors. That is the whole test: *if every switch is flipped exactly twice, the play can be shrunk exactly when no two switches that are not neighbors take turns.* The shortest play that cannot be shrunk is 1 3 1 3. The play 1 2 1 2 looks the same and shrinks at once.

**Twelve lamps on a dodecahedron.** A lamp may be half lit together with another only if their faces touch. Call the top T and the bottom B. The faces 1 to 5 go around the top, and 6 to 10 go around the bottom so that 6 touches 1 and 2, 7 touches 2 and 3, and so on to 10, which touches 5 and 1. The same test works.

~~~
A   10 9 5 10 4 9 5 3 8 4 2 T 3 1 2 T 6 1 7 B 6 8 7 B      shrinks to nothing
B   10 9 5 10 4 9 5 3 8 4 2 T 1 3 2 T 6 1 7 B 6 8 7 B      never, since 3 1 3 1 take turns
~~~

**Genus two with five studs.** Five bars $a,b,c,d,e$ have positions 0, 1, 2. Five studs forbid $a_1c_1$, $b_1d_1$, $b_0c_0$, $b_2e_1$ and $c_2e_1$, where $b_0c_0$ means $b$ at 0 together with $c$ at 0. There are 126 legal poses, and they form a closed surface with two handles.

## Bars, studs and the space of poses

Bar $i$ slides on its own straight track and has positions $0,1,\dots,m_i$ with $m_i\ge1$. A *stud* forbids one position of one bar together with one position of another. Let $P$ be the set of legal poses and $|P|$ the union of all unit segments, squares, cubes and so on whose corners are all legal. Two plays are *deformable* into each other when they are so in $|P|$. For two bars $i,j$ let $|R_{ij}|$ be the same union in the plane of these two bars alone.

A point $x$ of the box lies in $|P|$ exactly when $(x_i,x_j)\in|R_{ij}|$ for every pair, since the corners of the smallest cell of $x$ are legal exactly when all their pairs are. So $|P|$ is the exact space of continuous motion if every pair of bars runs in a slot of shape $|R_{ij}|$. With studs of half-width strictly between 1/2 and 1 the continuous space is thicker and shrinks back onto $|P|$ by the [crossbar retraction](crossbar_retract.md).

## The halfway rule

Let $L$ be a finite graph on $n$ bars with three positions each. Bars that are not joined in $L$ may not both be halfway. Let $K$ be the clique complex of $L$, whose simplices are the sets of pairwise joined bars.

**Theorem 1.** *(a) After moving the middle position to 0, $|P|$ is the union of the cubes $[-1,1]^s\times\{-1,1\}^{\text{rest}}$ over all cliques $s$. This is the real moment-angle complex of $K$. It is connected.*

*(b) Closed plays from a pose without halfway bars, up to deformation, are the words in the bars in which every bar occurs an even number of times, modulo $aa=1$ and $ab=ba$ for joined $a,b$. This group is the commutator subgroup of the right-angled Coxeter group of $L$. Spheres of every dimension from two on can be shrunk.*

*(c) If $K$ is homeomorphic to a sphere of dimension $d-1$, then $|P|$ is a closed orientable aspherical $d$-manifold.*

*(d) $H_k(|P|)$ is the direct sum of the reduced groups $\tilde H_{k-1}(K_J)$ over all sets $J$ of bars, where $K_J$ is the part of $K$ on $J$.*

**Proof.** (a) Let $h$ be the set of bars of a point $x$ that are not at an end. The smallest cell of $x$ has a corner at which exactly the bars of $h$ are halfway, and at its other corners fewer are. So $x\in|P|$ exactly when $h$ is a clique. From any pose move the halfway bars to the end $-1$ and then bring the other bars to $-1$ one at a time. Every pose on the way is legal.

(b) By (a) the space is built from the poses without halfway bars, one edge for each flip and one square for each pair of joined bars, with larger cubes that do not matter for loops. Hence plays up to deformation are words modulo the two relations. A word is a closed play exactly when each bar occurs evenly often. The quotient of the Coxeter group by commutators is $(\mathbb Z/2)^n$, which counts flips modulo two. All links of these corners are equal to $K$, and $K$ contains every clique of its graph. By [Gromov's lemma](https://people.math.osu.edu/davis.12/exotic.pdf) (Lemma 6.1 there) the cube complex is nonpositively curved, so its universal cover is contractible.

(c) Every point of the cube complex in (a) lies in the open star of a corner. This star is the open cone on $K$, an open $d$-ball ([Davis, Proposition 3.2](https://people.math.osu.edu/davis.12/exotic.pdf)). By (d) the top homology is $\mathbb Z$, so the manifold is orientable. Part (d) is a known formula, see [Ilyasova, Theorem 2.7](https://arxiv.org/pdf/1909.01879). $\square$

**The test for plays.** By the solution of the word problem in Coxeter groups (Tits) a play can be shrunk exactly when exchanges of joined bars and cancellations empty it. Nothing ever has to be inserted. If every bar occurs exactly twice there is a shorter test. Suppose two bars $a,b$ that are not joined take turns. Forgetting all other bars respects both relations and leaves $abab$, which is not trivial when $a$ and $b$ do not commute. Suppose now that no such pair takes turns. Take a bar $x$ whose two flips are closest together. Every bar flipped between them is flipped there once, so it takes turns with $x$ and is joined to $x$. Hence the two flips of $x$ can be brought together and cancelled, and we continue with the other bars.

**A ring of $n\ge4$ bars** gives a closed orientable surface with Euler characteristic $2^n-n2^{n-1}+n2^{n-2}=2^{n-2}(4-n)$, so its genus is $1+(n-4)2^{n-3}$. There are $2^{n-2}(4+3n)$ poses. Four bars give the torus that attains [the bound of two straight bars for each commuting loop](guide_limit.md).

**The dodecahedron.** Join two of twelve bars when their faces touch. The clique complex is the surface of the icosahedron, a sphere. The reflections in the faces of the right-angled dodecahedron in hyperbolic space satisfy exactly the relations in (b) and generate this Coxeter group. So $|P|$ is the quotient of hyperbolic three-space by the commutator subgroup, which has index $2^{12}$. It is a closed hyperbolic manifold made of 4,096 right-angled dodecahedra. Each dodecahedron belongs to one pose without halfway bars, and moving a bar through halfway means stepping through a face. There are 69,632 poses. The Betti numbers are

$$1,\ 935,\ 935,\ 1$$

over the rationals and over the field with two elements. The first homology is $\mathbb Z^{935}$, since all pieces $K_J$ lie in a sphere and have no torsion.

| Bars | Joined when | Poses | Space | Betti numbers |
|---|---|---|---|---|
| 4 | neighbors in a ring | 64 | torus | 1, 2, 1 |
| 5 | neighbors in a ring | 152 | genus 5 | 1, 10, 1 |
| 6 | neighbors in a ring | 352 | genus 17 | 1, 34, 1 |
| 7 | neighbors in a ring | 800 | genus 49 | 1, 98, 1 |
| 6 | corners of an octahedron, except opposite ones | 512 | three-torus | 1, 3, 3, 1 |
| 12 | faces of a dodecahedron that touch | 69,632 | closed hyperbolic three-manifold | 1, 935, 935, 1 |

**Higher dimensions.** The graph of the $d$-dimensional octahedron gives the $d$-torus with $2d$ bars. Two machines side by side give the product of their spaces. In each dimension from four on there are non-simply connected homology spheres of dimension $d-1$. If $K$ is one of them, $|P|$ is homotopy equivalent to a closed aspherical manifold whose universal cover is not Euclidean space ([Davis, Theorem 9.5](https://people.math.osu.edu/davis.12/exotic.pdf)). The space $|P|$ itself is not that manifold. Near each pose without halfway bars it is a cone on $K$, and the manifold is obtained by replacing these cones with contractible manifolds that have the same boundary.

## Half as many dimensions as bars

A *hole* of the pair $i,j$ is a bounded piece $A$ of the plane outside $|R_{ij}|$. Studs in neighboring places, also diagonally, belong to the same hole. Pieces that reach past the end of a track are not bounded. The *range* of $A$ on bar $i$ is the smallest closed interval that contains the $i$-coordinates of $A$. Let $W$ be the unbounded piece of the plane outside the closure of $A$. Its boundary is a finite plane graph in $\partial A\subseteq|R_{ij}|$, and every edge of it has $W$ on one side and $A$ on the other. This graph separates $A$ from $W$. A smallest part of it that still does so is a simple closed curve $c_A$, with $A$ inside. It lies in the closure of $A$, hence inside the ranges, and every edge of $c_A$ has $A$ on its inner side.

Let $N=2d$. Split the bars into $d$ pairs and choose one hole for each pair. The choice is *independent* when bars of different pairs never meet a stud while each stays in its range. Then the product of the $d$ curves $c_A$ lies in $|P|$. It is a $d$-torus.

**Theorem 2.** *Let N straight bars have any closed rules on pairs, and let X be the space of legal positions.*

*(a) $\check H^k(X)=0$ for all $k>N/2$, with any coefficients.*

*(b) If $N=2d$ and the rules are given by studs, then $H_d(|P|)$ is free. A basis is given by the tori of the independent choices.*

*(c) If a component of $|P|$ is a closed d-manifold, then $N\ge2d$. If $N=2d$, the component is a product of d flat rings.*

*(d) If $|P|$, or a component of it, only has the homotopy type of a closed connected d-manifold $M$, the same bound holds, and $N=2d$ forces $M$ to have the homotopy type of the torus.*

**Proof of (a).** For a pair $e$ of bars let $O_e$ be the set of points of its plane that are not allowed. It is open and contains everything outside a large disk. Let $U_e\subseteq\mathbb R^N$ be the set of points whose coordinates in $e$ lie in $O_e$. The union of all $U_e$ is the complement of $X$. We write $H_q(Y,\infty)$ for the homology of $Y$ relative to its part outside a large box. Alexander duality in the sphere $\mathbb R^N\cup\{\infty\}$ gives

$$\check H^k(X)\cong H_{N-1-k}\Big(\bigcup_eU_e,\infty\Big)\qquad(k\ge1).$$

The cover by the sets $U_e$ gives a spectral sequence that starts with the groups $H_q(U_I,\infty)$, placed in total degree $|I|-1+q$. Here $I$ is a nonempty set of pairs and $U_I$ is the intersection of its members. If the pairs in $I$ involve $v$ bars, then $U_I$ is a product of an open set in $\mathbb R^v$ with $\mathbb R^{N-v}$. So its relative homology vanishes for $q<N-v$. Since $v\le\min(N,2|I|)$, a nonzero term has total degree at least

$$|I|-1+N-\min(N,2|I|)\ \ge\ N/2-1 .$$

Hence $H_m(\bigcup U_e,\infty)=0$ for $m<N/2-1$, which is the claim.

**Proof of (b).** Let $N=2d$. In total degree $d-1$ equality must hold. This forces $|I|=d$, $v=2d$ and $q=0$, so $I$ is a splitting $M$ of the bars into pairs. The term is then the tensor product of the groups $H_0(O_e,\infty)$ for $e\in M$. It is free with one generator for each choice of holes $A_e$. What can kill a generator comes from sets $I$ of $d+1$ pairs with $v=2d$ and $q=0$. If such a set contains a splitting $M$, then it is $M$ with one more pair $f$, and $M$ is the only splitting inside it. Each component of $U_I$ lies in one product of pieces $A_e$ and maps to plus or minus that generator, or to zero if one of the pieces is unbounded. Therefore $H^d(|P|)$ is free, and the choices whose product misses every $U_f$ form a basis. These are the independent ones.

It remains to compare with the tori. For a choice $(M,A)$ pick a point in each $A_e$. Let $\omega\in H^d(|P|)$ be the product of the $d$ winding numbers around these points. Evaluate it on the torus $T'$ of an independent choice $(M',A')$. If $M\ne M'$, some $e\in M$ consists of bars from different pairs of $M'$. On $T'$ these two bars stay in a full rectangle of allowed positions, so their winding number vanishes and $\omega(T')=0$. If $M=M'$, then $\omega(T')=\pm1$ when each $A_e$ lies inside the curve around $A'_e$, and $\omega(T')=0$ otherwise. If $A_e\neq A'_e$ lies inside that curve, then so does the curve around $A_e$, since it lies in the closure of $A_e$. The two curves are different, because the inner side of a common edge would belong to both holes. So the curve around $A_e$ encloses a smaller area. So after sorting by enclosed area the matrix of all values is triangular with entries $\pm1$ on the diagonal. The tori are therefore independent, and they generate $H_d(|P|)$ up to torsion. There is no torsion because $H^{d+1}(|P|)=0$ by (a). The same argument works with coefficients in the field of two elements.

**Proof of (c).** Let $S$ be the component. Its top homology modulo two is not zero, so $d\le N/2$. If $N=2d$, then by (b) one of the tori lies in $S$. A closed $d$-manifold inside a connected $d$-manifold is all of it.

**Proof of (d).** The bound follows from (a) modulo two. Let $N=2d$. By (b) the group $H_d(|P|)$ is free of the same rank as modulo two, so $M$ is orientable, and one torus $T$ generates $H_d(M)$. The map $T\to M$ has degree $\pm1$ and is therefore onto on fundamental groups. So the group of $M$ is abelian. By [the guide theorem](guide_limit.md) $M$ is aspherical. Its group is then free abelian, and its rank is $d$. $\square$

For a machine whose space is an $m$-torus, (a) gives $2m\le N$ by duality alone. [The guide theorem](guide_limit.md) proves more in this case, since it treats commuting loops inside any space. The same count works when $c$ of the tracks are circles. Duality in $\mathbb R^{N-c}$ times a $c$-torus then gives $\check H^k(X)=0$ for $k>(N+c)/2$, because $2|I|$ still bounds the number of straight bars involved. (For $k\le c$ there is nothing to prove, since $c\le(N+c)/2$.) Equality again gives only tori, so a wheel counts as two bars. A bar with only two positions counts nothing ([second reading, repair 3](manifold_bars_review.md#repair-3-wheels-count-twice-two-position-bars-count-nothing)). If rules may involve $r$ bars at once, use $v\le r|I|$. The result is $\check H^k(X)=0$ for $k>N(1-1/r)$. This is sharp: split the bars into groups of $r$ and forbid only that all bars of a group are halfway. The space is then a product of spheres of dimension $r-1$.

## Five bars for every genus

**Theorem 3.** *For every $g\ge2$ there are five straight bars whose space of poses is the closed orientable surface of genus $g$. Four of them have three positions and the fifth has $2g-1$. There are $3g-1$ studs.*

By Theorem 2 four bars give no closed surface other than the torus, not even up to homotopy. So five is the least number. This stays true for every shape of collision between two bars, with or without clearance, and when the surface is only a separate piece of the space or only its homotopy type is asked for ([second reading, Theorem A](manifold_bars_review.md#repair-2-five-bars-are-needed-for-every-shape-of-collision)).

**Construction.** Let $h=g-1$. If $h$ is odd put $C=\{0,4,8,\dots\}$ with $(h+1)/2$ elements. If $h$ is even put $C=\{2,6,10,\dots\}$ with $h/2$ elements. Bar $c$ has positions $0,\dots,m$ with $m=\max C+2$. Bars $a,b,d,e$ have positions 0, 1, 2. The rules are these.

1. If $a=1$, then $c$ is $0$ or $m$.
2. $b$ and $d$ are not both 1.
3. If $b=0$, then $c$ is not in $C$.
4. If $e=1$, then $b\le1$ and $c$ is at distance at most one from $C$.

**Proof.** Rules 1 and 2 let $(a,c)$ and $(b,d)$ run around two rings, so without the other rules $(a,b,c,d)$ moves on a torus. Rule 3 removes the cells that touch certain closed sets $\alpha\times\beta$. Here $\beta$ is the side $b=0$ of the second ring. On the first ring $\alpha$ is the side $c=0$ if $0\in C$, and it is one of the two points with $c=k$ for each other $k\in C$. In all there are $h$ such sets. Let $\alpha^+$ and $\beta^+$ be the arcs that are one step longer at both ends. Each removed set is an open disk whose closure $\alpha^+\times\beta^+$ is a closed disk. These closed disks are disjoint because elements of $C$ differ by at least 4 and $m-\max C=2$. What remains is a torus $\Sigma$ with $h$ holes.

For $e=0$ and $e=2$ the other bars move on all of $\Sigma$. For $e=1$ rule 4 keeps exactly the cells of the torus in the closed disks $\alpha^+\times\beta^+$. Of these $\Sigma$ contains only the boundary circles. So $|P|$ consists of two copies of $\Sigma$ joined by a cylinder along each boundary circle. It is connected, closed and orientable. Its Euler characteristic is $2(-h)=2-2g$. $\square$

**Two long bars.** If $b$ may be long as well, much less travel is enough. Let $c$ have positions $0,\dots,4k$ and $b$ positions $0,\dots,4l$. Let $(a,c)$ and $(d,b)$ run around rings as before, forbid $b$ and $c$ to be both of the form $4j+2$, and let $e=1$ forbid all multiples of 4 on $b$ and on $c$. Each forbidden pair now removes four small disks from the torus, one for each choice of ends for $a$ and $d$. The same argument gives genus $1+4kl$.

With products we get the analogous statement in all dimensions. For $d\ge2$ a closed $d$-manifold other than the torus needs at least $2d+1$ straight bars. This is attained by a surface of genus two times a $(d-2)$-torus.

**Small machines.** With three positions on each of five bars and five studs one gets genus 2, 3 and 5.

| Genus | Studs | Poses |
|---|---|---|
| 2 | $a_1c_1,\ b_1d_1,\ b_0c_0,\ b_2e_1,\ c_2e_1$ | 126 |
| 3 | $a_1c_2,\ a_1d_1,\ b_1c_0,\ b_1d_1,\ c_1e_1$ | 140 |
| 5 | $a_1c_1,\ a_1d_1,\ b_1d_1,\ b_1e_1,\ c_1e_1$ | 152 |

A complete search with a SAT solver looked at all machines whose space consists of closed surfaces only. With three positions on each of five bars the surfaces of genus at least two have genus 2, 3 or 5, and the table shows the least numbers of poses. A fourth position on one bar adds nothing. A fourth position on two bars adds genus four, for instance with

$$a_0b_0,\ a_3b_2,\ a_3b_3,\ a_1c_1,\ a_0d_1,\ a_2e_1,\ b_0c_1,\ b_1d_1,\ b_2d_1,\ b_2e_1$$

and 194 poses. All surfaces found are orientable. A second search with another program gave the same genera and the same least numbers for three positions on each bar, also for surfaces that are only a separate piece of the space. The checker below confirms the examples and does not repeat the search. With bars alone no closed surface of genus at least two has fewer than 15 positions in all. With two wheels and one bar, 11 positions and 38 poses are enough for genus two ([second reading](manifold_bars_review.md)).

## Reproduce

~~~console
python -B lab/manifold_bars.py --ring 5
python -B lab/manifold_bars.py --genus 4
python -B lab/manifold_bars.py --dodecahedron
python -B lab/manifold_bars.py --play 1523124354
python -B lab/test_manifold_bars.py
~~~

The test lists the poses from the studs and ignores the constructions. For rings with up to seven bars, the octahedron and genus 2 to 12 it checks connectedness, every link, the Euler characteristic, orientability and the ranks of homology modulo 2 and modulo a large prime. For the dodecahedron it checks the link for every set of halfway bars, counts the poses and computes the Betti numbers in two ways. Theorem 2 is compared with a direct computation of homology on about 300 random machines with three to six bars. The test for plays is compared with the matrices of the reflection representation.

## Limits and open points

The theorems are written proofs. A [second reading](manifold_bars_review.md) confirmed them, and its repairs are included here. The tracks are ideal and nothing has been built. With positive clearance the space of motion is a thickening with the same shape and not itself a surface. Theorem 2 concerns parts with one coordinate each and rules on pairs. A plate with two coordinates escapes it, as the [two-cube sphere](guide_limit.md) shows.

* Which closed surfaces without orientation occur? Some do. Eight bars with three positions each have one of Euler characteristic $-24$ as their space of poses, and up to homotopy every genus from six on occurs ([second reading, Theorem B](manifold_bars_review.md#the-count-as-one-theorem)). Four bars give none by Theorem 2. The projective plane, the Klein bottle and the surface of Euler characteristic $-1$ never occur, because their groups do not embed in a right-angled Artin group ([Crisp and Wiest, Theorem 3](https://arxiv.org/pdf/math/0303217)). The searches above with five bars found no surface without orientation. So the least number of bars lies between 5 and 8.
* What is the least number of straight bars for a closed hyperbolic three-manifold? It lies between 7 and 12.
* How many positions does the longest of five bars need for genus $g$? One long bar with $2g-1$ positions suffices, and two long bars with about $2\sqrt g$ when $g-1$ is four times a square.

## Prior work

Theorem 1 is known mathematics in another language. Spaces of this kind and their groups go back to Davis. The surface of the ring of $n$ bars, with its genus, was found by [Servatius, Droms and Servatius](https://users.wpi.edu/~bservat/surface.pdf) in 1989 as a set of squares of the $n$-cube. [Ghrist and Peterson, Example 5.2](https://www2.math.upenn.edu/%7Eghrist/preprints/statecpx.pdf) describe the same complexes as state complexes of systems with one two-way switch for every vertex of a flag sphere, compute the Euler characteristic and find the torus for four. The facts on the commutator subgroup, asphericity, the genus for a cycle and the homology formula are collected in [Ilyasova's paper on polyhedral products](https://arxiv.org/pdf/1909.01879) (Proposition 2.4, Theorem 2.7 and the proof of Theorem 3.3). [Garrison and Scott](https://arxiv.org/pdf/math/0107116) study the manifolds made of only eight right-angled dodecahedra, and recall that the first known closed hyperbolic three-manifold, by Löbell, is built from a right-angled polyhedron in this way. This note adds the reading as a machine of straight bars with studs between pairs, the plays, and Theorems 2 and 3, which a short search did not find elsewhere. Ghrist and Peterson ask in Question 6.5 which spaces are state complexes. Theorem 2 answers a small part of the corresponding question for a fixed number of straight bars. The number five belongs to straight tracks. By a theorem of Kuperberg every closed orientable surface except the sphere embeds in a product of two graphs ([Theorem 1.3 there](https://arxiv.org/pdf/0712.3470)), so two parts on branched tracks give every genus from one on.
