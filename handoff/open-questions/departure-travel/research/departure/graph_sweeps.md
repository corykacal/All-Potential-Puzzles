# Finite graphs miss the second wall of a shell

Does it suffice to test a mechanism on families of plays indexed by finite graphs, or is a family with infinitely many shrinking circles really needed? Finite graphs do not suffice, so among one-dimensional parameter spaces something like the shrinking circles is needed. There is one device over the cone on a spherical shell that follows every family indexed by a finite graph, with both hidden ends prescribed, while no device over that cone follows the shrinking circles.

Status: the device and its lifting theorem, the torus test and the list of links allowed by finite graphs are reviewed (complete proof that passed a complete [second reading](graph_sweeps_review.md)). The last two rest on the exit bounds of the linked notes. The failure for shrinking circles is the theorem of [the compact probe](compact_probe.md), reread twice without finding a gap. The second reading also proves that a single disk of parameters can replace the torus. That addition is written, with no second reading of its own. Nothing here is Lean-accepted. No earlier result found after a short search.

## The two requests

Use the [exit model](exit_links.md#rules-and-classification). A device over a finite complex $K$ is a continuous surjection $D:X\to|K|$ from a second-countable manifold without boundary, semialgebraic in Euclidean charts. Let $J$ be a parameter space. A **request** is a continuous map $\gamma:J\times[0,1]\to|K|$ with a continuous map $\sigma:J\to X$ such that $D\sigma=\gamma(\cdot,0)$. A **solution** is a continuous $\Gamma:J\times[0,1]\to X$ with $D\Gamma=\gamma$ and $\Gamma(\cdot,0)=\sigma$. When both ends are prescribed, a second map $\sigma'$ with $D\sigma'=\gamma(\cdot,1)$ is given and $\Gamma(\cdot,1)=\sigma'$ is required too.

The compact probe fixes one space $A$, a unit interval with a circle attached at each $2^{-n}$, and says that *some* device solves *every* request on $A$ exactly when $K$ satisfies the section link test. The question is whether $A$ may be replaced by all finite graphs. There are two possible orders, one device for all graphs or a device chosen for each graph. The result below gives one device for all graphs, so the answer is no in both orders.

**Theorem.** Let $K=C(S^2\times[-1,1])$, the cone on a spherical shell.

1. A device $S^2\times S^7\to K$ solves every request on every finite graph, also with both ends prescribed.
2. A device $S^2\times S^6\to K$ solves every request on every finite graph with the final poses free.
3. No device in any dimension solves every request on $A$.

Part 3 is the compact probe, since the link $S^2\times[-1,1]$ of the tip has a nontrivial second homotopy group. We prove 1 and 2.

## The device

Write points of $K$ as $[r;p,h]$ with radius $r\in[0,1]$, direction $p\in S^2$ and height $h\in[-1,1]$. All $(p,h)$ coincide at $r=0$.

Regard $S^3$ as the unit quaternions and $S^2$ as the unit quaternions with real part zero. On the closed unit ball $B^3$ put
$$ q(v)=(2|v|^2-1)+2\sqrt{1-|v|^2}\;v\in S^3 . $$
This sends the whole boundary sphere to $1$ and maps the open ball homeomorphically onto $S^3\setminus\{1\}$. Also $|q(v)-1|=2\sqrt{1-|v|^2}$.

Let $T=\{(r,V,\eta)\in\mathbb R\times\mathbb R^3\times\mathbb R: |V|\le r,\ |\eta|\le r,\ r\le1\}$, a convex body in $\mathbb R^5$, and
$$ \pi(r,V,\eta)=\min(1-r,\ r-|V|,\ r-|\eta|) . $$
The function $\pi$ is concave on $T$ and positive exactly in its interior. Hence for $m\ge1$
$$ \Sigma_m=\{(x,e):x\in T,\ e\in\mathbb R^m,\ |e|=\pi(x)\} $$
is the boundary of the convex body $|e|\le\pi(x)$ in $\mathbb R^{5+m}$, a sphere of dimension $4+m$. For $r>0$ write $V=rv$ and $\eta=rh$. The device is
$$ D_m:S^2\times\Sigma_m\to K,\qquad D_m(P,(r,rv,rh,e))=[r;\ q(v)^{-1}P\,q(v),\ h]. $$
At $r=0$ it reads the tip. It is continuous, semialgebraic and onto. The coordinate $v$ turns the sphere of directions, $P$ is a base direction that may drift, and $e$ only closes the source up to a manifold without boundary. We use $m=3$ for part 1 and $m=2$ for part 2.

## Two facts about the plane

**Circle fact.** Let $U$ be a relatively open subset of a closed square $Q$. Every principal circle bundle on $U$ is trivial. Let $\rho:\mathbb R^2\to Q$ be the nearest point map. The bundle pulls back to the open set $\rho^{-1}(U)$ of the plane, where second integral cohomology vanishes, and restricts back to $U$.

Let $C$ be a union of closed sides of $Q$ and $U_0=U\cap C$. If $U_0$ is not the whole boundary circle, it is a disjoint union of relatively open intervals of $C$. Then every continuous map $\theta:U_0\to S^1$ extends to $U$. Choose a continuous real angle on each interval. This is a continuous real function on $U_0$, which is closed in the metric space $U$, so Tietze's theorem extends it. If $U_0$ is the whole boundary, the same holds for maps $\theta$ of degree zero.

**Sphere fact.** Let $E$ be a subset of the plane. Every continuous map to $S^2$ from a relatively closed subset of $E$ extends to $E$, since $E$ has covering dimension at most two. This is the [sphere characterization of dimension](https://msp.org/agt/2005/5-4/agt-v5-n4-p20-s.pdf#page=1).

## Lifting over one square

**Lemma.** Let $Q=[0,1]\times[0,1]$ with parameter $s$ and time $t$, let $C$ be a nonempty union of closed sides of $Q$, and let $\gamma:Q\to K$ be continuous. Suppose a continuous lift over $C$ is given. It extends to a lift over $Q$ through $D_3$. It also extends through $D_2$ if $C$ is not the whole boundary.

Write $\gamma=[r;p,h]$. Here $r$ is continuous on $Q$, and $p,h$ are continuous on the open set $U=\{r>0\}$. Put $Z=Q\setminus U$ and $U_0=U\cap C$. The given lift consists of $P_0:C\to S^2$, $v_0:U_0\to B^3$ and $e_0:C\to\mathbb R^m$, with $p=q(v_0)^{-1}P_0\,q(v_0)$ on $U_0$. Let $H(x)=x^{-1}\mathbf i x$ be the Hopf map $S^3\to S^2$. Its fibers are the orbits of left multiplication by the circle $e^{\mathbf i\theta}$.

**Step 1, lift the direction to $S^3$.** The bundle $P_0^*H$ on $C$ is trivial, since $C$ is a union of arcs or a circle and the circle group is connected. So there is $a_0:C\to S^3$ with $H(a_0)=P_0$. On $U_0$ put $b_0=a_0\,q(v_0)$. Then $H(b_0)=p$. By the circle fact there is $b':U\to S^3$ with $H(b')=p$. On $U_0$ we have $b_0=\theta b'$ with $\theta:U_0\to S^1$ continuous. If $U_0$ is the whole boundary circle, multiply $a_0$ on the left by a map $C\to S^1$ of degree $-\deg\theta$. This keeps $H(a_0)=P_0$ and makes the new $\theta$ have degree zero. In all cases $\theta$ extends to $U$, and $b=\theta b'$ satisfies
$$ b:U\to S^3,\qquad H(b)=p,\qquad b=a_0\,q(v_0)\ \text{on }U_0 . $$

**Step 2, move the ball coordinate and let the base drift.** Extend $a_0$ to a continuous $a:Q\to S^3$, possible because $S^3$ is 2-connected. On $U$ put $c=a^{-1}b$ and $\mu=|c-1|$. On $U_0$ we have $c=q(v_0)$. We choose $v:U\to B^3$ continuous with
$$ v=v_0\text{ on }U_0,\qquad |q(v)-c|\le 2r . $$
On the closed set $\mu\ge r$ of $U$ take $v=q^{-1}(c)$, which is continuous since $c\ne1$. On $B=\{\mu\le r\}$ put $v=\sqrt{1-\mu^2/4}\;\omega$ with $\omega:B\to S^2$ still to be chosen. The factor is at least $\sqrt3/2$ because $r\le1$. On the part $\mu=r$ of $B$ and on $B\cap U_0$ the value of $v$ is already known, has exactly this length, and the two prescriptions agree where they meet because $q$ is injective over $S^3\setminus\{1\}$. So $\omega$ is given continuously on a closed subset of $B$. Extend it by the sphere fact. On $B$ both $q(v)$ and $c$ have distance $\mu\le r$ from $1$, which gives the estimate.

Now put $P=H\big(b\,q(v)^{-1}\big)=q(v)\,p\,q(v)^{-1}$ on $U$ and $P=H(a)$ on $Z$. The reading is $q(v)^{-1}Pq(v)=p$, as required. On $U$
$$ |b\,q(v)^{-1}-a|=|b-a\,q(v)|=|c-q(v)|\le 2r , $$
so $P$ is continuous at every point of $Z$, hence on $Q$. On $C$ it equals $P_0$.

**Step 3, the last coordinate.** With $V=rv$ and $\eta=rh$ on $U$ and zero on $Z$, the map $x=(r,V,\eta):Q\to T$ is continuous. Let $W=\{\pi(x)>0\}$. On $W\cap C$ the unit vector $e_0/\pi(x)$ is given. Extend it to $\omega':W\to S^{m-1}$. For $m=3$ use the sphere fact. For $m=2$ the set $W\cap C$ is a disjoint union of intervals, since $C$ is not the whole boundary, and the circle fact applies. Put $e=\pi(x)\,\omega'$ on $W$ and $e=0$ elsewhere. This is continuous because $|e|=\pi(x)$. The lift $(P,(x,e))$ has reading $\gamma$ and extends the given one. This proves the lemma.

## From squares to finite graphs

Let $J$ be a finite graph with a request.

*Initial poses only, $m=2$.* At a vertex apply the lemma to the family constant in $s$, with $C$ the side $t=0$, and keep the part over $s=0$. For each edge apply the lemma with $C$ the side $t=0$ and the two sides over the ends of the edge, where the lift is already chosen. The pieces agree at the vertices.

*Both ends, $m=3$.* At a vertex use the same constant family with $C$ the sides $t=0$ and $t=1$. For each edge take $C$ to be the whole boundary.

This proves parts 1 and 2. The same argument works for every locally finite graph, since continuity can be checked one edge at a time. $\square$

## Where the circles make the difference

In step 1 the lift $b$ can arrive at the end of a request with an extra turn $e^{\mathbf i\theta}$ compared with its start. Request the sphere class of the compact probe on a short parameter arc. The arrival phase then turns once around as the parameter crosses that arc. Over an arc this does no harm, because the two ends may already carry different phases. Infinitely many short arcs accumulating at one point of an arc, each asking for one turn, are solved by letting the phases add up. The phases are unbounded, but they are unwound while the radius is still small, where everything is close to the tip.

On an attached circle the two ends of the arc are the same pose, so its turn cannot be handed to a neighbor. A finite graph has only finitely many independent circles, and one surplus turn on each of them is allowed. With infinitely many circles shrinking to a point, continuity at that point would force the turn to be zero on all late circles. This is exactly the difference between the two tests.

## What finite graphs do detect

**Proposition.** Suppose some device over a finite connected four-dimensional $K$ solves all requests on the circle. Then $K$ is pure, each ridge lies in at most two facets, links of codimension two are connected, and links of codimension three and four are simply connected. Every vertex link is then a three-sphere with $k\ge0$ disjoint open balls removed.

*Proof.* Requests constant in the parameter give departure, so the [necessary tests](exit_links.md#necessary-link-tests-in-every-dimension) hold. Let $L$ be the link of a face $\sigma$ of codimension $c\ge3$. In a source ball $B$ around a pose $x$ over the interior of $\sigma$, the inverse image $F$ of that face has a $(c-2)$-connected complement in $B$. Given a loop in $L$, depart from the constant pose $x$ radially in the directions of the loop. At a small positive time the lifted loop lies in $B\setminus F$ and contracts there. Its directions are the given loop, so it contracts in $L$. Codimension three links are therefore spheres or disks. A vertex link is a compact simply connected PL three-manifold, its boundary components are spheres by duality, and capping them gives a simply connected closed manifold, which is a three-sphere. $\square$

So finite graphs already exclude the quotient links and the projective-plane tips that [individual paths](bridge_atlas.md) allow. Among four-dimensional complexes the only defect they can miss is a vertex link with two or more walls. The section test allows $k\le1$ only. The theorem shows that $k=2$ is really missed.

**A torus replaces the infinite family.** *Some device over $K$ solves all requests on the single space $S^1\times S^1$ exactly when $K$ passes the section link test.* If the test holds, use the [compact family theorem](section_extension.md) for parameter dimension two. Conversely project the torus to one circle factor. This turns every request on a circle into one on the torus, and restricting a solution to a copy of that circle solves the original, so the proposition applies. It remains to show $\pi_2(L)=0$ for a vertex link $L$. Given $\alpha:S^2\to L$, compose it with a degree-one map from the torus to $S^2$ and depart radially in these directions from a constant pose over the vertex. At a small positive time the lifted torus lies in $B\setminus F$, which is 2-connected, so it has zero class in second homology. Hence $\alpha$ sends the fundamental class of $S^2$ to zero in $H_2(L)$. As $L$ is simply connected, Hurewicz gives $\alpha=0$ in $\pi_2(L)$. $\square$

For four-dimensional targets the tests are therefore ordered as follows.

| Parameters | Detects |
| --- | --- |
| A point | Infinite fundamental group of a vertex link after deleting its projective-plane tips |
| All finite graphs, or one circle | In addition every link of codimension at least three that is not simply connected |
| One torus, or the interval with shrinking circles | In addition every vertex link with two or more walls |

The entries name what is detected for certain. Whether passing the middle test is always possible when its conditions hold is open.

## Physical version and dimension

The sources are closed PL manifolds up to semialgebraic homeomorphism, of dimension eight and nine. The [loose polyhedral realization of closed targets](surface_min.md#higher-dimensions-and-limits) follows every compact family with both ends prescribed, so the two decoders compose. This gives upper bounds of 23 loose movers for free final poses and 26 for both ends. These are existence statements for a calibrated reading of the full pose, with hidden travel unpriced. No minimum is claimed. The [disk test](finite_lifts.md#a-disk-and-a-sphere-suffice-for-the-lower-bounds) gives the lower bounds five and six, its disk and sphere being an arc and a circle here. It uses only departure at a boundary ridge and no section.

## What was checked by program

`python3 -B lab/test_graph_sweeps.py` runs in under a second. In floating point it samples the formula for $q$, the reading identity and the concavity of $\pi$. It also lifts a degree-one sphere request through the Hopf map on a grid, finds exactly one turn in the arrival phase, and removes 0, 1 or 7 accumulated turns inside one column without changing the reading. It does not check the extension steps, which are proved above.

## Still open

* Is there a device for all finite graphs over the cone on a three-sphere with three or more balls removed? Steps 1 and 3 have direct analogues with a torus bundle in place of the Hopf bundle. What is missing is a replacement for $q$, a semialgebraic map from a ball onto the total space of that bundle whose fibers are connected and simply connected, together with base motions that act transitively.
* If all such cones have devices, can they be joined over every four-complex that satisfies the proposition?
* The least source dimension for the shell cone is between five and eight for free final poses, and between six and nine for both ends.

## Sources

* [Ungar, Conditions for a mapping to have the slicing structure property, Corollary 1](https://msp.org/pjm/1969/30-2/pjm-v30-n2-p18-p.pdf): a map of finite-dimensional compact ANRs that lifts homotopies of all polyhedra is a Hurewicz fibration. So a gap between polyhedral and compact parameters can occur only when the dimension of the parameters is limited, as it is here. The paper does not treat that limited case. Only its statements were read.
* [Dranishnikov's survey, p. 72](https://doi.org/10.1070/RM1984v039n05ABEH004088) is cited in the compact probe for the relation to extension of partial lifts. It was not read again for this note.
