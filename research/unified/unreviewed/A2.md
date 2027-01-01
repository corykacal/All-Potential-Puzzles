> Provisional. Written by one author and not independently reviewed. Do not cite as settled.

# What cannot coexist in one machine (target A, obstruction side)

**Status: PROVED UNDER HYPOTHESES.** Theorems 1 to 6 are proved below as abstract statements. Theorem 7 (coexistence) rests on the repository's written, not Lean-checked, notes `fewer_selectors.md`, `loose_path.md` and `departure.md`. The regularity hypothesis in Theorem 1 is used and I do not know whether it can be dropped. The list of obstructions is independent, but I do not prove it is complete for every possible formalization of the five requirements.

## Setting

* $K$ is a finite connected 2-complex. Vertices are states, edges are labelled by partial injections, and 2-cells fill closed edge paths. $K^1$ is the 1-skeleton, $d$ its path metric with unit edges. On vertices $d$ is shortest signed word length.
* $M$ is the space of captive poses, with any number of movers. A play is a continuous path in $M$. Reversed plays and waits are legal.
* $r:M\to K$ is a decoder, $j:K\to M$ a section, and $s_v=j(v)$ the registered seat of state $v$.
* A **reading** is a continuous $g:M\to\mathbb R$. Its travel on a play $\gamma$ is the total variation $V(g\gamma)\in[0,\infty]$. For several readings add the variations. $D(p,q)$ is the infimum of travel over plays from $p$ to $q$.

The five requirements are as follows.

* **C**, commands are decoded from visible markers. The strong form $C^*$ reads them from a shared controller alone.
* **S**, $M$ deformation retracts to $jK$ by $H_s$ with $H_0=1$, $H_1=jr$, $rH_s=r$.
* **D**, $D(s_v,s_w)=c\,d(v,w)$ for one constant $c>0$.
* **B**, at every budget the affordable plays have the homotopy type of the affordable paths in $K$.
* **I**, every path in $K$ from $r(p)$ lifts from every pose $p$ with exact timing.

## Theorem 1. A filled relation rules out a single reading

**Square lemma.** Let $Q$ be a closed square with sides $A,B,C,E$ in cyclic order and $u:Q\to\mathbb R$ continuous. Some level set of $u$ contains a connected closed set meeting both $A$ and $C$, or both $B$ and $E$.

*Proof.* First a fact. If a closed $Z\subset Q$ has no component meeting both $A$ and $C$, some path in $Q\setminus Z$ joins $B$ to $E$. By the cut-wire lemma for compact spaces, $Z=Z_1\sqcup Z_2$ with both parts closed, $Z\cap A\subset Z_1$ and $Z\cap C\subset Z_2$. Take a continuous function equal to 0 on $A\cup Z_1$ and 1 on $C\cup Z_2$. Approximate it within $1/8$ by a PL function and take a generic level near $1/2$. This level is a 1-manifold missing $Z$, $A$ and $C$. It meets $B$ in an odd number of points, so one of its arcs joins $B$ to $E$. The same holds with the two pairs of sides exchanged.

Let $t$ be the least number such that $\{u\le t\}$ has a component $P$ meeting $A$ and $C$. It exists by compactness. Suppose no component of $Z=\{u=t\}$ joins opposite sides. Then there are paths $\alpha$ from $B$ to $E$ and $\beta$ from $A$ to $C$, both missing $Z$. They cross, so $u-t$ has one sign on $\alpha\cup\beta$. If it is positive, $\alpha$ separates $A$ from $C$ and lies in $\{u>t\}$, so $\alpha$ meets $P\subset\{u\le t\}$, a contradiction. If it is negative, then $u\le t-\delta$ on $\beta$, contradicting the choice of $t$. $\square$

**Lemma (four points).** Let $X$ be path connected and simply connected, and let $g:X\to\mathbb R$ be continuous with locally path connected level sets. For all $p,q,r,s$ with finite mutual travel,
$$D(p,r)+D(q,s)\le\max\{D(p,q)+D(r,s),\ D(q,r)+D(s,p)\}.$$

*Proof.* Choose plays $A:p\to q$, $B:q\to r$, $C:r\to s$, $E:s\to p$ within $\epsilon$ of their infima. Together they form a loop, which extends to $F:Q\to X$. Apply the square lemma to $gF$. If a level continuum $L$ joins $a\in A$ to $c\in C$, then $F(L)$ is a connected subset of one level set of $g$. Components of that level set are path connected, so $a$ and $c$ are joined by a play of zero travel. Go $p\to a\to c\to r$ and $q\to a\to c\to s$ along $A$ and $C$. The two trips together use exactly $V(A)+V(C)$. The other case gives $V(B)+V(E)$. Let $\epsilon\to0$. $\square$

Since the points were arbitrary, $D$ satisfies the four-point condition, so every finite set of points embeds isometrically in a tree.

The hypothesis holds if $M$ and $g$ are semialgebraic, because semialgebraic sets are locally contractible. Raw and clipped marker coordinates on a contact-free or contact-permitting polyhedral pose space are of this kind. It also passes to covering spaces. Nothing is assumed about the filling map $F$ beyond continuity.

**Theorem 1.** Let the level sets of the reading $g$ on $M$ be locally path connected.

1. *Each filled relation.* Let $K$ contain a closed edge path of length $n\ge4$ that bounds in $K$ and whose $n$ vertices are distinct with $d$ equal to cyclic distance. Suppose $j$ exists, every edge play $j(e)$ can be replaced by a homotopic play of travel at most $c_2$, and $D(s_v,s_w)\ge c_1d(v,w)$. Then
$$c_2/c_1\ \ge\ \max\{\lfloor n/4\rfloor,\ 2\lfloor n/2\rfloor/(n-2)\}>1 .$$
For a commuting square the factor is at least 2. Exact proportionality is impossible, and the error is unbounded in the relation length.
2. *Exact classification.* Suppose $M$ is homotopy equivalent to $K$ through $r,j$. Call the meter **classwise exact** if in every homotopy class of plays between seats the infimum of travel is $c$ times the shortest edge-path length in that class. One classwise exact semialgebraic reading exists on some such $M$ if and only if the 1-skeleton of the universal cover of $K$, ignoring loops and parallel edges, is a **block graph**, meaning that every block is complete. For simply connected $K$, classwise exact is the same as D.

*Proof of 1.* The boundary loop of chosen edge plays is null-homotopic in $M$. The proof of the four-point lemma applies to this specific loop, without simple connectivity of $M$. Take $p,q,r,s$ at positions $0,1,\lfloor n/2\rfloor,\lfloor n/2\rfloor+1$. Opposite arcs have total lengths 2 and $n-2$, so $2c_1\lfloor n/2\rfloor\le c_2\max(2,n-2)=c_2(n-2)$. For the other bound cut the cycle at vertices into four arcs of length at least $\lfloor n/4\rfloor$. The square lemma joins points $a,c$ on opposite arcs at zero travel. Each of these points is in an edge play, and one end of that edge play is within travel $c_2/2$. These two ends are vertices of opposite arcs, so they have $d\ge\lfloor n/4\rfloor$ and $D\le c_2$. $\square$

*Proof of 2, necessity.* Lift $g$ to the universal cover $\widetilde M$. It is simply connected, its level sets are locally path connected, and the seats there have $D=c\tilde d$, with $\tilde d$ the edge-path metric upstairs. So $\tilde d$ satisfies the four-point condition. If a block is not complete it contains vertices $x,y,z$ with $y$ adjacent to both others and $\tilde d(x,z)=2$. A path of edges from $x$ to $z$ in the block avoids $y$. Embed the finitely many vertices involved in a tree. There $y$ is the midpoint of $x$ and $z$, so removing it separates them. Some consecutive pair $u,u'$ on the path lies on different sides, and $\tilde d(u,u')=\tilde d(u,y)+\tilde d(y,u')\ge2$, contradicting adjacency.

*Sufficiency.* Take $M=K$, or any $M$ with reading $h\circ r$. Let $T$ be the tree with a node for each vertex and each block upstairs, joined by edges of length $1/2$ for membership. Send each vertex to its node and each edge to the two-step path through its block. Send a loop half a unit toward an adjacent block and back, adding a whisker at a vertex if there is no block. Make one choice per deck orbit. Extend over the 2-cells equivariantly, which is possible because $T$ is contractible and the deck action is free. Let $\eta$ be $1/2$ at vertex nodes, 0 at block nodes and linear between them. It is deck invariant, so it descends to a PL function $h$ on $K$. The variation of $h$ on a path is the length of its image in $T$, hence at least the tree distance, which is $\tilde d$. Every edge costs 1. $\square$

Trees, unfilled graphs and filled triangles pass the test. A filled commuting square, or any isometric filled relation of length at least four, fails. The number of movers never enters.

## Theorem 2. Two readings always suffice

**Theorem 2.** For every finite connected simplicial or PL cell complex $K$ of **any** dimension there are PL functions $h_1,h_2$ on $K$ with
$$\min_\gamma\ \bigl(V(h_1\gamma)+V(h_2\gamma)\bigr)=d(x,y)\qquad\text{for all }x,y\in K^1 .$$
The edges may have arbitrary positive lengths. Two is optimal, by the commuting square.

*Proof.* Let $f$ on $K^1$ be zero at vertices and rise with unit slope to the middle of each edge. The variation of $f$ along any graph path from $x$ to $y$ is at least $d(x,y)$. Take a closed PL collar $U$ of $K^1$ with retraction $\pi:U\to K^1$ and a PL depth $\delta:U\to[0,1]$ that is 0 exactly on $K^1$ and 1 on the frontier. For a 2-cell this is an annulus next to its boundary. Put $h_1=f\pi$ and $h_2=N\delta$ on $U$ with $2N\ge\operatorname{diam}K^1$. Extend $h_1$ continuously and piecewise linearly over the rest, and put $h_2=N$ there. A path that stays in $U$ has $V(h_1\gamma)=V(f\pi\gamma)\ge d(x,y)$. A path that leaves $U$ has $V(h_2\gamma)\ge2N\ge d(x,y)$. A shortest edge path attains $d(x,y)$, since $h_2=0$ there. $\square$

So the interior shortcut is an obstruction to **one** reading only. The second reading is depth inside a relation. Word metrics of finite complexes do not embed as the variation of one real reading, and they always embed with two. Embedding the metric isometrically in an $\ell^1$ plane would be a stronger and unnecessary demand.

**What the choice costs.** Two ways around a relation become deformable into each other only at a budget that pays for the crossing. B refers to the budgeted path space of the metered complex $(K,h_1,h_2)$. It does not say that replacing one side of a relation by the other is free. For a commuting square the two plain coordinates on $[0,1]^2$ give free replacement. I have no proof that two readings give free replacement for all finite complexes. Hemispherical cells together with known length-preserving maps of surfaces to the plane ([Petrunin](https://arxiv.org/abs/1003.5621)) suggest a route for a Euclidean joint length, but I did not check one.

## Theorem 3. Directed prices

Let a directional meter charge $\sum_i a_iV^+(g_i\gamma)+b_iV^-(g_i\gamma)$ with $a_i,b_i\ge0$, where $V^\pm$ are upward and downward variation. The $g_i$ may be real or circle valued.

**Theorem 3.** Let $D$ be the infimum of such a meter.

1. If $a_i=b_i$ for all $i$ then $D$ is symmetric.
2. If all $g_i$ are real valued, $D(p,q)-D(q,p)=\Phi(q)-\Phi(p)$ whenever both are finite, where $\Phi=\sum(a_i-b_i)g_i$. Hence the differences $D(p,q)-D(q,p)$ sum to zero around every cycle of seats.
3. A forward-only cyclic command $v_1\to\dots\to v_n\to v_1$ with $n\ge3$ has directed distances 1 forward and $n-1$ for one step back. No meter as in 1 or 2 realizes them.
4. If in addition the relation $a^n=1$ is filled in $K$ and $j$ exists, circle-valued readings fail too, provided each step is available in its own homotopy class at price 1 up to arbitrarily small error.

*Proof.* Reversing a play exchanges $V^+$ and $V^-$. On a play of finite travel the price minus the reversed price is $\sum(a_i-b_i)(V^+-V^-)=\Phi(\text{end})-\Phi(\text{start})$. Terms with $a_i=b_i$ contribute nothing, and otherwise finite travel bounds one of $V^\pm$ and continuity of $g_i$ then bounds the other. Take infima for 1 and 2. In 3 the sum would be $n(1-(n-1))\ne0$. In 4 the loop of $n$ steps is null-homotopic in $M$, so all $g_i$ lift to real functions along a filling and the loop and its reverse have equal price. The loop costs at most $n+\epsilon$. The reverse consists of $n$ plays each costing at least $n-1$. This forces $n(n-1)\le n$, which is false for $n\ge3$. $\square$

*Sharpness.* If the cycle is not filled, one circle-valued angle with price 1 forward and $n-1$ backward per step realizes the directed cycle exactly. A ratchet counter therefore works exactly when the relation stays open. Property 2 is the known condition for a weightable quasi-metric.

## Theorem 4. Immediate departure limits the shape of $K$

Cited from the repository. Let $M$ be a manifold without boundary with a semialgebraic decoder.

* If $K$ is a graph, I holds on some such $M$ if and only if $K$ is a point, an interval or a circle (`departure.md`). A three-way fork is the minimal failure.
* If $K$ is a finite connected pure 2-complex, I together with a continuous section forces every edge into at most two 2-cells and every vertex link to be connected (`section_links.md`). Thus $K$ is a compact surface, with or without boundary.

The obstruction uses I and the local shape of $K$ alone. Neither the meter nor the number of movers can repair it. An arbitrarily short free wait removes it (`departure.md`).

## Theorem 5. A shared controller and immediate departure

Here $C^*$ means that the commands are read from a subset of the movers, called the controller. Write a pose as $(c,h)$ with $c$ the controller part. Let $W$ have one vertex, one edge per command and one cell per type of filled relation. Let $p:K\to W$ be the label map. $C^*$ provides a continuous $\kappa$ with $\kappa(c)=p(r(c,h))$ for all poses $(c,h)$. In `free_plate.md` all seats use one controller pose.

**Theorem 5.** Let $M$ be open in the product of pose manifolds, as it is when contact is forbidden. Suppose seats $(c_0,h_1)$ and $(c_0,h_2)$ of states 1 and 2 share the controller pose $c_0$. If signed command $a$ is legal at state 1 but not at state 2, the path in $K$ leaving state 1 along $a$ with no initial wait does not lift from the seat $(c_0,h_1)$.

*Proof.* Let $(c(t),h(t))$ be a lift. For small $t>0$, $\kappa(c(t))$ is an interior point of the edge $a$ near the corresponding end. Since $M$ is open, $(c(t),h_2)\in M$ for small $t$, and $r(c(t),h_2)$ is close to state 2. Points of edge $a$ near that end come only from edges labelled $a$ at the corresponding state end, and state 2 has none. So $\kappa(c(t))=p(r(c(t),h_2))$ is not in edge $a$ near that end. This is a contradiction. $\square$

Hence $C^*$, a common home pose, positive clearance and departure without lost motion are compatible only if every state sharing the home pose has the same legal signed commands. For a graph $K$, adding I and Theorem 4 leaves at most two signed commands, so at most one command letter. The smallest failure is **one partial command from state 0 to state 1**. There $K$ is an interval, which passes Theorem 4. Lost motion at the home position is forced by decoding from the controller alone. This failure does not need I at hidden poses, only at one registered seat.

## Theorem 6. Filled relations limit what a command decoder can report

Let $\lambda$ assign a value to each seat-to-seat play using only its controller track. Suppose:

* (i) for each word $w$, its canonical plays from all inputs have one common track;
* (ii) $\lambda$ is constant when a play is deformed with its end seats fixed;
* (iii) the starting state and $\lambda$ determine the final state.

**Theorem 6.**

1. Every command acts injectively.
2. If S holds and $u,v$ are two sides of a relation filled at one state $x$, then $\lambda(u)=\lambda(v)$. So no such decoder reports the reduced word as soon as one nontrivial reduced relation is filled. It can report at most the word modulo filled relations.
3. If moreover $u$ and $v$ are both legal at another state $y$, then $y\cdot u=y\cdot v$.

*Proof.* For 1, let a command $f$ take $x\ne x'$ to $y$. Its two canonical plays have the same track, and so do their reversals. Both reversals start at $y$ and end at $x$ and $x'$, contradicting (iii). For 2, $j$ of the cell deforms one canonical play to the other with seats fixed. Use (ii). For 3, by (i) the values at $y$ are the same $\lambda(u)=\lambda(v)$. Use (iii). $\square$

*Example for 3.* Let $a,b$ act on four states as the two sides of a commuting square, and on three further states as the permutations $(12)$ and $(23)$. Fill only the square. The rules are partial injections and the complex is finite, yet properties (i), (ii), (iii) and S cannot all hold, because $ab$ and $ba$ differ on the three extra states.

*The condition is sufficient for the track $p\circ r$.* Call words equivalent if they are linked by a chain in which successive words are both legal at some state and homotopic in $K$ there. If equivalent words that are legal at $y$ always have the same end at $y$, for all $y$, then $\lambda(\gamma)$ equal to the class of the edge word of $r\gamma$ satisfies (i) to (iii). To see that it depends only on the track $p r\gamma$, use that $p$ is injective on open cells and labels determine the lifted edge at each state. Push a track off the centres of the finitely many deep visits to 2-cells and then radially to the 1-skeleton. The same formula applies to every play with that track, so all of them receive a common word.

## Theorem 7. What is not obstructed

**Theorem 7.** Let $K$ be any nonempty finite connected simplicial complex of dimension at most two, labelled by partial injections, with any of its relations filled. Four loose polyhedral movers in one connected enclosure, with positive clearance on the registered copy, have a decoder $r$, a section and two continuous readings $g_i=h_i\circ r$ such that all of the following hold at once on the entire captive pose space.

1. S holds.
2. D holds between all poses. If $r(p)=v$ and $r(q)=w$, the least travel from $p$ to $q$ is attained and equals $d(v,w)$.
3. B holds. For all $p,q$ and every budget $b$, decoding is a homotopy equivalence from plays $p\to q$ of travel at most $b$ to paths $r(p)\to r(q)$ in $K$ of $(h_1,h_2)$-travel at most $b$. Separate limits on the two readings are also allowed.
4. Every path of $K$ lifts from every pose after an arbitrarily short wait of zero metered travel, and immediately from every registered pose.
5. The state, the current edge and the word modulo filled relations are decoded from the visible poses of the parts. Under the compatibility condition in Theorem 6 the track $p\circ r$ has properties (i) to (iii).

If $K$ is an interval, a circle or a compact connected PL surface with nonempty boundary, one mover suffices and I holds without any wait.

*Proof.* Theorem 2 supplies $h_1,h_2$. Here $K$ is the labelled complex. After subdivision, give the pieces of an edge lengths adding to one. `fewer_selectors.md` gives the four movers and a strong deformation retraction of the whole captive space in two stages. The hardware stage fixes its own retraction $r_0$ along the deformation (`loose_path.md`). The interval stage moves points along attached intervals and fixes the retraction $r_1$ to their anchors. So $r=r_1r_0$ is constant along both stages, which gives $rH_s=r$. Every $H_s(p)$ therefore has zero travel. The play $H(p)$, then $j$ of a shortest edge path, then reversed $H(q)$ proves the upper bound in 2. The lower bound is Theorem 2 applied to $r\gamma$. The set of paths in $K$ under a travel cap is closed under waits and rescaling, so the path theorem of `departure.md` gives 3 and 4. Statement 5 is Theorem 6. For the last sentence use one ball for an interval or circle (`departure.md`), and for bordered surfaces the one-mover reading with a fiber-preserving contraction (`surface_twist.md`, count $\lceil(q+4)/6\rceil=1$ at $q=0$). The readings $h_i\circ r$ transfer because they factor through $r$. $\square$

**Honest limit of Theorem 7.** The meters are continuous functions of the decoded point. They are not displacements of a single exposed marker. The command track is a function of all visible poses, not of one controller body. This is a compatibility theorem and its proof is formal once S is known with $rH_s=r$. Making $h_1,h_2$ and the track into motions of a shared controller while keeping S is the remaining construction problem for A1.

## Minimal list

| Conflict | Smallest example | Escape |
|---|---|---|
| S, D, one reading | filled commuting square | a second reading, depth in the relation |
| D for directed prices, legal reversal, real-valued meters | directed 3-cycle | one-sided angle counter, if the cycle is not filled |
| S with filled $a^n=1$, directed D, one-sided counters | filled directed 3-cycle | leave the relation open |
| I alone, for most $K$ | three-way fork | arbitrarily short free wait |
| $C^*$, common home pose, clearance, departure without lost motion | one partial command on two states | lost motion at home, or decode from all parts |
| S and decoding of reduced words | filled commuting square | decode modulo filled relations |
| S, $C^*$, a relation filled where valid but failing elsewhere | square plus three states | fill only relations valid wherever both sides are legal |
| $C^*$ and a merging command | two states sent to one | hidden copies or a reversible branch choice |

No row implies another. The square row concerns a count of readings and disappears with two. The directed rows concern asymmetric prices and occur on a bare cycle. The departure row occurs on an unlabelled fork. The home-pose row occurs on an interval, where every other row is absent. The last three rows concern decoding and do not involve a meter.

## Checks

`python3 -B /home/user/unified/A2/check.py`, about 30 seconds. It computed exact one-reading travel for 300 random PL readings on a triangulated $5\times5$ square. All four-point tests held. With the centre square removed, 91 of the 300 readings violated the condition, so filling matters. It ran shortest paths on a grid in the collar of Theorem 2 for relation lengths 1 to 12, with the centre made free as a worst case, and found the boundary metric exact. It checked the cycle inequalities for $n\le40$. These are sanity checks and carry no part of the proof.

## Weak points and prior work

* Theorem 1 needs locally path connected level sets. For a merely continuous reading, connected level sets can contain no arcs, and the step that gives a zero-travel play fails. I do not know whether a wild single reading can evade the theorem. Semialgebraic marker coordinates cannot.
* Theorem 1 treats one signed or unsigned total variation. It does not address excursion counters as in `loose_path.md`, or a charge that depends on the position as well as the displacement.
* Theorem 7 inherits every external step of the cited notes. In particular I inferred $rH_s=r$ on the entire captive space from the two-stage description. `departure.md` states it for the earlier four-body layout on the reachable region.
* `families.csv` and the notes contain the fork, reversal and branch-splitting obstructions, and `single_meter.md` treats mergers under one height meter. I found no one-reading criterion, two-reading theorem or home-pose obstruction there.
* That a function on a simply connected space has a tree of level components is classical in regular settings, and block graphs as the graphs with the four-point property are [known](https://en.wikipedia.org/wiki/Block_graph). Weightable quasi-metrics are also known. I make no priority claim for the combinations. The web search was brief.
