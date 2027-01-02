# Three holes are not enough for a finite merger

A point moves in a polyhedral maze in three dimensions. One reading limits its total vertical travel. Two solutions belong to the same component when one can be deformed into the other without exceeding the limit.

**If every connected component of every critical horizontal section has at most three holes, then finitely many solution components never merge.** More exactly, fix the order in which a solution passes the rooms of the maze, after cancelling detours. At every budget there are no solutions with that order, or exactly one component, or infinitely many. This extends the case of [one hole](single_meter.md).

**One dimension higher the answer is the opposite, already with one hole.** For every $k\ge2$ a region of four-dimensional boxes has exactly $k$ solution components for $1\le L<3$ and exactly one for $L\ge3$. So the plane sections are the reason for the obstruction.

Four or more holes stay open. Two cases are covered for any number of holes: when every loop that can be erased runs parallel to an edge of its section, and when the budget exceeds the least travel by less than one detour.

| Claim | Status |
|---|---|
| Solution components are the reduced words below, for any sections | written |
| At most two holes in three dimensions: one or infinitely many above each order of rooms | written |
| The same for three holes, using known facts on two-bridge links | written |
| The same for the image of an earlier budget, and mergers happen within $2R'd$ | written |
| $k$ components merge into one in four dimensions | written, the tube is checked by program |
| The counting program for at most two holes agrees with two independent programs on 1200 random diagrams | computed |

## Try it by hand

Lay a cord twice around a post and join its ends. The closed cord is the only way from the lower room into the upper ring around the post. You enter the ring where you like on the cord. Walking along the cord changes your winding around the post by two. So your winding around the post is remembered only as odd or even. That gives two kinds of solution. Now open a roof over the post. With enough travel you can lift off any winding and both kinds become one.

In this picture the cord lies inside a solid ring. A solid ring has one hole and room to run around twice. A flat ring has no such room. A closed curve without crossings in a flat ring goes around once or not at all.

## Words

Use the [exact words](single_meter.md#exact-words-for-every-finite-polyhedral-housing) of the earlier note. Its claim holds for all sections, in any dimension. Here is what we need.

* Each component $V$ of a critical section is a vertex with group $G_V=\pi_1(V)$.
* Each component $E$ of a section between two neighbouring critical levels is an edge with group $H_E=\pi_1(E)$. Its length $\ell_E$ is the height gap. It has a homomorphism to the group at each end.
* A word is a walk from the start to the finish with one group element, its label, at each visit. Its price is the length of the walk.
* Moves: carry an element of $H_E$ across a crossing of $E$, and insert or delete a detour $e\,1\,\bar e$. All words stay within the budget $L$.

Solution components are the classes of words under these moves.

### What can be erased

Let $t\ge0$ be extra travel. Define normal subgroups $N_V^t$ of $G_V$ step by step. $N_V^t$ is generated, as a normal subgroup, by the images in $G_V$ of
$$\ker\bigl(H_E\to G_W/N_W^{\,t-2\ell_E}\bigr)$$
for all edges $E$ from $V$ to some $W$ with $2\ell_E\le t$. If there is no such edge it is trivial. Put $\Gamma_V^t=G_V/N_V^t$. Every element of $N_V^t$ can be erased from a label at $V$ with extra travel at most $t$: make a detour into $E$, carry the element over, erase it there with what is left, and return. Clearly $N_V^t$ grows with $t$.

For a walk $p$ of length $|p|\le L$ let $t=L-|p|$ be its slack. Let $X_p$ be the set of labels from the groups $\Gamma_V^t$ along $p$, modulo carrying elements across the crossings of $p$.

A **turn** of $p$ is a visit to $W$ entered by $e$ and left by $\bar e$. It is **removable** when its label lies in the image of $H_E$ in $\Gamma_W^t$. This depends only on the element of $X_p$, because carrying elements across $e$ or $\bar e$ multiplies the label by such images. To remove it, carry the label back across $e$ and delete the detour. This gives an element of $X_{p'}$ where $p'$ is shorter by $2\ell_E$.

**Lemma 1.** Solution components at budget $L$ are exactly the pairs $(p,x)$ with $|p|\le L$ and $x\in X_p$ that have no removable turn.

*Proof.* Removal is well defined. The element of $H_E$ that is carried back is unique up to the kernel of $H_E\to\Gamma_W^t$, and this kernel has trivial image in $\Gamma_V^{t+2\ell_E}$ by definition. Everything else that was trivial stays trivial since slack grows. Each step that defines $X_p$ and each removal can be played within $L$. Each move of words is an equality in some $X_p$, a removal or its reverse. So components are the classes generated by removals.

Removals shorten walks, so they end. Two different removals from the same pair lead to a common pair:

* Turns at visits $i$ and $j\ge i+2$. Carry the first label to the left and the second to the right. Both are now trivial at once. After removing either, the other is still trivial. Removing both gives the same result in both orders.
* Turns at visits $i$ and $i+1$. The walk contains $e\,\bar e\,e$. Carry the first label left across the first $e$, and the second label right across the last $e$. Deleting $e\bar e$ or $\bar ee$ now gives the same word.

By Newman's lemma each class contains exactly one pair without removable turns. ∎

Forgetting labels shows that removals keep the reduced walk. So we may count above one reduced walk at a time.

## Flat sections

Sections lie in planes. Replace each section component by a small closed neighborhood in its plane. This is a disk with holes, and the groups do not change. Just next to a critical level the section $E$ lies inside the neighborhood of $V$ after a small shift. So each end of an edge embeds one surface $S_E$ in the surface $S_V$. The same circles of $S_E$ are used at both ends. Indeed $E$ moves through embedded complexes between the two levels, and for nearby heights one neighborhood serves for both. An inclusion of such surfaces that is an isomorphism on groups leaves only annuli outside.

Call a surface **flat** if it is a sphere with any number of open disks removed, possibly none.

**Lemma 2.** Let $S$ be a flat surface inside the interior of a flat surface $T$, both connected and compact. The kernel of $\pi_1S\to\pi_1T$ is generated, as a normal subgroup, by the boundary circles of $S$ that bound disks in the rest of $T$. The image is everything, or it has infinite index in $\pi_1T$.

*Proof.* Every closed curve separates $T$. So each piece $W$ of the rest meets $S$ in one circle. A disk kills that circle. An annulus changes nothing. Any other piece has $m\ge2$ further boundary circles. Its group is free on its circle of contact and $m-1$ of the others, so attaching it multiplies the group freely by a free group of rank $m-1$. Together $\pi_1T=\pi_1(S\text{ with disks})*F$ with $F$ free. If $F$ is trivial the image is everything. Otherwise a proper free factor has infinite index. ∎

Say that $S$ is **full** in $T$ in the first case.

**Lemma 3.** Let $A$ and $B$ be finitely generated subgroups of infinite index in a finitely generated free group $F$. Then there are infinitely many double cosets $AgB$.

*Proof.* Let $\Delta_A$ be the finite graph of Stallings that carries all reduced words of $A$ as closed paths at its base point. First find a word that cannot be read in $\Delta_A$ from any vertex. If $F$ has rank one then $A$ is trivial and any letter works. Let the rank be $r\ge2$. Suppose we stand at the end of a directed edge, and no reduced continuation ever fails. Let $R$ be the set of directed edges that can follow. Each has $2r-1$ continuations, all in $R$. An edge continues at most $2r-1$ edges. Counting pairs shows that every predecessor of an edge in $R$ is in $R$. So every vertex reached has all $2r$ edges and all its neighbors are reached. Then $\Delta_A$ is a full covering and $A$ has finite index, a contradiction. So from each position some reduced continuation fails. Treat the vertices of $\Delta_A$ one after another, always extending the same reduced word. Then treat $\Delta_B$. Extend once more so that the word $w$ is cyclically reduced. No element of $A$ or $B$ contains $w$ or $w^{-1}$ in its reduced form.

Suppose $a\,w^n\,b=w^m$ with $n,m\ge2$, $a\in A$, $b\in B$. Then $w^nb=a^{-1}w^m$. On each side fewer than $|w|$ letters of the power cancel, otherwise $b$ or $a$ would contain $w^{\pm1}$. Let $b'$ and $a'$ be what remains of $b$ and $a^{-1}$, and let $U$ be the common reduced word. It ends with $w^{m-1}$, and $b'$ is an end of $U$ that does not contain $w$. So $|b'|<|w|$, and in the same way $|a'|<|w|$. Hence $(m-1)|w|<|U|<(n+1)|w|$, so $m\le n+1$. By symmetry $|m-n|\le1$. So $w^2,w^4,w^6,\dots$ lie in different double cosets. ∎

This is an elementary case of a known fact about [products of quasiconvex subgroups](https://arxiv.org/abs/math/0404397).

**Lemma 4.** Suppose every $\Gamma_V^t$ along a walk $p$ is the group of $S_V$ with disks glued to some of its boundary circles. If $X_p$ is finite, it has one element.

*Proof.* Let $p$ have $n$ crossings. If $n=0$ then $X_p$ is a free group, so it is trivial. Let $n\ge1$. Reading one label gives a map from $X_p$ onto $\Gamma_0/H$ at the first visit, onto $H'\backslash\Gamma/H$ at a middle visit and onto $H'\backslash\Gamma$ at the last. All are finite. By Lemmas 2 and 3 at each of the $n+1$ visits one of the neighboring crossings is full. There are only $n$ crossings, so some crossing $E$ is full at both of its ends.

There the two groups are $H_E/K$ and $H_E/K'$, where $K$ and $K'$ are generated by circles of $S_E$. The two labels modulo carrying elements of $H_E$ are one element of $H_E/KK'$. This is the group of the flat surface $S_E$ with disks glued to both sets of circles. Replace the two visits and the crossing by this one surface. It contains each of the two old surfaces up to annuli, so the neighboring crossings embed in it. The set $X_p$ has not changed and $n$ has dropped by one. Repeat. ∎

**Lemma 5.** If all critical components have at most two holes, every $\Gamma_V^t$ has the form needed in Lemma 4.

*Proof.* By induction on $t$. For an edge $E$ from $V$ to $W$, Lemma 2 says that the kernel of $H_E\to\Gamma_W^{t-2\ell_E}$ is generated by boundary circles of $S_E$. In $S_V$ these are closed curves without crossings. In a disk with at most two holes such a curve bounds a disk or runs parallel to a boundary circle, because one of its two sides contains at most one of the at most three boundary circles. So $N_V^t$ is generated by boundary circles of $S_V$. ∎

## The theorem

**Theorem.** Let all critical components have at most two holes, and fix a budget and a reduced walk $w$ with $|w|\le L$. Above $w$ there is one solution component or there are infinitely many.

*Proof.* Use Lemma 1. Suppose some $(p,x)$ above $w$ has a turn and no removable turn. At that turn $H_E$ is not full in $\Gamma_W^t$. By Lemmas 2 and 3 the set $H_E\backslash\Gamma_W^t/H_E$ is infinite. Keep all other labels and put representatives of its nontrivial elements at the turn. This gives infinitely many elements of $X_p$ without removable turns. If there is no such pair, the components above $w$ are the elements of $X_w$, and Lemma 4 applies. ∎

**Corollary.** If only finitely many solution components exist at some budget, they correspond to the affordable reduced walks. Different ones have different reduced walks at every larger budget, so they never merge.

**Two budgets.** Let $A\le B$ and count the components at $B$ that contain a solution within $A$. Above each reduced walk the count is one or infinite. Indeed take the labels on one walk $p$ with $|p|\le A$, at slack $B-|p|$. If some turn is full, all labels reduce to labels on a shorter walk and all labels there occur. If $p$ has turns and none is full, the argument above gives infinitely many. If $p$ has no turns use Lemma 4. Every walk that reduces without obstruction ends on the same set $X_w$.

**When a possible merger happens.** Let $R$ be the sum of the numbers of holes of all critical components and $d$ the largest height gap. If two solutions at budget $L$ ever merge, they merge by $L+2Rd$. (For three holes see below.) Consider the subgroups $N_V^t$ for $t=0,2d,4d,\dots$. If two consecutive lists agree, the lists are constant on that interval and the recursion keeps them constant forever. Each change kills at least one circle and lowers the sum of the ranks of the $\Gamma_V^t$. So nothing changes after $t=2Rd$. At budget $L+2Rd$ both words already have their final groups, and their reduced pairs never change again. The [earlier example](single_meter.md#how-long-can-a-possible-merger-take) shows that this is sharp.

**More holes.** The proofs use the bound on holes only in Lemma 5. So they hold for any number of holes

* if every circle that gets killed is parallel to a boundary circle of its section, or
* above $w$ when $L<|w|+2\ell$, where $\ell$ is the smallest height gap. Then no detour fits and $N_V^t$ is trivial.

With three holes a loop around holes one and two may be erased above a section and a loop around holes two and three below it. These loops cross, and the quotient need not be the group of a flat surface. It can be the group of a knot.

## Three holes

Now let all critical components have at most three holes, so each $S_V$ has at most four boundary circles. This part replaces Lemmas 4 and 5. On a sphere with four holes a closed curve without crossings bounds a disk, or is parallel to a boundary circle, or separates the circles two and two. Call the last kind a **middle curve**. Disjoint middle curves are parallel.

Edges at $V$ lie just above or just below $V$. Edges on the same side are disjoint. Let $S_V$ have four circles. Glue disks to the circles of $S_E$ that bound disks in $S_V$. Then $S_E$ becomes one of the following.

* A disk, or an annulus around a boundary circle of $S_V$.
* An annulus around a middle curve, or **pants**, which means one side of a middle curve. Its three circles are two boundary circles $x,y$ of $S_V$ and the middle curve $e$.
* All of $S_V$. Then we say that $E$ **fills** $V$.

On one side of $V$ all edges of the second kind have the same middle curve. If an edge fills $V$ from one side, there is no edge of the second kind on that side.

Suppose $E$ fills $V$, and the four circles of $S_E$ that are parallel to the circles of $S_V$ bound no disks at the other end $W$. Then $S_W$ also has four circles and $E$ fills $W$. Call such a crossing a **step**. Each section has at most one step above and one below, so steps form vertical chains, called **towers**. All sections of a tower are the same surface. Middle curves of the second kind can only occur above the top and below the bottom of a tower.

**Lemma 6.** With at most three circles $\Gamma_V^t$ is the group of $S_V$ with disks glued to some boundary circles. Let $S_V$ have four circles. Then $\Gamma_V^t$ is of one of these types.

* (a) The group of $S_V$ with disks glued to some boundary circles.
* (b) $N_V^t$ is generated by one middle curve $k$.
* (c) $N_V^t$ is generated by two different middle curves, $c$ from above the top of the tower of $V$ and $d$ from below its bottom.

For every section with at most three holes and every edge $E$ at it, the kernel of $H_E\to\Gamma_V^t$ is generated by closed curves without crossings in $S_E$.

*Proof.* Use induction on $t$. By the last claim for smaller $t$, all generators of $N_V^t$ are curves without crossings. Suppose one of them is parallel to a boundary circle. Glue a disk there. On the new surface with at most three circles every curve without crossings bounds a disk or is parallel to a boundary circle, and we are in type (a). Otherwise all nontrivial generators are middle curves. An edge that does not fill $V$ gives only its own middle curve. If an edge fills $V$ and is used, the four circles are alive at its other end, otherwise one of them would be a generator. So the edge is a step, and its generators are those of the next section of the tower at a smaller $t$. Following steps we reach an end of the tower. This gives (b) or (c).

Now take an edge $E$ at $V$. In type (a), and for at most two holes, use Lemma 2. In the other types first kill the circles of $S_E$ that bound disks. In type (b) gluing a disk along $k$ leaves two annuli joined by a disk, so $\Gamma_V^t$ is free on two elements $m,m'$ and the boundary circles are conjugate to $m,m^{-1},m',m'^{-1}$. In type (c) the group is that of a two-bridge link and boundary circles are its meridians, see below. In both types they have infinite order.

* If $S_E$ is an annulus around a boundary circle, the map is injective. If it is an annulus around a middle curve, its image is trivial in type (c), and it is trivial or of infinite order in the free group of type (b).
* Let $S_E$ be pants with circles $x,y,e$. In type (c), or if $e=k$, the curve $e$ dies, $x$ has infinite order, and $e$ generates the kernel. Let $e\ne k$ in type (b). Two elements of a free group generate it freely or commute. In the first case the kernel is trivial. In the second $y=x^{\pm1}$ because both are conjugate to free generators. The classes of the circles in $\mathbb Z^2$ are $\alpha,-\alpha,\beta,-\beta$, so $y=x^{-1}$ and $e$ generates the kernel.
* If $E$ fills $V$, the kernel is $N_V^t$ itself. ∎

**Two-bridge links.** Let $c\ne d$ be middle curves that cross $2p$ times after avoidable crossings are removed, $p\ge1$. The quotient of $\pi_1S_V$ by $c$ and $d$ is the group of a two-bridge link, see [Lee and Sakuma](https://arxiv.org/abs/1104.3462), Section 2. We need these known facts. For $p=1$ it is the trivial knot with group $\mathbb Z$. For $p=2$ it is the Hopf link with group $\mathbb Z^2$. For $p\ge3$ the group maps onto the dihedral group of order $2p$, so it is not abelian. For odd $p$ it is a knot, for even $p$ it has two components, and each component gives two of the boundary circles with opposite signs. Link groups have no elements of finite order.

**Lemma 7.** Let $p\ge2$ and let $a,b$ be meridians in the two-bridge group $\Gamma$. Then $\langle a\rangle\backslash\Gamma/\langle b\rangle$ is infinite, except for $p=2$ and meridians of different components. In that case it has one element.

*Proof.* *Two components, $a$ and $b$ from the same one.* In $H_1(\Gamma)=\mathbb Z^2$ both lie in one line, and the quotient by it is infinite.

*Two components, $a$ and $b$ from different ones.* The case $p=2$ is clear. Let $p\ge4$ and suppose $\Gamma$ is a finite union of sets $\langle a\rangle g_i\langle b\rangle$. The image of $a^mg_ib^n$ in $\mathbb Z^2$ determines $m$ and $n$. So each set contains at most one element of the commutator subgroup. This subgroup is then finite, so it is trivial, and $\Gamma$ is abelian. That is false.

*A knot.* Let $\Delta$ be its Alexander polynomial, with $\Delta(0)\ne0$. It is symmetric, $\Delta(1)=\pm1$ and $\Delta(-1)=\pm p$. Since $p\ge3$ it is not constant. The commutator subgroup of $\Gamma$ modulo its own commutators is $\mathbb Z[t,t^{-1}]/\Delta$, and a meridian acts on it as $t$. Infinitely many primes $\ell$ divide some value $\Delta(n)$ with an integer $n$. Omit the finitely many that divide $p\,\Delta(0)$. Modulo $\ell$ the numbers $n$ and $n^{-1}$ are roots of $\Delta$, and $n\ne\pm1$, so they are different. Hence $\Gamma$ maps onto the group of pairs
$$Q\rtimes\mathbb Z/o,\qquad Q=\mathbb F_\ell[t]/\bigl((t-n)(t-n^{-1})\bigr),$$
where $o$ is the order of $n$ modulo $\ell$. It has $\ell^2o$ elements. A meridian goes to an element $(q,t^{\pm1})$. Its $o$-th power is $(0,1)$ because $1+t+\dots+t^{o-1}=0$ on $Q$. So each set $\langle a\rangle g\langle b\rangle$ covers at most $o^2$ elements. If $C$ sets cover $\Gamma$ then $\ell^2o\le Co^2$, so $\ell^2\le C(\ell-1)$. This fails for large $\ell$. ∎

We use the word **full** for an edge $E$ at $V$ when $H_E\to\Gamma_V^t$ is onto.

**Lemma 8.** If $E$ is not full at $V$, then $H_E\backslash\Gamma_V^t/H_E$ is infinite, where $H_E$ stands for its image.

*Proof.* Type (a) is Lemmas 2 and 3. In type (b) the group is free of rank two. An edge that fills $V$ is full. All other images are generated by at most two elements, and a subgroup of finite index $i$ has rank $i+1$. So such an image is everything or has infinite index, and Lemma 3 applies. In type (c) with $p=1$ every image is trivial or everything. With $p\ge2$ an edge that fills $V$ is full, and every other image is trivial or generated by a meridian. Use Lemma 7 with $a=b$. ∎

**Lemma 9.** Let $w$ be a reduced walk. If $X_w$ is finite, it has one element.

*Proof.* We simplify the chain of visits without changing the set $X_w$. Call a visit **flat** if there is a flat surface with group $\Gamma$ such that the neighboring crossings map to $\Gamma$ through embeddings of their surfaces, possibly mirrored. Mirror images do not matter in Lemma 4.

*Steps.* Collapse all crossings of $w$ that are steps, as in Lemma 4. Consecutive visits in one tower become one visit to the same surface, and the generators are collected. The result again has type (a), (b) or (c). Type (a) is flat.

*Type (c) with $p=1$.* There are middle curves above and below the tower, so no crossing fills it. Here $\Gamma=\mathbb Z$. The circles of an annulus around a boundary circle have values $1,-1$. The circles of pants have values $1,-1,0$, and a middle annulus has values $0,0$. So all of them embed in one annulus, up to killed circles. This visit is flat.

*Type (b) with a neighbor that is onto but does not fill.* It is a pair of pants $P$ with middle curve $e\ne k$. Killing $e$ too leaves $\mathbb Z$, so $e$ and $k$ have $p=1$. After a homeomorphism the circles are $x_1,\dots,x_4$ with $x_1x_2x_3x_4=1$, $e=x_1x_2$ and $k=x_2x_3$. In $\Gamma$ we have $x_3=x_2^{-1}$ and $x_4=x_1^{-1}$. So $\Gamma$ is the group of the pants $P$ with circles $x_1,x_2,e$. The pants on the other side of $e$ have circles $x_2^{-1},x_1^{-1},e^{-1}$ and are $P$ in a mirror. Pants beside $k$ become annuli around $x_1$ or $x_2$. Annuli go to circles of $P$ or die. There are middle curves on both ends of the tower, so nothing fills it. This visit is flat.

*Remaining visits that are not flat.* In type (b) the only full neighbors are those that fill. In type (c) we have $p\ge2$, nothing fills since both ends of the tower have middle curves, and no neighbor is full.

*Hopf links.* Since $X_w$ is finite, each visit has a finite set of double cosets for its two neighbors, and a finite set of cosets at the two ends of $w$. By Lemmas 3 and 7 one neighbor is full, or $\Gamma=\mathbb Z^2$ and the neighbors give the two different meridians $m_1,m_2$. In the last case a label is $m_1^im_2^j$ with unique $i,j$. One factor interacts only with the left part of the chain and the other only with the right part. So $X_w$ is the product of the sets for two shorter chains. One ends and the other begins with a flat visit to an annulus. Both sets are finite, and it is enough to treat each of them.

*Collapse.* Now every visit has a full neighbor, unless the chain is a single visit. As in Lemma 4 some crossing $E$ is full at both ends. If both ends are flat, collapse as in Lemma 4. Otherwise one end $V$ has type (b) and $E$ fills it. Since $E$ is not a step, one of the four circles $x$ is trivial at the other end $W$. In $\Gamma_V=\langle m,m'\rangle$ this kills $m$, say. In what is left, the values of all circles of $S_E$ in $\mathbb Z=\langle m'\rangle$ are $0$ except for one $1$ and one $-1$. By Lemma 6 the kernel at $W$ is generated by curves without crossings. Such a curve encloses some of the circles, so its value is $0$, $1$ or $-1$. So the collapsed group is $\mathbb Z$ or trivial. The circles of $S_V$ and $S_W$ are among those of $S_E$. The circles of any other neighbor at $V$ or $W$ enclose disjoint sets of them, so at most two of its circles have nonzero value and these are $1$ and $-1$. It embeds in the annulus up to killed circles. The collapsed visit is flat.

Each collapse shortens the chain. At the end there is one visit, and $X_w$ is its group. This is a free group or an infinite group of type (c). It is finite, so it is trivial. ∎

**Theorem.** Let all critical components have at most three holes. At every budget and above each reduced walk $w$ with $|w|\le L$ there is one solution component or there are infinitely many. So a finite set of solution components never merges.

*Proof.* Repeat the proof for two holes, with Lemma 8 at turns and Lemma 9 for $X_w$. ∎

The statement on two budgets carries over with the same proof. For the price of a merger let $R'$ be the sum over critical components of the number of holes, where three holes count as four. A list $N_V^0,N_V^{2d},\dots$ can change at most four times for a section with three holes: two middle curves and then two boundary circles for a link, and at most three times in all other cases. So a possible merger happens by $L+2R'd$. Whether three holes must count as four is not known.

**Where four holes differ.** Two disjoint middle curves fit on one side. A crossing can fill a part with four circles and miss the rest, so curves can travel through part of a section. The list of groups in Lemma 6 is then much longer. The natural guess is that the theorem still holds, since all groups here belong to parts of space, and such groups have no elements of finite order. This is not a proof.

## A finite merger in four dimensions

Use three ordinary coordinates and a fourth one, $u$. Only travel in $u$ is counted. Let $B$ be a box, $V\subset B$ a solid square ring and $T\subset V$ a closed tube that runs $k$ times around the hole. The legal region is
$$B\times[0,1]\ \cup\ T\times[1,2]\ \cup\ V\times[2,3]\ \cup\ B\times[3,4].$$
Start at a point with $u=1$ and finish at a point of $V$ with $u=2$.

| Budget | Solution components |
|---|---:|
| $0\le L<1$ | 0 |
| $1\le L<3$ | $k$ |
| $L\ge3$ | 1 |

*Proof.* The critical sections are $B,B,V,B,B$ with groups $1,1,\mathbb Z,1,1$. The tube has group $\mathbb Z$ and maps to $k\mathbb Z$ at level two. For $1\le L<3$ only one walk fits and it has slack below two, so nothing can be erased. Its labels modulo the tube are $\mathbb Z/k\mathbb Z$. For $L\ge3$ the crossing $V\times[2,3]$ leads to a box, so $\Gamma_V=1$ on the short walk. Every longer walk from level one to level two turns at level 0, 1, 3 or 4. Groups there are trivial, so that turn is removable. By Lemma 1 there is one component. ∎

The [program](../../lab/planar_mergers.py) builds $T$ from unit cubes for each $k$. It spirals outward at one level and returns two levels higher. The test checks that the closed cubes meet only as they should, so that $T$ collapses to a circle, and that $T$ lifts to exactly $k$ closed tubes in coverings of the ring.

One hole is the least possible here. If all critical sections are simply connected, every turn is removable and all $X_p$ have one element. Then components are reduced walks in every dimension.

The region is a region of positions. The fourth coordinate could be the place of a second part that decides where the first may go. No solid parts are designed here.

## The program

A critical component with $h$ holes is given by its $h+1$ boundary circles. An edge is given by its number of boundary circles and, for each end, by the circle of the edge surface beyond which each circle of the section lies. For at most two holes this is all the theorem needs. The program finds the killed circles, looks for walks whose turns are all not full, and otherwise collapses crossings as in Lemma 4. It reports a crossing pair of erased curves instead of guessing.

Run **python3 -B lab/test_planar_mergers.py**. It takes under a minute and needs no packages. The [test](../../lab/test_planar_mergers.py)

* repeats the table of the capped rings,
* compares 700 random diagrams with at most one hole with the [earlier algorithm](../../lab/test_single_meter.py),
* compares 500 random diagrams with at most two holes with a direct search over labelled walks with short labels in free groups. Where the theorem says one component, all short labels must meet. Where it says infinitely many, the number of classes must grow with the length of labels. The search is bounded, so only the first half is decisive,
* checks the tubes for $k=1,\dots,6$,
* computes the Alexander polynomials of all two-bridge knots with $p\le25$ and confirms the properties used in Lemma 7.

## Earlier work and limits

[Brown](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/brownvk.pdf) glues fundamental groupoids. The budget is what changes here. Normal forms for graphs of groups usually assume that edge groups embed. Lemma 1 does not. No earlier result on path components under a travel limit of this kind was found in a short search.

The case of three holes rests on the quoted facts about two-bridge links and on Alexander polynomials. There is no second reading, no Lean proof and no physical trial. Only components are treated, not loops of solutions.
