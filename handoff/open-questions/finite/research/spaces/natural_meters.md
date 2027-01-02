# Does dropping the names of the trials save any controls?

Four labels give 167 complexes. One machine has to select each of them by raising or lowering travel limits. If every face has its own named trial motion, six limits must be adjustable. Suppose we give up the names and ask only that the connected pieces, loops and holes of the successful motions match, together with the way they merge when limits are raised. **Nothing is saved. Four labels still need six adjustable limits, and for every number of labels from three on the count is the same with and without names.**

For $n$ labels that count is the middle binomial coefficient

| Labels | 3 | 4 | 5 | 6 | 7 | 8 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Adjustable limits, exact | 3 | 6 | 10 | 20 | 35 | 70 | 3432 |
| [Earlier lower bound](flat_packing.md#more-independent-obstructions) | 2 | 4 | 7 | 11 | 22 | 37 | 1760 |

The upper bound is the [known construction](face_meters.md#one-reading-per-chain). The lower bound below settles the question left open in [the order note](flat_orders.md#stronger-lower-bound-without-named-trials).

## An example of what goes wrong with five

Take four points 1, 2, 3, 4 and the edge 12. Let $A$ be the complex of all sets that do not contain both 1 and 2. It consists of the two filled triangles 134 and 234. A machine with fewer than six limits must, for some edge, give the edge a setting that is nowhere above the setting of its complex $A$. Say this edge is 12. Then every motion allowed for the edge is allowed for $A$.

On homology alone this looks harmless. The edge is one connected piece, and so is $A$. Five limits really do pass every test on homology groups and their maps, as [shown below](#why-the-test-on-homology-groups-stops-at-five). Spaces are stricter. The assumption forces a path from 1 to 2 that is at the same time the edge 12 and a path around the edge, so the loop around the triangle 124 disappears from the record of edges. The same then happens to all four triangles. The loops that the homology still demands must be supplied separately, and the four triangles and three squares of the complete graph cannot be supplied consistently. A parity comes out as 1 where 0 is needed.

## Statement

Use the [face selection experiment](face_meters.md#what-must-be-preserved). The requests are the complexes on $n$ labels, that is the downward closed families of nonempty subsets, the empty family included. Fixed readings are compared with adjustable upper limits, all other rules are permanent, and the limits are monotone in the request. Write $X(K)$ for the space of successful motions at the setting chosen for $K$. So $K\subseteq L$ gives an inclusion $X(K)\subseteq X(L)$, and $X(K)\subseteq X(L)$ holds whenever each limit for $K$ is at most the limit for $L$. Homology has coefficients in the two-element field.

**Theorem.** Suppose the reduced homology of $X(K)$ in degrees zero and higher is isomorphic to that of $K$ for every request $K$, by isomorphisms that commute with all inclusions. If $n\ge3$ there are at least $\binom n{\lfloor n/2\rfloor}$ adjustable limits, and this number suffices. For $n=1$ and $n=2$ the exact numbers are 0 and 1. If ordinary homology replaces reduced homology, the exact number is $\binom n{\lfloor n/2\rfloor}$ for every $n\ge1$.

No path of $X(K)$ has a name here, and no homotopy equivalence is assumed. The theorem uses nothing about motions. It holds for any family of spaces $X(v)$ that grows with a vector $v$ of limits.

| Part | Status |
|---|---|
| Theorem for all $n$ | `written` |
| Counting lemma, and 6, 10 and 20 for four, five and six labels from the excluded comparisons | `Lean-accepted` in [NaturalMeters.lean](../../proofs/NaturalMeters.lean) |
| Group lemma for the complete graph on four points | `Lean-accepted` in the same file |
| Seven comparisons that two readings cannot exclude, for three labels | `Lean-accepted` in the same file |
| Arithmetic of the projective plane on six points | `Lean-accepted` in the same file |
| Five readings pass every test on homology groups for four labels | `written`, with the table of limits `Lean-accepted` in [FiveOrders.lean](../../proofs/FiveOrders.lean) |
| Four readings fail that test | `computed` by two searches |

## Notation

For a nonempty set $F$ of labels write $\bar F$ for the complex of all nonempty subsets of $F$, $\partial F$ for the proper ones, and $A_F$ for all nonempty sets that do not contain $F$. Let $V$ be the complex of the $n$ single points. Fix the isomorphisms $\varphi_K:\widetilde H_*(K)\to\widetilde H_*(X(K))$.

The heart of the proof is that the spaces $X(K)$ remember the faces. We build chains $c(F)$ that play the role of the faces, and then show that they carry the homology. Once this is known, a comparison of $\bar F$ with $A_F$ is impossible, and a short count finishes.

## Step 1. The points can be told apart

Let $n\ge3$. The space $X(V)$ has $n$ path components. For two labels $i,j$ the space $X(\{i,j\})$ of the two points has two components. By naturality and because $\varphi_V$ is injective, they go to two different components of $X(V)$. Call this pair of components $P_{ij}$. Different pairs of labels give different pairs $P_{ij}$, and $P_{ij}+P_{ik}=P_{jk}$ modulo 2. So $P_{ij}$ and $P_{ik}$ share exactly one component, and no component lies in all of $P_{ij},P_{ik},P_{jk}$. For fixed $i$ the pairs $P_{ij}$ meet pairwise. Pairwise meeting pairs have a common member or form a triangle of three pairs. For $n\ge5$ there are more than three of them, and for $n=4$ a triangle would give $P_{ij}+P_{ik}+P_{il}=0$, which contradicts injectivity. Hence for $n\ge4$ they share one component $C_i$. For $n=3$ put $C_i=P_{ij}\cap P_{ik}$. If $C_i=C_j$, this component would lie in all of $P_{ij},P_{ik},P_{jk}$. So the components $C_1,\dots,C_n$ are different and $P_{ij}=\{C_i,C_j\}$.

Choose a point $b_i$ in each $C_i$.

## Step 2. Chains that stand for the faces

Let $K$ run over complexes with $V\subseteq K$. Use singular chains with coefficients in $\mathbb Z/4$. Put $c(\{i\})=b_i$. For a pair $i<j$ let $c(\{i,j\})$ be a path from $b_i$ to $b_j$ in $X(\overline{\{i,j\}}\cup V)$. It exists because $P_{ij}$ becomes zero there. For larger $F$ choose $c(F)$ in $X(\bar F\cup V)$ by induction on size with $\partial c(F)=\sum\pm c(F\setminus\{i\})$, with the usual signs. This is possible because $\bar F\cup V$ has no homology in positive degrees. The same then holds for $X(\bar F\cup V)$ over the two-element field, and over $\mathbb Z/4$ by the long exact sequence for $0\to\mathbb Z/2\to\mathbb Z/4\to\mathbb Z/2\to0$.

Sending $F$ to $c(F)$ is a chain map $h$ from the simplicial chains of $K$ to the singular chains of $X(K)$. It commutes with inclusions of complexes that contain $V$. Reduced modulo 2 it induces maps $h_*$ on homology. The claim to be proved is $h_*=\varphi$.

## Step 3. In each degree the chains see everything or nothing

**Lemma.** For $1\le q\le n-3$ there is $\lambda_q\in\{0,1\}$ with $h_*=\lambda_q\varphi_K$ on $H_q(K)$ for every $K\supseteq V$.

For a set $T$ of $q+2$ labels the group $H_q(\partial T\cup V)$ has one nonzero element $[\partial T]$, so $h_*[\partial T]=\lambda_T\,\varphi[\partial T]$. Let $U$ have $q+3$ labels and consider all sets of at most $q+1$ labels from $U$, together with $V$. In this complex the sum of all $[\partial T]$ with $T\subset U$ is zero and this is the only relation, since a relation is a $(q+1)$-cycle of the full simplex on $U$. Applying $h_*$ gives $\sum_T\lambda_T\varphi[\partial T]=0$, so all $\lambda_T$ with $T\subset U$ agree. Exchanging one label at a time connects any two sets of $q+2$ labels. So $\lambda_T=\lambda_q$ for all $T$.

Now let $K\supseteq V$. A class in $H_q(K)$ comes from a cycle in the part of $K$ with at most $q+1$ labels per face, so we may assume that $K$ has no larger faces. Let $S$ be the complex of all nonempty sets of at most $q+1$ labels. There are no boundaries in degree $q$, so $H_q(K)$ embeds in $H_q(S)$, and hence $H_q(X(K))$ embeds in $H_q(X(S))$. Every $q$-cycle of $S$ is a sum of cycles $\partial T$. The formula holds in $S$ and therefore in $K$.

## Step 4. The edges are seen

**Claim.** $\lambda_1=1$ for $n\ge4$.

Suppose $\lambda_1=0$. Let $P$ consist of the edges from 1 to each label above 4. All graphs in this step contain $V$ and $P$. Let $G$ be the complete graph on 1, 2, 3, 4 with $P$ and $V$ added, and let $Y=X(G)$. Then $Y$ is path connected, $H_1(Y)$ has dimension three and $H_2(Y)=0$.

**Edge loops are central.** Call a composite of the paths $c(\{i,j\})$ and their reverses an edge path. A closed edge path has class zero in $H_1(Y)$, because its class is $h_*$ of a cycle.

Let $E$ be the group of order 512 that is the largest quotient of the free group on $e_1,e_2,e_3$ in which squares and commutators are central and have order at most two. It has a central subgroup $W$ of order 64 generated by the three squares and the three commutators, and $E/W=\mathbb F_2^3$. Identify $E/W$ with $H_1(Y)$. The obstruction to lifting $\pi_1(Y,b_1)\to H_1(Y)$ to a homomorphism $\rho:\pi_1(Y,b_1)\to E$ lies in $H^2(\pi_1(Y);W)$. This group embeds in $H^2(Y;W)=\operatorname{Hom}(H_2(Y),W)=0$. So $\rho$ exists.

For a loop $g$ at $b_i$ with $i\le4$ choose an edge path $u$ from $b_1$ to $b_i$ and put $\rho(g)=\rho(ugu^{-1})$. Two choices of $u$ differ by a closed edge path, whose image lies in the central subgroup $W$. So $\rho(g)$ does not depend on $u$.

**Loops for the seven circles.** The complete graph on four points has four triangles and three squares. For each such circle $s$ the group $H_1(X(s\cup V\cup P))$ has one nonzero element $\varphi[s]$. It lives in one path component, and every path component contains some $b_i$ with $i\le 4$, since $V\cup P$ already meets every component of $s\cup V\cup P$ in such a label. Choose a loop $g_s$ at this $b_i$ with class $\varphi[s]$ and let $R_s=\rho(g_s)$.

Number the triangles $t_1,\dots,t_4$. The classes of $t_1,t_2,t_3$ form a basis of $H_1(Y)$ and $t_4$ has their sum as class. We can multiply $\rho$ by a homomorphism from $H_1(Y)$ to $W$, and so assume $R_{t_i}=e_i$ for $i\le3$. Write $t=R_{t_4}$.

**Each square lies in two small subgroups.** Remove one edge $e$ from $G$. The remaining graph $\theta$ contains exactly two triangles $t_i,t_j$ and one square $s$, and $[s]=[t_i]+[t_j]$. The space $X(\theta)$ is path connected and its $H_1$ is spanned by $\varphi[t_i],\varphi[t_j]$. Edge paths inside $\theta$ reach all labels. Any element of $\pi_1(X(\theta))$ is a product of transported powers of $g_{t_i}$ and $g_{t_j}$ and of squares. The square of an element of $E$ depends only on its class in $E/W$. So $\rho$ sends $\pi_1(X(\theta))$ into the subgroup generated by $R_{t_i}$ and $R_{t_j}$. In particular $R_s$ lies in this subgroup.

The square $s$ also avoids the edge opposite to $e$. Removing that edge leaves the other two triangles and the same $s$. So each of the three squares gives one element that lies in two subgroups.

| Class of $R_s$ | First subgroup | Second subgroup |
|---|---|---|
| $e_1+e_2$ | generated by $e_1,e_2$ | generated by $e_3,t$ |
| $e_1+e_3$ | generated by $e_1,e_3$ | generated by $e_2,t$ |
| $e_2+e_3$ | generated by $e_2,e_3$ | generated by $e_1,t$ |

**Group lemma.** This is impossible. Write an element of $E$ as $(v_1,v_2,v_3;s_1,s_2,s_3,a,b,c)$ where $a,b,c$ are the coefficients of $[e_1,e_2],[e_1,e_3],[e_2,e_3]$. In a product the $v_i$ and the last six bits add, with the extra terms $v_iv_i'$ for $s_i$, and $v_1v_2'$, $v_1v_3'$, $v_2v_3'$ for $a,b,c$. Here $t$ has $v=(1,1,1)$ and some $a_t,b_t,c_t$.

* In the subgroup of $e_1,e_2$ we have $v_3=b=c=0$. In the subgroup of $e_3,t$ we have $v_1=v_2$, so $b+c$ is additive. It is 0 on $e_3$ and $b_t+c_t$ on $t$. An element of class $e_1+e_2$ uses $t$ an odd number of times. In both subgroups at once this gives $b_t+c_t=0$.
* In the subgroup of $e_1,e_3$ we have $v_2=a=c=0$. In the subgroup of $e_2,t$ we have $v_1=v_3$, so $a+c+v_1v_2$ is additive. It is 0 on $e_2$ and $a_t+c_t+1$ on $t$. Class $e_1+e_3$ gives $a_t+c_t+1=0$.
* In the subgroup of $e_2,e_3$ we have $v_1=a=b=0$. In the subgroup of $e_1,t$ we have $v_2=v_3$, so $a+b$ is additive. It is 0 on $e_1$ and $a_t+b_t$ on $t$. Class $e_2+e_3$ gives $a_t+b_t=0$.

The sum of the three equations is $1=0$. So $\lambda_1=1$.

## Step 5. The higher faces are seen

**Claim.** $\lambda_q=1$ whenever $q\ge1$ and $2q+2\le n$.

Step 4 is the case $q=1$. Let $q\ge2$ and assume $\lambda_{q-1}=1$. Take the triangulation of the projective plane with six vertices and ten triangles, and suspend it $q-2$ times with two more labels each time. This gives a complex $M$ of dimension $q$ on $2q+2$ labels. It carries an integral chain $z$ with every coefficient $1$ or $-1$ and $\partial z=2y$, where $y$ modulo 2 is a cycle that is not a boundary. For the plane this is a [finite check](#reproduce). For a suspension with new labels $a,b$ take the join of $z$ with $a-b$. Its boundary is twice the join of $y$ with $a-b$, and suspension is an isomorphism on homology.

Suppose $\lambda_q=0$. Then $h(z)$ modulo 2 is a boundary in $X(M\cup V)$, so over $\mathbb Z/4$ we have $h(z)=\partial w+2u$. Taking boundaries gives $2h(y)=2\partial u$, so $h(y)$ is a boundary modulo 2. But $h_*[y]=\lambda_{q-1}\varphi[y]=\varphi[y]\ne0$. This contradiction proves the claim.

## Step 6. A face is never below its complex

**Claim.** Let $n\ge4$, $r=\lfloor n/2\rfloor$ and let $F$ have $r$ labels. Then some limit is strictly larger for $\bar F$ than for $A_F$.

Otherwise $X(\bar F)\subseteq X(A_F)$. Work modulo 2.

1. Let $\zeta$ be a cycle in $X(\partial F)$ that represents $\varphi[\partial F]$ in degree $r-2$, in reduced homology if $r=2$. Since $X(\bar F)$ has no reduced homology, $\zeta=\partial\gamma$ with $\gamma$ in $X(\bar F)$.
2. In $X(\partial F\cup V)$ the cycle $h(\partial F)$ represents the same class as $\zeta$. For $r=2$ this is Step 1. For $r\ge3$ it is $\lambda_{r-2}=1$. So $h(\partial F)=\zeta+\partial\delta$ with $\delta$ in $X(\partial F\cup V)$.
3. Both $c(F)$ and $\gamma+\delta$ have boundary $h(\partial F)$. They lie in $X(\bar F\cup V)$, which has no homology in degree $r-1$. So they differ by a boundary there.
4. Choose a label $v$ outside $F$, and put $T=F\cup\{v\}$ and $B=A_F\cup\bar F$. Then $\partial T\subseteq B$, and $h(\partial T)=c(F)+\sum c(G)$ over the other facets $G$ of $T$. In $X(B)$ it is homologous to $\gamma+\delta+\sum c(G)$. All these chains lie in $X(A_F)$: $\gamma$ by assumption, $\delta$ because $\partial F\cup V\subseteq A_F$, and $c(G)$ because $\bar G\cup V\subseteq A_F$. The complex $A_F$ is contractible, being the join of $\partial F$ with the full simplex on the other labels. So this cycle is a boundary and $h_*[\partial T]=0$ in $H_{r-1}(X(B))$.
5. But $h_*[\partial T]=\lambda_{r-1}\varphi[\partial T]=\varphi[\partial T]$, and $[\partial T]\ne0$ in $H_{r-1}(B)$, because $B$ arises from $A_F$ by adding the single face $F$ and $\partial T$ contains $F$ once. This is a contradiction.

## Step 7. Counting

For each set $F$ of $r=\lfloor n/2\rfloor$ labels choose a limit that is strictly larger for $\bar F$ than for $A_F$. Two different sets $F,G$ of the same size cannot share it. Indeed $\bar F\subseteq A_G$ and $\bar G\subseteq A_F$, so the limit would satisfy
$$
\bar F\le A_G<\bar G\le A_F<\bar F .
$$
This needs $\binom nr$ limits and proves the theorem for $n\ge4$.

## Three labels and fewer

Let $n=3$. Call a comparison dead if some class of reduced homology vanishes on the way and survives above. Then the limits of the first complex cannot all be at most those of the second. Here are seven such pairs, written by their largest sets. In rows 2, 3 and 6 the first complex is connected and two of its points are apart in the second. In the other rows the second complex is connected and two points of the first are apart in the union. Either way the class of this pair of points vanishes on the way and survives above.

| | First | Second |
|---|---|---|
| 1 | $\{1\},\{2\}$ | $\{1,3\}$ |
| 2 | $\{1,3\}$ | $\{1\},\{2,3\}$ |
| 3 | $\{2,3\}$ | $\{2\},\{1,3\}$ |
| 4 | $\{1\},\{2\}$ | $\{2,3\}$ |
| 5 | $\{2\},\{3\}$ | $\{1,2\}$ |
| 6 | $\{1,2\}$ | $\{2\},\{1,3\}$ |
| 7 | $\{1\},\{3\}$ | $\{1,2\}$ |

Each pair and the next, and the last and the first, have the first complex of either one inside the second complex of the other. By the chain of inequalities in Step 7 no limit can exclude both. Seven is odd, so two limits cannot exclude all seven. Three limits suffice by the named construction.

For $n=2$ one limit suffices. Order the five complexes as the empty one, point 1, point 2, both points, the edge, and let the spaces be the empty set, a point, the same point, that point with a second one, and one point. The [diagram construction](face_meters.md#one-adjustable-reading-per-grade-coordinate) realizes this chain. It cannot be done with none. For $n=1$ all reduced homology in degrees zero and higher vanishes, so the settings can stay constant.

Ordinary homology also records which component a single point belongs to. Then $F=\{i\}$ cannot lie below $A_F$, since in $A_F\cup\bar F$ the point $i$ is its own component. Step 7 with one-element sets gives $n$ limits, which is the required number for $n\le3$. For $n\ge4$ ordinary agreement implies reduced agreement, by taking kernels of the maps to the full simplex.

## Why the test on homology groups stops at five

The [suggested test](flat_orders.md#stronger-lower-bound-without-named-trials) was to list the extra comparisons $K\le L$ that four or five limits force, and to reject those for which no linear maps $\widetilde H_*(K)\to\widetilde H_*(L)$ fit between the given maps. For four labels this rejects 17,757 of the 27,889 ordered pairs. The rejected pairs are generated by 77 extreme ones.

* **Four limits fail this test.** Already 22 of the 77 extreme pairs, all about which points are connected, cannot be excluded by four limits. So five is the best bound from this test alone.
* **Five limits pass it.** There are [five readings on the 167 complexes](../../proofs/FiveOrders.lean), each growing with the complex, whose common comparisons are the inclusions and just 30 more. In each extra pair $K\le L$ the complex $K$ is a forest containing the edge 12, the rest of $K$ lies in $L$, and $L$ connects 1 and 2 in another way. Send each component of $K$ to the component of $L$ with the same labels, and use zero maps in higher degrees. This commutes with everything. Composites in degree zero are determined by labels. In higher degrees a complex $K$ that starts an extra comparison has no homology, and neither does any complex inside it.

So there is a system of vector spaces and maps over the grid of five limits that restricts to the homology of all 167 complexes, and no system of spaces has it as homology. The theorem of Harrington, Otter, Schenck and Tillmann that [every such system in one positive degree is the homology of growing complexes](https://arxiv.org/pdf/1708.07390) does not contradict this. Their complexes may have other homology in the neighboring degrees. Here the degrees zero, one and two are prescribed at the same time.

## A shorter proof under a stronger assumption

Suppose the agreement also covers the relative homology of each pair $L\subseteq K$. This is automatic if the spaces $X(K)$ are linked to the complexes by equivalences that commute with inclusions. Then the lower bound needs none of Steps 1 to 5. For a set $F$ of $r$ labels the map $H_{r-1}(\bar F,\partial F)\to H_{r-1}(A_F\cup\bar F,A_F)$ is an isomorphism between one-dimensional groups. If $X(\bar F)\subseteq X(A_F)$, the corresponding map for the spaces is zero. So $\bar F$ never lies below $A_F$, for any size $r$ and any coefficients, and Step 7 applies. This version is `written` for every $n\ge1$.

## What Lean checks

[NaturalMeters.lean](../../proofs/NaturalMeters.lean) defines sets of labels, downward closed families, $\bar F$, $A_F$ and monotone readings.

* `antichain_needs` is Step 7 for any list of sets none of which contains another. `six_readings`, `ten_readings` and `twenty_readings` apply it to all middle sets for four, five and six labels. Their hypothesis is the claim of Step 6.
* `no_balanced_loops` is the group lemma of Step 4. The group is given by its multiplication table on nine bits, and the subgroups are generated by products. `mul_assoc` and `fourth` confirm that it is a group of exponent four.
* `dead_class` is the rule behind the table for three labels, for any system of sets with a zero element. `three_readings` is the count.
* `plane_twice` and `plane_class` are the facts about the projective plane used in Step 5.

[FiveOrders.lean](../../proofs/FiveOrders.lean) contains a table of five limits for each of the 167 complexes. It proves that the table is complete, that every limit grows with the complex, and that every comparison common to all five is an inclusion or has the form described above.

The topology in Steps 1 to 6 is outside Lean.

## Reproduce

~~~text
python -B lab/natural_meters.py 4
python -B lab/test_natural_meters.py
~~~

The [program](../../lab/natural_meters.py) lists the excluded comparisons by linear algebra and finds the least number of readings that exclude them. The [tests](../../lab/test_natural_meters.py) repeat the linear algebra modulo 2, 3 and 10,007 with the same 17,757 pairs, search for four readings by a second method, check the table of five readings against the actual homology maps, run through all 64 choices of $t$ in the group lemma, and check the projective plane and its suspensions through dimension five.

## Scope and limits

* The coefficients matter in Steps 4 and 5. Both use that 2 is zero. For rational coefficients or an odd prime the test on homology groups still gives at least five limits for four labels, checked modulo 3 and 10,007, and six suffice. Whether five can be realized there is open. In the group lemma the obstruction is an odd number that would have to vanish, which is no contradiction when 2 can be inverted.
* All degrees are used. Step 4 needs the second homology of the complete graph to vanish in the spaces as well.
* Monotone limits and isomorphisms that commute with inclusions are required. Agreement of the homology groups one request at a time is a weaker demand and is not treated here.
* The count concerns adjustable limits only. The number of permanent comparisons and the number of positions are unrestricted. For bounded positions see [the earlier sharp counts](flat_packing.md).

No earlier result was found. The search covered order dimension of partition and subspace lattices, realization of diagrams of homology groups by spaces, multiparameter persistence, and Stallings' theorem on central series. The tools are standard: obstruction theory for central extensions, chains chosen face by face, and the Bockstein sequence.
