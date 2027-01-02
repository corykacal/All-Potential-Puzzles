# A loop of order five with 22 triangles

**Nine vertices, 30 edges and 22 triangles are simultaneously minimal** for a finite abstract simplicial complex whose first integral homology contains an element of order five. The example even has fundamental group $\mathbb Z/5$. Thus the minimum number of triangles for that fundamental group, its [simplicial complexity](https://arxiv.org/pdf/1501.01173#page=6), is 22.

[Benedetti, Lai, Lofano and Lutz, Figure 6](https://arxiv.org/pdf/2107.09862#page=18) give an order-five example with counts $(9,32,24)$. The construction here saves two edges and two triangles. Their componentwise minimality conjecture concerns orders three and four, treated in the [earlier note](third_row.md#small-complexes-without-any-weight-hypothesis). [Govc, Marzantowicz, Michalak and Pavešić, Theorems 4.8 and 5.1](https://arxiv.org/pdf/2511.02586#page=20) already settle the vertex count by classifying small fundamental groups. We use that result in the short proof and also give a separate elementary vertex argument below. No worldwide priority claim is made.

## Two disks with prescribed boundary words

Write $P=0120$ and $Q=0340$ for oriented loops on the graph of two triangles meeting at vertex 0, with their interiors empty. Take these oriented facets and all their subfaces, one digit per vertex.

~~~
032 014 035 054 134 153 234 245 125
016 126 072 276 017 187 128 082 063 364 467 478 048
~~~

The two lines are images of disks attached to that graph. The first has boundary word $PQQ$, the second $PPQ^{-1}$. To see the disks explicitly, give the two nine-sided polygons labels $012034034$ and $012012043$ around their rims. Use interior labels $5$ in the first disk and $6,7,8$ in the second. The [constructor](../../lab/order_five.py) gives the corresponding triangles in local indices, prior to identification. Their vertex links are paths at the rim and circles inside. Each is connected with Euler characteristic one and the stated single boundary, hence a disk.

Projection by the labels leaves all faces distinct and nondegenerate. Each graph edge occurs three times, exactly its rim occurrences. Each other edge occurs twice in opposite directions within one disk, and every interior vertex has its own label. Thus only the advertised boundary identifications occur. In particular the signed boundaries are $P+2Q$ and $2P-Q$. There are six graph edges and $(3\cdot22-3\cdot6)/2=24$ others.

Van Kampen gives
$$
\pi_1=\langle P,Q\mid PQ^2=1,\ P^2 Q^{-1}=1\rangle
      =\langle P\mid P^5=1\rangle .
$$
Indeed $Q=P^2$. Both marked loops have exact order five. Abelianizing gives the required homology.

In the [weighted housing model](stable_diagrams.md#a-weighted-construction), vertices name stages and a face means that a single support can use those stages together. Represent the complex, for instance, by charging one on the vertices of each minimal forbidden set and zero elsewhere in a separate row, with cap half a unit below that set's size. The [five-row program](row_trades.md#five-rows-for-the-nine-stage-order-five-complex) attains the minimum number of additive rows on this exact labeling. The horizontal control can use $c=1/2$. The player translates a fixed-orientation piece or point between fixed endpoints while respecting projected total travel bounds. Pauses, reversals and contact are allowed. Moving around $P$ continuously changes a whole successful motion. The question is how many laps can first be contracted through such motions, fixing the base motion. The answer is five. The size theorem counts simplices in a representation, without asserting minimal travel readings, printability or a physical trial.

## A lower bound from two integer circulations

Consider the matrix of oriented triangle boundaries. Its integer cokernel has the same torsion as first homology because the quotient by first homology is free abelian. An element of order five gives a rank drop modulo five, by Smith normal form. Choose rationally independent columns spanning the rational image and then an inclusion-minimal dependent subset of them modulo five.

Keep just those triangles and their subfaces. Write $v,e,f$ for the resulting counts and $d_a$ for the number of triangles on edge $a$. The dependence uses every triangle. Thus each $d_a\ge2$, and the support is connected since a dependence on disconnected parts separates. Independence over the rationals gives $f\le e-v+1$, the dimension of the graph cycle space. Put
$$
s=\sum_a(d_a-2)=3f-2e,\qquad
e\ge3(v-1)+s,\qquad f\ge2(v-1)+s .
$$

Orient the triangles so their coefficients in the mod-five dependence are 1 or 2. Call the two resulting classes $A,B$ and let $x,y$ be the integral boundaries of the sums of their oriented triangles, respectively. Then $x+2y$ and $2x-y$ are divisible by five, giving integral circulations
$$
R=(x+2y)/5,\qquad S=(2x-y)/5,\qquad x=R+2S,\qquad y=2R-S .
$$
Both are nonzero because each numerator is the boundary of a nonzero rational chain on independent columns.

**Edge estimate.** On any edge with $d$ incidences, $|x_a|+|y_a|\le d$ gives
$$
|R_a|+|S_a|\le 3d/5.
$$
This is at most $d-2$ for $d\ge5$, and rounding down suffices for $d=3,4$. At $d=2$, $|x_a+2y_a|\le4$ forces $x_a+2y_a=0$. With $|x_a|+|y_a|\le2$ this requires both zero.

A nonzero integral circulation on a simple graph has sum of absolute coefficients at least three. Orient edges by their signs, use multiplicity equal to the magnitude and follow directed edges until a cycle closes. Its length is at least three. Therefore
$$
s\ \ge\ \lVert R\rVert_1+\lVert S\rVert_1\ \ge\ 6.
$$

The retained complex itself has order-five torsion since its columns are independent over the rationals and dependent modulo five. By [Govc et al., Theorem 4.8](https://arxiv.org/pdf/2511.02586#page=20), no connected complex on at most eight vertices has such torsion. Abelianization of the listed groups and any free factor introduces no element of order five. Hence $v\ge9$, forcing $e\ge30$ and $f\ge22$. The original complex has at least these counts.

[Lean](../../proofs/FifthFlow.lean) verifies the six-incidence lower bound starting with balanced signed columns of mass three, positive row incidences, independence and a full-support mod-five relation. With the graph rank inequality and the vertex lower bound supplied, it derives both counts. Equality in either forces the triple $(9,30,22)$ on this support. The two transformed flows then each have mass three and share at most one edge. The numbers of edges of degrees three and four must be $(6,0)$ or $(4,1)$, with all remaining degrees two. The [geometric argument below](#every-minimum-support-has-the-same-two-disks-after-cutting) excludes the second pattern. Support extraction, the nine-vertex lower bound and attainment remain outside these formal checks. Run **python -B lab/check_station.py** with Lean 4.12.

## An independent exclusion on eight vertices

This argument supplies the vertex step without the classification. Suppose $v\le8$. Since $e\le\binom v2$ and $s\ge6$, the only possibility is $v=8$ and $s=6$ or $7$. Also $e=21+s$ since $e-3(v-1)-s=3(e-v+1-f)$ is a nonnegative multiple of three.

### Only two short circuits

Each of $R,S$ has length three or four. The cycle extraction above shows each is a single simple directed circuit, since a nonempty remainder would need three more edges. Also $s$ has the same parity as the sum of these lengths. Indeed modulo two, $R_a+S_a\equiv x_a+y_a\equiv d_a$. Thus equality holds edge by edge in
$$
|R_a|+|S_a|\le d_a-2.
$$
Neither $x$ nor $y$ can vanish by the relative lengths of the circuits in $x=R+2S$ and $y=2R-S$. These two boundaries are independent over the rationals because the two nonempty classes have disjoint independent columns. So $R,S$ are independent too. Assume $R$ is the triangle. Multiplying the original dependence by two exchanges the classes up to orientation and sends $(R,S)$ to $(S,-R)$.

Let $H$ be the union of the circuits, with $h$ vertices, $m$ edges and cycle rank $r$. It contains exactly the edges of degree above two. On an edge used by one circuit the absolute boundary coefficients of $A,B$ are 1 and 2 in some order. On a shared edge they are 1 and 3. In each case the sum already uses the entire degree, so each class uses the edge and there is no cancellation there. Outside $H$ the two incident faces belong to one class and have opposite signs along that edge. Call these edges ordinary.

### How much of the graph must each class use?

For $i=A,B$ let $v_i,e_i,f_i$ count its vertices, edges and faces. Partition its faces by adjacency across ordinary edges, with $q_i$ parts. The signed sum in each part gives a boundary supported on $H$. All these boundaries are independent by rational independence, so $q_A+q_B\le r$.

The graph of each class is connected. If $H$ is connected this follows since each part meets $H$ and each class contains all of $H$. If $H$ is disconnected the two circuits are disjoint, so $r=2$ and each class has just one part.

In the graph cycle space for class $i$, the span of its triangle boundaries meets the cycle space of $H$ in dimension exactly $q_i$. Indeed cancellation along each ordinary edge forces equal coefficients on its two incident oriented faces. Therefore
$$
f_i+r-q_i\le e_i-v_i+1 .
$$
Write $b_i=2e_i-3f_i$. Only edges in $H$ contribute, giving $b_A\le3$, $b_B\le4$ and $b_A+b_B=2m-s$. For example, in $A$ only the edges of $R$ can contribute positively. Thus
$$
e_i\ge3(v_i-1+r-q_i)-b_i\ \ge\ 3v_i-b_i .
$$
Each class needs at least six vertices by the simple graph bound and $h\ge4$.

There are $m$ common edges and at least $h$ common vertices. Adding the inequalities gives
$$
e+m\ge3(v+h-2+r)-(2m-s).
$$
Substituting $e=3(v-1)+s$ yields $m\ge h+r-1$. Since $r=m-h+\#\text{components}(H)$, equality is forced. In particular $H$ is connected, precisely its vertices are shared, and $v_A+v_B=8+h$.

The two circuits share at least one vertex, so $4\le h\le6$. To count available edges, subtract $\binom h2$ from $\binom{v_A}2+\binom{v_B}2$. At $h=4,5$ the sizes must be $(6,6)$ or $(6,7)$ up to exchange, allowing only 24 or 26 edges. At $h=6$ the circuits are a triangle and a quadrilateral sharing just one vertex, so $e=28$. The split $(7,7)$ allows only 27. We are left with $(6,8)$ up to exchange, and all 28 edges are present.

### Two final cases

Write the circuits as $0120$ and $03450$ ignoring direction. Here $r=2$ and each class is connected across ordinary edges. A face using three edges of $H$ would be isolated for this adjacency, so none occurs. The larger class uses all edges incident to the two private vertices, say $u,w$.

* **If $A$ has six vertices**, it uses at least $3\cdot6-3=15$ edges, all pairs among the shared vertices. Thus each of the three edges of $R$ must use both private vertices as its third vertices in $B$. The three faces coning $R$ to $u$ form a whole ordinary adjacency part, since each radial edge is already used twice. This contradicts the single part in $B$.
* **If $B$ has six vertices**, it uses at least 14 edges, leaving at most one ordinary edge among the shared vertices for $A$. Such an edge cannot touch 0. Otherwise in $B$ every edge at 0 would belong to $H$. Each of the four face incidences on $01,02$ would have to pair with an incidence on $03,05$, since $012$ cannot be a face. There are just two such incidences.

In the second case, $A$ needs two third vertices on every edge of $S$. At most one of its faces can lie wholly on the six shared vertices. Each such face must use the sole available ordinary edge there, and two would form a whole adjacency part. Unless a face uses two edges of $S$, at least three edges of $S$ use both $u,w$ as third vertices and the fourth uses at least one. This gives a full cone on $S$ to one private vertex, again an isolated part.

A face using two edges of $S$ needs a diagonal of that quadrilateral. Only $35$ is possible since the ordinary edge cannot touch 0. The other face on $35$ must use a private vertex, say $u$. At each of $3,5$ the unaffected incident edge of $S$ already uses $u$ and $w$. Thus $3u$ and $5u$ are now used twice. Neither affected edge can use $u$ and both must use $w$, giving the forbidden full cone once more. This proves the eight-vertex exclusion.

## Every minimum support has the same two disks after cutting

**Rigidity.** If either minimum edge or triangle count is attained, the extracted support has the face counts $(9,30,22)$. Its six exceptional edges form two triangles meeting at one vertex. Cutting the faces apart along those edges gives two disks. Their boundary words, up to orientation and cyclic shifts, are exactly the two used in the construction. In particular the support has fundamental group $\mathbb Z/5$, even though the hypothesis asked only for a homology element. This conclusion about the attaching maps allows different triangulations of the disks.

Indeed the inequalities force $v=9$, $s=6$ and equality $e=3(v-1)+s$ on that support. The argument in [Only two short circuits](#only-two-short-circuits) applies unchanged. Both $R,S$ are triangles. In [the class count](#how-much-of-the-graph-must-each-class-use) the calculation through $m\ge h+r-1$ also applies, now with nine vertices. Thus $H$ is connected, the classes share exactly its vertices and $v_A+v_B=9+h$. Its cycle rank is two, so each class forms a single part across ordinary edges.

Suppose the two triangles share an edge. By exchanging the two classes with the sign change above if needed, take $R=0120$, $S=0130$ with the same direction on $01$. The absolute incidences in $A$ on $01,03,13,02,12$ are $3,2,2,1,1$. Hence $b_A=1,b_B=3$. The class edge bounds $e_i\ge3v_i-b_i$ force $v_A\ge7$ and $v_B\ge6$. Since their sum is 13, both are tight and $B$ contains all fifteen pairs on six vertices.

[Lean](../../proofs/FifthPatch.lean) verifies the overlap and size deductions and the contradiction from the isolated cone. It uses actual vertex sets and walks through ordinary edges. It assumes the patch rank bounds, normalized incidence data, the ordinary edge capacity and connectivity hypotheses. Deriving those assumptions from a minimal cycle and identifying the disks below remain separate arguments.

So $23$ is unavailable to $A$. A triangle of $A$ entirely on the four common vertices would then use three exceptional edges and would be isolated in its ordinary adjacency, impossible. Thus $01$ uses all three private vertices of $A$ as third vertices. Edges $03$ and $13$ each use two of the three, with a common choice $w$. The three triangles coning $013$ to $w$ already exhaust their radial edges. They would be a whole part in $A$, which also needs faces on $02$ and $12$. This excludes the fourfold edge.

The two triangles therefore share just one vertex. Glue abstract copies of the faces along the ordinary paired edges only, identifying corners just as those gluings require. At any vertex the link pieces are intervals joined end to end. Each connected link is a circle or path, and no two link components have been identified at a corner. Thus each of the two connected pieces is a compact surface with boundary, coherently oriented by the face signs. There are 24 ordinary edges and 18 unglued boundary edges, the latter contributing 18 boundary vertices on these surfaces. With $n$ interior vertices in total, their summed Euler characteristic is
$$
(n+18)-(24+18)+22=n-2 .
$$
Every vertex outside the five-vertex graph $H$ contributes at least one interior vertex. Thus $n\ge4$. Each surface has nonempty boundary, so each characteristic is at most one. Equality forces two disks and exactly four interior vertices. None of these is identified to another or to $H$ when rebuilding the complex.

On the graph $H$ a boundary walk must complete its current triangle before it can change triangles at the common vertex. No edge is traversed in both directions within one class. The signed sums $R+2S,2R-S$ therefore force, up to cyclic shifts, the words $RSS$ and $RRS^{-1}$. Van Kampen gives the asserted group. In particular every complex attaining all three counts is homeomorphic to the indicated quotient of two disks. There is no room for extra edges or faces, and any tetrahedron would contradict rational independence. This last argument is mathematical and lies beyond the Lean equality checks.

## Discovery and independent checks

The search used the short circuits as targets. For two triangular circuits meeting at one vertex, prescribe the two signed boundary sums and grow the patches one directed edge at a time. When adding a face, consume its requested boundary incidences. For a fresh ordinary edge require one future incidence in the opposite direction. Close each patch with exactly one ordinary adjacency component and forbid reuse of its ordinary edges by the other patch. The six-vertex and eight-vertex patches above were the first successful pair after that connectivity filter. They share five vertices, giving nine in all. This search is only a route to the example. The lower bound uses no claim of exhaustive search.

The construction builds on the earlier [independent-column reduction](third_row.md#reduce-to-independent-columns). The parallel small-complex analysis contributed the patch dimension estimate and an independent check of the Smith factors. The two-disk description records how to reconstruct the successful case directly.

Run **python -B lab/order_five.py** to regenerate the oriented facets. Run **python -B lab/test_order_five.py** to check the disks, projection, signed boundaries, edge multiplicities and the local estimate through degree seven. Independently the [Smith check](../../lab/test_third_row.py) gives 21 unit factors followed by 5. The [presentation reduction](../../lab/turn_orders.py) returns one generator and one relation of length five, with each marked loop nonzero modulo five. These are finite model checks. The analytic argument includes steps beyond the checks.
