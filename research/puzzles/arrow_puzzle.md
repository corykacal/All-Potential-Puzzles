# Which missing arrows fit together?

Can fewer adjustable limits reproduce the observed changes in a puzzle? A tempting shortcut tests each new comparison separately. **Four settings suffice to underestimate the minimum number of limits.** Even testing every group of up to a million proposed comparisons can underestimate that minimum by an arbitrarily large factor.

Our second construction uses at most four outcomes per setting. One observer tracks individual solution components. Another allows sums over $\mathbb F_2$, as in a first-homology diagram. With the same order and the same sizes at each setting the two costs can be **any pair** $s,f$ with $2\le f\le s\le n$.

There are even [families with identical augmented integral homology](#four-outcomes-can-hide-the-entire-gap) and component costs ranging from two up to $n$. All their small restrictions agree as sets with maps. Turning each solution into a separate route between two common poles makes the entire family agree up to natural homotopy equivalence.

## The test

Use the [finite diagram comparison](../spaces/bare_diagrams.md#a-criterion-for-an-individual-diagram). Each setting gets a vector of upper limits. Every requested increase must be coordinatewise nondecreasing. A new comparison created by those vectors needs a map too. All maps must compose consistently, since allowing more travel in two stages has the same effect as allowing it at once. Testing a subset of new arrows adds those comparisons and takes transitive closure before asking whether maps exist. Each test gets its own choice of maps.

Minimize over a **positive** number of independently adjustable limits with unrestricted positions, as in the unmarked model. Fixed comparisons and controls are outside this cost. In the set problem each outcome is one solution component. Names are local to a setting. In the linear problem replace each set by the vector space with one basis vector per outcome. Apply the maps to basis elements and extend linearly. Added arrows may be arbitrary linear maps. Realizing this second observation alone need not preserve the component sets.

## Four settings, two proposed arrows

Use $A<B<C$ and $A<D$. A star represents a common solution. Other solutions can merge with it as budgets rise.

| Setting | Outcomes | Required maps |
| --- | --- | --- |
| A | $\star,u,v$ | Include into B. Send $v$ to the star in D. |
| B | $\star,u,v,w$ | Keep $w$ in C. Send $u,v$ to the star. |
| C | $\star,w$ | |
| D | $\star,u$ | |

All maps preserve the star and otherwise retain names. Use the composite for $A\to C$. Can all four stops lie on one dial in the order $A,B,D,C$?

* Adding just $B\to D$ works. Continue the old rule on A and choose either outcome for $w$.
* Adding just $D\to C$ works. Both elements must go to the star since $A\to D$ is onto and $A\to C$ is constant.
* Together the maps must carry $w$ from B to $w$ in C through a map that never reaches it.

This obstruction survives linearization. The image of $D\to C$ lies in the span of the star, excluding the independent basis vector for $w$. Comparing the size of D with the rank of $B\to C$ alone gives no obstruction.

Putting D below B would require recovering $v$ separately from the star. Putting C below D would require recovering $u$. Hence the displayed order is forced. Two limits suffice since the intersection of $A,B,C,D$ and $A,D,B,C$ gives exactly the requested order. Ties cannot help since they can be refined and the induced maps restricted.

**Minimality for the optimal count.** On at most three settings an antichain can always be put on a line, placing empty sets first. A single arrow and an isolated setting can be concatenated by placing an empty isolate first or a nonempty one last. Vector spaces always have zero maps. The only remaining non-total orders have one missing pair, so testing a single new arrow already decides feasibility on a line. The original order always needs at most two limits.

For a **specified order**, three settings already expose a failure of separate tests. Start with the identity between two two-element sets and an isolated singleton. Each proposed arrow placing the singleton between the other two is possible alone. Together they would factor the identity through one element. Placing the singleton last still gives a valid one-dial realization.

If [zero controls](../spaces/diagram_cost.md#exact-dimension-by-extension) are allowed, check that case separately. It requires an isomorphism with a constant diagram. Testing the two directions of a proposed tie separately already fails on two incomparable sets of sizes one and two. Functions exist both ways, but no pair can be mutually inverse.

## A puzzle with an arbitrarily long consistency test

Choose $n\ge2$ starts $A_i$ and a length $r\ge2$. Each start has a private row of lower settings $U_{i,1},\ldots,U_{i,r}$. Each neighboring pair feeds a common comparison setting $V_{i,j}$ for $1\le j<r$. The endpoints have additional tests $L_i,R_i$. Suppress the index $i$ within one row.

$$
L \ \longleftarrow\ U_1\ \longrightarrow\ V_1\
\longleftarrow\ U_2\ \longrightarrow\ \cdots\
\longleftarrow\ U_r\ \longrightarrow\ R .
$$

The row has $2r+1$ settings. The whole diagram has $n(2r+2)$. Require $A_i<L_i,R_i$ directly. For $j\ne i$ require $A_j$ below **every** setting of row $i$. These and transitivity are all the comparisons.

* Each $A_i,L_i,R_i$ has outcomes $\star,+$. The two direct tests from $A_i$ are identities. Every start entering a different row goes constantly to the star.
* Each $V$ and each interior $U$ has the palette star, red, blue, green. All maps from interior $U$ settings are identities on that palette.
* Each endpoint $U$ has $\star,p,q$. Its extra test sends $p$ to $+$ and both other outcomes to the star. The left endpoint sends $p,q$ to red, blue at $V_1$.
* At the right endpoint choose a rule from the table. Every map preserves the star.

| Row type | Colors of $p,q$ at the right | All new links possible on sets? | On binary vector spaces? |
| --- | --- | --- | --- |
| Aligned | red, blue | Yes | Yes |
| Exchanged | blue, red | No | Yes |
| Shifted | green, blue | No | No |

This is a commuting diagram. Every required two-step path from a different start stays at the star. There is even a compatible common choice at every setting.

### What a row tests

Propose adding the missing comparisons $A_i<U_{i,j}$ and $A_i<V_{i,j}$. The key links are the $r$ arrows to the lower $U$ settings. If all are added, the image of $+$ must go to $p$ at both endpoints in the set problem. Each $V$ forces the two neighboring colors to agree, so red must propagate the entire way. Exactly the aligned row permits this.

In the linear problem the shifted row still fails. The left test forces coefficient one on $p$, so red must have coefficient one in the common vector. The right endpoint of a shifted row cannot supply any red. The exchanged row works. Send the basis vector for $+$ to

$$
e_\star+e_p+e_q \quad\text{at either endpoint},\qquad
e_\star+e_{\rm red}+e_{\rm blue}\quad\text{on the shared palette}.
$$

Both tests give $e_+$ since the two star contributions cancel. Send the star basis vector to the star throughout. With **reduced** spaces based at the star, delete every star term. Thus the table holds also with just three generators per setting. Over another field use a minus sign on the star term in the displayed formulas.

If even one lower link is absent, every row works already on sets. Each connected run of linked positions can choose its own color. Use red for a run touching the left, the right color of $p$ for a run touching the right, and any palette color for interior runs. No run touches both ends. A new $V$ arrow receives the agreed color of any linked neighbor or an arbitrary color if neither is linked. This handles all extra $V$ arrows, including those forced by transitivity.

Consequently the proposal adding **all** these comparisons passes every joint test of fewer than $r$ new arrows. Closure can add arrows into $V$, but never a missing lower link. Each failing row gives a minimal incompatible family of exactly $r$ links.

## Exact cost and the gap between observations

**Theorem.** Let $b$ be the number of rows marked No in the relevant column. The minimum number of adjustable limits is exactly $\max(2,b)$. The minimum after testing only groups of fewer than $r$ proposed comparisons is two.

**Why the limits are needed.** Two distinct starts cannot be compared. If $A_i\le A_j$ then the identity from $A_i$ to $L_i$ factors through a map constantly to the star. In the linear problem the required range would have to lie in the star span. Thus one limit never suffices.

In each failing row $i$, at least one required threshold inequality for a proposed lower link must be false. For some coordinate $k$ and some $j$ we have

$$
\lambda_k(A_i)>\lambda_k(U_{i,j})\ge\lambda_k(A_\ell)
\qquad\text{for every }\ell\ne i.
$$

Coordinate $k$ has a unique largest start. It can therefore serve only one failing row. This argument also allows repeated threshold vectors and arbitrary extra comparisons elsewhere.

**How to attain the bound.** Use ranks in $k=\max(2,b)$ total orders as limit vectors. The following instructions give the orders explicitly.

1. Assign each failing row to its own coordinate, using the first $b$ coordinates. In each order first list the starts, then the rows as consecutive groups. Order the groups so that the row assigned to the coordinate, if any, comes first. The group lists on coordinates one and two must be reverses of each other. This is possible by putting the second assigned group last on coordinate one. In each order list the starts in reverse group order.
2. Inside each group list the lower settings left to right, inserting each upper setting immediately after the last lower neighbor it needs. Break the tie at the last step by putting $V_{r-1}$ before $R$. Use the mirror image on coordinate two. Thus the forward list is $U_1,L,U_2,V_1,\ldots,U_r,V_{r-1},R$ with the evident truncation for $r=2$. The two lists intersect exactly in the fence comparisons. Indeed the lower lists reverse, the upper lists reverse, and each nonincident lower point is outside the interval of neighbors of an upper point. It comes later than that upper point in one of the lists.
3. In a coordinate assigned to row $i$, interchange the last start $A_i$ with the very first setting of the first group. This is an endpoint $U$ of that row. It crosses just one proposed link, leaving all requested inequalities intact.

The first two orders keep starts mutually incomparable and different row groups mutually incomparable. Within each group the fence stays exact. The only extra comparisons are the proposed links, except for one omitted lower link per failing row. Hence the row constructions supply all maps. Omitting step three and using just the first two coordinates gives the locally successful proposal.

For any $2\le f\le s\le n$, choose $f$ shifted rows, $s-f$ exchanged rows and the remainder aligned. This gives the advertised costs $s$ on sets and $f$ on linear observations. In particular three exchanged rows of length two require three limits for components and just two for linear maps, with all 18 settings nonempty. The example with every row shifted gives an arbitrarily large gap between the local tests and the true linear answer as well.

### Even the small subdiagrams agree

Any two choices of row types on the same index set become naturally isomorphic when restricted to **any fewer than $2r-1$ settings**. In fact it suffices to omit at least one setting on each alternating path

$$
U_1,V_1,U_2,V_2,\ldots,V_{r-1},U_r.
$$

The diagrams differ only on the right endpoint injection. If its edge remains, permute the three colors throughout the connected portion of the retained palette path touching $V_{r-1}$. Choose that permutation to carry the old right pair to the new pair. The missing path setting prevents it from affecting a retained left injection. All starts entering from other rows use only the star, and both endpoint tests stay unchanged. Repeat independently in every row.

In particular, each such restriction needs at most two limits, by transferring the all-aligned realization and dropping unused settings. Thus even complete knowledge of the isomorphism types of all bounded-size restrictions, without consistent identifications across restrictions, need not determine the number of limits. This is distinct from the earlier test in which one knows the whole input diagram and tries small batches of optional arrows.

## Four outcomes can hide the entire gap

**Theorem.** Fix $n,r$ as above and $2\le f\le n$. There is one family of diagrams with all the following properties.

* The order, sizes, and augmented integral homology diagram are the same up to isomorphism. The isomorphisms even fix the star. Each setting has at most four outcomes.
* The component cost takes **every integer from $f$ to $n$**. All members have linear cost $f$.
* On any selection of at most $2r+1$ settings, the original set diagrams are naturally isomorphic, allowing local relabeling of all outcomes. If the star must stay fixed, the corresponding guarantee is $2r$ settings.
* After suspending the discrete spaces, the resulting diagrams are naturally homotopy equivalent by zigzags. Their minimum cost is $f$ even for that full homotopy comparison.

### Two endpoint tests

Keep $f$ shifted rows from the preceding example. On each remaining row use the palette $\star,p,q,z$ at every $U,V$, including both endpoints. All internal arrows are identities except possibly the last injection $U_r\to V_{r-1}$. The test at $L$ sends $p,q$ to $+$, and the test at $R$ sends only $p$ to $+$. Send every other outcome to the star.

| Version | Last injection | Palette colors reaching $+$ at the left | Palette colors reaching $+$ at the right |
| --- | --- | --- | --- |
| Open | Identity | $p,q$ | $p$ |
| Blocked | Swap $p,z$ | $p,q$ | $z$ |

Both versions admit every proper subset of lower links by the run argument. Linking the entire row on sets needs a common color and only the open version has one. Thus with $s-f$ blocked rows the component diagram needs exactly $s$ limits. In either version the linear comparison succeeds on the full row. For the blocked version the palette vector $e_p+e_z-e_\star$ gives $e_+$ at both tests. The shifted rows still force $f$ limits.

For $f=2$ we can instead use only open and blocked rows. With $b$ blocked rows the costs are then $\max(2,b)$ and two. For example, take three rows of length two. Switching from three open rows to three blocked rows raises the component cost from two to three. Both games have eighteen settings. They agree as unmarked set diagrams on every selection of five settings.

### Exactly how much of a row reveals the difference

Identify every internal four-outcome set with the palette via its bijections along the alternating path. In these coordinates all internal arrows are identities. The right test accepts $p$ in the open row and $z$ in the blocked row.

If **any** setting of $L,U_1,V_1,\ldots,U_r,R$ is omitted, the retained internal path has no connected portion touching both tests. Swap $p,z$ throughout the portion touching the right test, if present. Keep everything else fixed. This commutes with all retained arrows, including every map from an outside start, and preserves the star. Apply the change independently to each differing row.

Even a complete row on its own allows a relabeling when the star is unmarked. Permute the palette by $(\star\ q)(p\ z)$, interchange the two outcomes at $L$, and leave $R$ unchanged. The left accepted and rejected pairs exchange, and the right acceptance is carried to the new one. With at most $2r+1$ settings a complete row leaves no room for a start.

For a changed row these bounds are exact. A complete row with the star marked detects whether both tests can give $+$ together. Without marks add its own start $A_i$. Existence of all lower links is invariant under relabeling and distinguishes the two versions.

**Why four colors?** Within this template of internal bijections and binary endpoint tests, four are necessary to hide the change from both additive homology and all three-setting restrictions. An outside start, a tested endpoint and its test identify the star fiber even without marks. Thus the size of each accepted set is the same in both versions. In a blocked row the two accepted sets are nonempty, disjoint and omit the star. On at most three colors they must be singletons. In an open row these singletons coincide. Transport the two tests to the common palette and take their joint linear map to the direct sum of the two target spaces. In the open row its rank is two. In the blocked row the three columns for the pairs of readings $(\star,\star),(+,\star),(\star,+)$ are independent over every field. This rank is intrinsic to the diagram since the internal arrows are invertible. The lower bound concerns this particular row structure.

### One integral comparison on the whole diagram

The previous relabelings depend on which settings were retained. The following comparison works simultaneously on **all** arrows. As in the [two-reading tile construction](../spaces/fork_square.md#even-reduced-words-can-agree), first form the free group on each set. Each map sends a generator to its prescribed generator. In the common palette coordinates use the substitution from open to blocked
$$
T(\star)=\star,\qquad
T(p)=p\,\star^{-1}z,\qquad
T(q)=q,\qquad
T(z)=p\,q^{-1}\star .
$$
Keep the starts and the two tests unchanged. The inverse fixes $\star,q$ and sends
$$
p\longmapsto z\,\star^{-1}q,\qquad
z\longmapsto \star\,q^{-1}\star\,z^{-1}p .
$$
Substitution cancels to the original letters in either direction. The blocked left and right readings of $T(p)$ are $+\,\star^{-1}\star$ and $\star\,\star^{-1}+$ respectively, both equal to $+$. Those of $T(z)$ reduce to the star. The remaining generators and incoming constant maps agree directly. Every substituted word has exponent sum one.

Abelianization gives an integral natural isomorphism preserving the sum of coefficients and the star. It descends to reduced homology and works over every field. Positive homology vanishes for the discrete spaces. Thus even if the observer requires the augmented $H_0$ maps to come from actual spaces, the minimum for that observation is $f$. The all-open choice on the changeable rows supplies such a physical realization. The linear lower bound still applies. This uses the additive homology diagram, with no requirement that a chosen positive basis be preserved.

### Why one suspension suffices

Replace a finite set of outcomes by a graph with two poles and one edge between them for each outcome. This is the unreduced suspension. Maps fix the poles and carry each edge to the edge of its image. Collapse the star edge to a point. This is a natural equivalence at each setting by [the contractible subcomplex criterion](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=25). The result is a bouquet with one loop per nonstar outcome. Outcomes sent to the star give collapsed loops.

On a changed row use the palette identification above. The words for $T$ with $\star$ deleted give a based homotopy equivalence $t$ between the two palette bouquets. Realize each word by traversing its successive loops and reversing inverse letters. The inverse words give the inverse up to based homotopy, since each adjacent inverse pair shrinks along its own edge. Likewise each blocked test composed with $t$ is based homotopic to the corresponding open test.

For **strictly commuting** comparison maps use one copy of the mapping cylinder of $t$ at every internal position on that row. Collapse the segment traced by the basepoint. The cylinder retracts onto the blocked end by sliding along its interval, so both end inclusions are homotopy equivalences. Use identity maps along the internal path. The two based homotopies just described give maps from the end cylinders to the unchanged test bouquets. Every outside start entering the row goes to the collapsed basepoint, and its required composites still agree. This gives a single intermediate diagram receiving natural equivalences from both bouquet diagrams. Different changed rows work independently.

The suspended all-open realization uses $f$ adjustable limits by extending the set maps first and then suspending. Subdivide each edge once to obtain simplicial maps of finite complexes for the graded construction. Conversely, first homology over $\mathbb F_2$ of the suspended input is the reduced linear diagram. It already forces $f$ limits. This proves the full comparison.

## Relation to other results and checks

The inference from coordinate orders uses [Dushnik and Miller's dimension](https://doi.org/10.2307/2371374). Here the comparisons that have to fail are not prescribed in advance. Each bad row forces a choice among $r$ comparisons. The [earlier fork example](../spaces/axis_gap.md#why-every-two-axis-attempt-fails) detects a pair of disjoint images without a common reference solution. All our diagrams preserve a star. The [interval condition](../spaces/bare_diagrams.md#exact-worst-case-for-pointed-inputs) gives worst cases over all pointed diagrams on an order. Our question instead distinguishes individual diagrams on the same order. The distinction between a compatible choice and a linear combination also occurs in the study of [global sections and contextuality](https://arxiv.org/abs/1102.0264), with different observations.

For the physical interpretation the lower bounds need only the induced maps and composition of budget inclusions. The upper bound for sets follows from [graded mechanisms](../spaces/face_meters.md#one-adjustable-reading-per-grade-coordinate) with additional fixed tests. The [diagram cost theorem](../spaces/diagram_cost.md#exact-dimension-by-extension) realizes arbitrary added binary linear maps in first homology. One can also take the additive group of each binary vector space and the homomorphism given by each completed arrow. These are finite elementary abelian groups. Apply the [group diagram construction](../universal/loop_space.md#programming-changes-in-the-group) on the chosen rank vectors. First homology over $\mathbb F_2$ recovers those groups and maps naturally, since abelianization and reduction modulo two leave them unchanged. Ordinary $H_0$ with its basis of actual components would constrain those arrows. These costs exclude fixed controls and make no assertion about a particular preselected housing.

Run `python -B lab/test_arrow_puzzle.py` from the repository root. The [tests](../../lab/test_arrow_puzzle.py) enumerate the four-setting maps in sets and both linear conventions, propagate allowed endpoint images for every subset of lower links at lengths two through eight, and check the order intersections for every choice of failing rows with two through six starts and lengths two through five. They also check all cost pairs through six starts at selected lengths, verify both word substitutions on every required arrow, and test the relabelings after every possible single break in a row. A separate enumeration checks joint binary ranks and fiber sizes through four colors. The general bounds and suspension comparison are mathematical proofs. No Lean or physical verification is claimed.
