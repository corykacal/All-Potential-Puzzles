# When hidden sliders must move during a pause

Turn on any nonempty subset of four sliders. Split the requirement “at least one on” into two three-way rules using a hidden slider $s$.

$$
(x_1\lor x_2\lor s)\ \land\ (\neg s\lor x_3\lor x_4).
$$

Start with 1 on. Turn 3 on, then turn 1 off. The first stroke forces $s=0$ throughout its interior. The second forces $s=1$. At the shared corner both positions and the whole stroke between them are legal. **The route survives, but the visible motion has to pause there.** This note gives an exact test for that obstruction and a sequence of elementary collapses certifying what survives the addition of hidden controls.

## The spaces being compared

Let $K$ be a finite simplicial complex on $n\ge1$ vertices. The legal visible settings are its nonempty faces. Write $x_i=1$ for inclusion of vertex $i$. Take the formula

$$
F=\left(\bigvee_{i=1}^n x_i\right)
\land\!
\bigwedge_{T\text{ minimal nonface of }K}
\left(\bigvee_{i\in T}\neg x_i\right).
$$

A minimal nonface is a forbidden set all of whose proper subsets are allowed. The list can be large. The result below assumes the list is given and claims no small representation for every $K$.

For any formula let its **cubical solution space** contain precisely those coordinate cubes in $[0,1]^n$ whose Boolean corners all satisfy the formula. A coordinate may be fixed to 0, fixed to 1 or free over $[0,1]$. A clause on distinct variables passes over a cube exactly when at least one of its literals is **pinned true** throughout. Otherwise the free variables in the clause can all be set to falsify their literals at one corner.

In the visible space $X=X(F)$, a cube $[A,B]$ has coordinates in $A$ fixed on, those outside $B$ fixed off, and the rest free. Its membership test is $\varnothing\ne A\subseteq B\in K$. The graph of its vertices and edges gives the [face puzzle](../spaces/face_lift.md). The full space $X$ is homeomorphic to the usual simplicial realization $|K|$. Every point has maximum coordinate 1 and support in $K$. Send $x$ to $x/\sum_i x_i$ and invert by $u\mapsto u/\max_i u_i$.

The complex $Y$ below includes the hidden sliders. Write $p:Y\to X$ for their deletion. Extra coordinates for physical selectors enter only in the final section.

## A common witness for every cube

For a clause of length $m\ge4$ group its ordered literals into $b=m-2$ blocks. The first and last contain two literals apiece, and each intervening block contains one. Let $D_j$ denote the OR in block $j$. Use fresh Boolean controls $s_1,\ldots,s_{b-1}$ with fixed boundary values $s_0=1$ and $s_b=0$. Replace the original clause by

$$
\bigwedge_{j=1}^b(\neg s_{j-1}\lor D_j\lor s_j),
$$

dropping the constant false terms. Each new clause uses three distinct variables. Keep three-literal clauses intact. Where a mechanism requires triples, pad a pair $D$ by requiring both $D\lor z$ and $D\lor\neg z$. Pad a unit clause with all four sign choices on two fresh controls. At a legal visible cube these padding coordinates give a free cube. Use independent fresh variables for each original clause.

For a visible cube $C$, call a block **available** when it contains a pinned true literal on $C$. For any available block $t$ set

$$
s_j=\begin{cases}
1 & j<t,\\
0 & j\ge t.
\end{cases}
$$

This single assignment works throughout $C$. Conversely a Boolean witness must drop from 1 to 0 somewhere along the chain, and each such drop requires an available block. Thus whole cubes project correctly. In particular every visible edge admits a **common witness** at its two endpoints.

### Exact fibers and motion cost

At a point of $X$, take $C$ to be the unique cube containing that point in its relative interior. Write $W_C$ for the set of hidden coordinates above that interior. Equivalently $W_C$ contains the hidden cubes whose product with $C$ is legal. It is closed and constant over the relative interior. At a boundary face more choices can become legal.

In each chain, delete the implication from $s_{j-1}$ to $s_j$ at every available block $j$. All remaining implications must hold. On Boolean values these say $s_{j-1}\le s_j$. In the cubical space they require $s_{j-1}=0$ or $s_j=1$. For instance two simultaneous half values fail that test.

The component touching the left boundary is all ones and the component touching the right boundary all zeros. Each free component of $r$ bits has the $r+1$ nondecreasing strings of zeros followed by ones. They form a path with $r$ edges. Two coordinates of the same component cannot be free together because some corner would violate monotonicity. Different free components move independently. Hence $W_C$ is a product of these paths and the padding cube. For $a$ padding bits its number of vertices is

$$2^a\prod_{\text{free components}}(r+1).$$

Between any two of its vertices the fewest hidden flips equal their Hamming distance. Move each boundary between zeros and ones monotonically to its target. Each differing bit has to change at least once.

Every visible edge walk lifts between **any specified legal endpoint witnesses**. Before each edge, move inside the current fiber to a witness common to the edge, take the edge, then adjust the last witness as needed. Deleting hidden-only steps in the reverse direction gives a visible walk. Thus the exact minimum number of visible flips is preserved when hidden steps are free. Route counts and total work need separate accounting. For example, on a legal edge $\{u,v\}$ of $K$, the walk $\{u\},\{u,v\},\{v\}$ costs exactly $|i-j|$ additional flips in the positive chain if $u,v$ lie in blocks $i,j$. Its singleton ends force the two displayed witnesses and the entire change fits at the pair. There can be costs in other chains as well.

## A collapse certificate for every visible subcomplex

**Claim.** For every cubical subcomplex $H\subseteq X$, let $Y_H=p^{-1}(H)$ and let $d$ count all added bits. The single complex $H\times[0,1]^d$ collapses by elementary cubical collapses onto $Y_H$ and also onto $H\times\{0\}^d$. In particular the actual projection $Y_H\to H$ is a simple homotopy equivalence. This holds for disconnected spaces too.

**One split.** Let a finite cubical complex $Z$ be covered by subcomplexes $L,R$. A new bit permits the left option at 0 and the right option at 1. Its space is

$$
Z'=(L\times\{0\})\ \cup\ ((L\cap R)\times[0,1])\ \cup\ (R\times\{1\}).
$$

For a clause split $A\lor B$ replaced by $(A\lor s)\land(\neg s\lor B)$ take $Z$ to include all the other requirements. Within $Z$ let $L$ consist of cubes passing $A$, and $R$ those passing $B$. The pinned-literal test gives the cover. More generally either option can be a whole system of tests as long as every old cube passes one entire option. Covering only the vertices is insufficient. The two endpoints alone do not cover an edge.

Start with $Z\times[0,1]$. Process cubes $C$ belonging to just one of $L,R$ in decreasing dimension. For a left-only $C$ remove the pair $C\times[0,1]$ and $C\times\{1\}$. For a right-only $C$ use the cap at 0. Each removed cap is a free face at that step. A strict coface of a left-only cube cannot belong to $R$ since $R$ is a subcomplex, so all larger competing cells have already gone. The right-only case follows by exchanging the names. Exactly $Z'$ remains.

**Iteration.** Build the chain by splitting off one block at a time. The current clause can contain the previous separator, which is a distinct variable. Restrict to $H$ on the original coordinates at every stage. Each split again covers the current space cube by cube. A padding step adds only a free cube. An elementary collapse persists after taking a product with another cube by pairing the two cells times each face of that cube in decreasing face dimension. Thus each successive collapse can be carried out with all future coordinates already present. This proves the first collapse. For the second, collapse free intervals one by one to 0. The map through the common expansion, including $Y_H$ and projecting onto the zero copy of $H$, is exactly $p$ after identifying that copy with $H$.

This proof supplies specific cell pairs. A collapse can move the visible coordinates, so its existence alone gives no rule for selecting hidden positions continuously over those coordinates.

## When can all pauses be avoided?

A continuous right inverse of $p$ on $H$ would assign hidden positions continuously to every visible point in $H$. It would lift every timed visible motion without changing its timing, using that assignment at the start.

**Section test for the chain construction.** Such a right inverse exists exactly when, at every vertex $v$ of $H$ and for every split clause, there is a block available on **every cube of $H$ containing $v$**. The same block must work on all those cubes. The particular pinned literal inside the block may vary. If the test fails, there is no continuous choice even on a neighborhood of that vertex.

*Necessity.* A continuous choice at $v$ must lie in every incident $W_C$ by approaching through the relative interior of $C$ and using closedness. In the intersection, an implication remains compulsory whenever even one incident cube requires it. If no block is available on every cube, the unbroken chain would require $1\le0$.

*Sufficiency.* For each cube $C$ of $H$ put

$$
U_C=\bigcap_{D\supseteq C,\ D\in H} W_D.
$$

This is another product of paths and a cube whenever it is nonempty, by the same union of compulsory implications. The vertex test makes every $U_v$ nonempty. If $v\in C$, then $U_v\subseteq U_C$, proving nonemptiness for all cubes. Choose at each vertex a value in $U_v$. Proceed in increasing dimension. The choices on the boundary of $C$ lie in $U_C$ since $U_E\subseteq U_C$ for each face $E$ of $C$. Extend over $C$ using a contraction of $U_C$ to a point, for instance by coning in the product of path coordinates. The extensions agree on shared faces and belong to $W_C$. This gives the continuous choice.

### Sharp criterion on the full face puzzle

With $n\ge4$ and the displayed block order, a section exists **exactly when every edge of $K$ lies inside $\{1,2\}$ or inside $\{n-1,n\}$**. For $n\le3$ the chain construction needs no separators and a section always exists.

Indeed if $u,v$ are adjacent in $K$ and lie in different positive blocks, the two incident cubes $[\{u\},\{u,v\}]$ and $[\{v\},\{u,v\}]$ force different witnesses. Their interiors impose distinct constant values on at least one separator. This gives a single timed walk with no continuous lift unless a pause is inserted. Conversely, under the stated edge condition every connected component stays within one positive block. Use its constant witness. Every minimal nonface is then a pair, since even a triple contains a missing pair. Any padding controls can stay fixed.

Thus if reordering the controls is permitted, for $n\ge4$ the test reduces to a matching of at most two edges plus isolated vertices. For the full simplex the first obstruction already appears at four controls, even though both cubical spaces are contractible.

## Checks, sources and hardware boundary

An independent finite check enumerated antichains of minimal nonfaces of size at least two, with all vertices present. For each cube it intersected the legal hidden Boolean assignments of all corners, checked nonemptiness, and used breadth-first search for every ordered witness pair in the resulting single-bit graph. It then intersected the witness sets over cubes incident to each vertex and compared this test with the two allowed endpoint pairs. All checks agreed. The five-vertex run omitted free padding coordinates. Block order was fixed.

| Labelled vertices | Complexes | Nonempty face settings | Visible cubes including vertices | Ordered witness pairs | Complexes admitting sections |
|---:|---:|---:|---:|---:|---:|
| 4 | 114 | 971 | 2,317 | 177,760 | 4 |
| 5 | 6,894 | 108,376 | 344,996 | 1,762,208 | 4 |

The face representation and homotopy universality via clause splitting are established results of [Schnider and Weber, SoCG 2024, Lemmas 13–16](https://doi.org/10.4230/LIPIcs.SoCG.2024.77). Their [full proof of Lemma 2.5](https://arxiv.org/pdf/2307.03446#page=9) describes the product of paths over a point. The graph lifting conditions are structural expressibility as used by [Gopalan, Kolaitis, Maneva and Papadimitriou](https://users.soe.ucsc.edu/~kolaitis/bio11/papers11/siamjc09.pdf#page=8), with the distinct-variable qualification discussed by [Schwerdtfeger, §3](https://arxiv.org/pdf/1312.4524#page=8). The explicit collapse order and the continuous-section test above specify what to check for this particular puzzle construction. No priority claim is needed.

For a physical implementation, the choice of selector matters.

- The ideal [triangular translating plates](../universal/triangle_selector.md) give a homotopy equivalence from the full motion space to $Y$. Composing it with $p$ and the normalization onto $|K|$ gives the prescribed homotopy type. This conclusion concerns the ideal guided geometry.
- In the [rotating Cam Bank](../puzzles/cam_bank.md#separate-result--what-happens-to-loops), if any legal setting makes all three entries of one shaft true, a full turn at that setting projects to a constant slider path. Its angle winds once, so the turn cannot contract. Three sliders accepting all nonempty subsets already give this example at 111. There are no separator bits to blame.
- [Crossed arms](../spaces/face_selector.md) can check a long list directly. Their handoff and loop tests concern a different physical space. Neither a visible edge count nor the existence of a continuous hidden-slider assignment specifies selector travel, clearances under manufacturing errors, or the number of hand motions.
