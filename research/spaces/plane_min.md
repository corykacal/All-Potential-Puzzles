# Six rows for any number of projective planes

The [nine-stage double plane](double_plane.md#a-nine-stage-physical-program) needs **exactly six additive rows** plus the horizontal travel limit. The answer stays six for any number $p\ge2$ of copies sharing the same triangle. At six rows the best uniform score margin has order $1/p$. The second experiment below asks what can change under fixed pair counts. Two independent four-triangle exchanges suffice to select four different cup product ranks without changing integral homology or any two-label timing.

## The six-row minimum

Use [weighted stages](stable_diagrams.md#a-weighted-construction) with $c=1/2$. Translate one fixed-orientation solid between fixed endpoints, allowing contact, pauses and reversals. A row admits a support when its total nonnegative weight is at most its cap. All rows must pass. The challenge concerns based loops of whole successful motions. Each plane contributes an involution. Determine whether a concatenation contracts, reversing to reset. Attaching along a closed triangle gives the free product of $p$ groups of order two, so the test is cancellation of adjacent identical letters. These minima count additive rows for the **specified faces**, allowing real weights. They exclude the fixed horizontal control.

Take all subfaces of the following ten triples, with no higher faces.

~~~
014 015 023 025 034 123 124 135 245 345
~~~

Keep $014$ common. Give each copy its own private $235$, using $678$ on the second. In local labels take $0\to1\to2\to0$ as the marked letter. The five edges $12,13,24,35,45$ meet every listed triangle evenly and this lap oddly. This binary cocycle certifies that the lap represents the nonidentity of the plane's group of order two. With two copies, for example, alternating the two letters any positive number of complete pairs never contracts.

For two copies these rows in label order $0,\ldots,8$ suffice, with the cap in parentheses.

~~~
432210400 (8)    140232040 (8)    312042004 (8)
004413621 (8)    102303051 (6)    013203105 (6)
~~~

The [trade solver](row_trades.md) found these integers. The [checker](../../lab/test_plane_min.py) tests all 512 supports and finds 174 pair conflicts among 29 minimal nonfaces without a linear program. A pair conflict means that the multiset sum of two nonfaces is also the sum of two legal faces. No row can reject both nonfaces since both legal sums fit.

### Why five fail

In one plane the ten missing triples are

| Kind | Triples |
|---|---|
| Two shared vertices | 012, 024, 013, 134, 045, 145 |
| One shared vertex | 234, 125, 035 |
| All private | 235 |

Each row rejects at most two of these triples. Indeed among any three there is a pair conflict. A small way to check this is to join two missing triples if their multiset sum has **no** decomposition into two legal triangles. The 15 resulting pairs are exactly the ones sharing two vertices and this graph has no triangle. The three entries with one shared vertex conflict pairwise.

Call a row anchored on a plane if it rejects one of the first six triples. In a putative five-row program, at least four rows are anchored on each plane. Otherwise the nine missing triples in the first two lines could have at most $3\cdot2+2\cdot1=8$ rejections.

A rejected anchor triple $abu$ with private vertex $u$ forces every rejected cross pair on this row to use $u$ on its side. Indeed for a different private $v$ on that side and $w$ on the other, one of $auv,buv$ is legal since $uv$ belongs to two triangles with different shared third vertices. Pair this with the other shared vertex and $w$ to certify a conflict against $abu,vw$.

In the $3\times3$ table of forbidden cross pairs a doubly anchored row therefore covers at most one cell. Any row covers at most a star of three, since two disjoint cross pairs decompose into two legal within-plane edges. If different rows lack anchors on opposite planes they cover a row and a column, at most five cells together, leaving only three doubly anchored rows. Otherwise four doubly anchored rows and at most one star cover at most seven cells. Neither covers all nine. Restricting to two copies gives the lower bound for every $p$.

The [Lean file](../../proofs/PlaneMinimum.lean) formalizes the nine-stage case. **Price.at_least_six** uses an associative commutative score addition with identity and a separation rule forbidding the same total for two accepted and two rejected scores. Ordinary additive caps satisfy this rule. **six_exact** uses the six explicit integer rows above. [PlaneRows.lean](../../proofs/PlaneRows.lean) proves that six is the minimum for every $p\ge2$, with the rows of the next section. The precision argument and the constructions after it are separate written proofs.

### Six suffice for all copies

Use shared labels $s=(0,1,4)$ and private labels $u=(2,3,5)$ locally in each copy. Subscripts below are cyclic modulo three. For each $i=0,1,2$ make these two rows.

* Charge two on $s_i$ and on every copy of $u_i$, one on the other shared vertices, and zero elsewhere. Set cap four.
* Set $B=4p$. Charge one on $s_{i+1}$ and zero on the other two shared vertices. In copy $h=0,\ldots,p-1$ put $d=2h+2$ and charge $B-d,d-1,d$ on $u_i,u_{i+1},u_{i+2}$ respectively. Set cap $B$.

The first rows reject the six anchor triples and admit the listed facets. The second rows each reject the all-private triple and $u_i u_{i+2}s_{i+1}$. Every legal triple fits. The two partners of the high charge $B-d$ can cost $d$ in total, and the two lighter private charges with a shared vertex cost at most $2d\le B$. Every four-set within a copy contains a missing triple, by direct inspection. Between copies $h<h'$, any private label in the earlier copy has a row charging $B-d$ while every later private charge in that row is at least $d+1$. This proves exactness.

### Precision with six rows

Bound each stage weight by one. For margin $\delta$, every legal support must lie at least $\delta$ under each cap and every nonface at least $\delta$ above some cap. Dividing the rows just constructed by their respective caps and adding half a normalized tick gives $\delta=1/(8p)$.

Conversely choose for each plane three **distinct** rows witnessing its three private labels through anchor triples with this margin. Such a matching exists by Hall's condition. Each private label has two anchor triples, and no row can witness more than two triples. Group planes by the three row indices chosen, giving at most twenty groups. Within each plane name its private vertices by their assigned row.

For any two planes in one group those three rows can reject only diagonal cross pairs in these names. The six off-diagonal cells form a six-cycle. Each of the three remaining rows can reject at most two of them, by the star bound. Hence each must witness two with margin. If the center of those two pairs lies on the first plane, its charge exceeds **every** private charge on the second by at least $2\delta$. For each charge to be compared choose a different one of the two endpoints on the second plane and use the legal pair with that endpoint.

Fix any one of the three remaining rows in each group. Its maximum private charges are pairwise $2\delta$ apart across the planes in that group. Thus $p\le20(1+1/(2\delta))$, giving the matching asymptotic order. This bounds normalized support precision in the six-row model.

## Two independent trades hide four different products

Use the [numbered gate experiment](face_trade.md#the-observations-and-the-sharp-threshold) with nine numbered switches plus G. Start with G alone and finish with all numbers on and G off. While G is on allow all singles and pairs, the triangles below and no larger sets. With G off allow every nonempty numbered set. Observe the joint slots of G and any two labels over shortest solutions. Each board has every pair in exactly two triples. This fixes the timing records by the [counting rule](face_trade_prior.md#the-design-problem-inside-the-timing-problem). The [space of monotone plays](face_path_space.md) has the homotopy type of the chosen triangle complex.

Keep the following sixteen triples. Add one line for X and one for Y. Each change exchanges four triples for four, a Pasch trade.

~~~
   012 018 023 034 045 056 067 078 134 146 157 158 248 268 368 467
X0 235 247 378 458
X1 237 245 358 478
Y0 127 136 256 357
Y1 126 137 257 356
~~~

Here is a counter challenge based on the [pinched gate](../gates/pinched_gate.md). A marking chooses edges with even parity on every triangle. Find the largest $r$ for which $r$ red markings and $r$ blue markings give the identity matrix of hit parities. For a red marking $R$ and a blue marking $B$, a triangle $abc$ with $a<b<c$ scores one hit when $ab\in R$ and $bc\in B$. Count hits modulo two. Erase the markings to reset.

| X | Y | Split links | Maximum $r$ |
|---:|---:|---:|---:|
| 0 | 0 | 1 | 4 |
| 0 | 1 | 0 | 5 |
| 1 | 0 | 4 | 1 |
| 1 | 1 | 2 | 3 |

These four answers exhaust the possibilities for nine-label simple twofold triple systems with connected triangle graph and nonorientable resolved surface. All four have **identical integral homology**, including $H_1=\mathbb Z^4\oplus\mathbb Z/2$ and $H_2=0$.

**Proof.** Join triangles sharing an edge. On each board the graph is connected. Every vertex link is a union of cycles on eight neighbors. Whenever a link has two components, split its vertex into two, one for each component. This gives a connected closed surface of Euler characteristic $-3+s$ where $s$ is the number split. Identification back to the board adds $s$ circles up to homotopy, by the interval argument in [the pinched example](../gates/pinched_gate.md#which-spaces-the-counters-detect). The surface is nonorientable in all four cases, so has crosscap number $5-s$, proving the homology formula.

The hit test evaluates the mod-two cup product on the sum of the triangles. It descends to cohomology, and the largest identity submatrix obtainable by choosing red and blue vectors independently is exactly the rank of that pairing. The surface pairing is nonsingular by [mod-two Poincaré duality](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=259). The extra circles contribute zero pairings. Hence the answer is $5-s$. The checker independently computes the pairing by binary elimination after clearing all edges incident to zero using vertex coboundaries.

Two further choices from X0 Y0 complete the connected list up to homotopy. Each alone produces an orientable surface after splitting, so even integral homology can change in a single trade.

| Remove | Add | Split links | Maximum $r$ |
|---|---|---:|---:|
| 134 158 235 248 | 135 148 234 258 | 3 | 2 |
| 134 157 378 458 | 137 145 348 578 | 1 | 4 |

### A small exhaustive check

At nine labels fix vertex zero's link to be consecutive cycles of lengths in the first column. Every board admits one of these forms after relabeling. Finish the residual pair counts by choosing one unfinished pair and branching over all sets of distinct available triples that supply its remaining demand. Remove triples touching any completed pair. Propagate signs across shared edges to decide orientability. The table counts **labeled completions of each specified link**. N and O mean nonorientable and orientable, with the split count appended. The last column collects disconnected triangle graphs.

| Link | N0 | N1 | N2 | N4 | O1 | O3 | Disconnected |
|---|---:|---:|---:|---:|---:|---:|---:|
| 8 | 32 | 128 | 224 | 80 | 16 | 80 | 8 |
| 3+5 | 0 | 60 | 180 | 120 | 0 | 90 | 33 |
| 4+4 | 0 | 0 | 128 | 256 | 16 | 128 | 24 |

This is an independent check of small cases with extensive precedent. The [Open University thesis, chapter 4](https://oro.open.ac.uk/61909/1/13837580.pdf#page=52) treats the thirteen simple systems of order nine up to isomorphism and studies the resulting surfaces. The experiment here puts all four nonorientable ranks on two independent switches under identical pair timing.

### Can any invariant separate a smaller pair?

No relabeling-invariant test can distinguish two such boards on fewer than nine numbered switches. A nontrivial system needs at least four labels. The triangle count $n(n-1)/3$ excludes five and eight. At four all triples occur. At six the link of zero must be a pentagon. Each of the remaining five triangles uses a rim edge because the pentagon has independence number two. Each rim edge needs exactly one more triangle, so the third label must be the unique one not adjacent to either rim endpoint.

At seven a split link is impossible by the [cross-pair count](../gates/pinched_gate.md#why-eight-numbers-in-the-uniform-degree-two-setting). The checker finds two completions of a fixed hexagonal link, interchanged by reflection. To see this directly number the neighbors cyclically modulo six. Six of the eight remaining triangles use a diameter, once each per occurrence of the three diameters. Each uses exactly one rim edge, exhausting those incidences. The last two triangles must be the alternating triples. For rim edge $i,i+1$ record bit zero for third vertex $i+3$ and one for $i+4$. The short diagonal $j,j+2$ needs exactly one further occurrence beyond the alternating triple, forcing bits $j-1$ and $j+2$ equal. With that period three, counting diameter $i,i+3$ forces bits $i$ and $i-1$ equal. The two constant choices are mirror images.

If the test can mention **specific numbered triples**, six numbers already suffice. Swap 2 and 4 in the six-vertex plane above. The timing statistics through pairs stay fixed. The triple 012 changes from forbidden to legal because 014 was legal. This distinguishes labeled instances of the same design. Thus the two sharp counts including G are seven for arbitrary labeled observations and ten for observations invariant under relabeling.

Run **python -B lab/test_plane_min.py** for both experiments. The tests cover the finite incidence and row calculations, board census, orientation and pairing ranks. The homotopy arguments and unbounded family are mathematical proofs. No fabrication or player trials are claimed.
