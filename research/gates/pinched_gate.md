# Pinched Gate · identical timing, different ways to cross

Two boards each have **86,400 shortest orders**. Pick any two numbered switches. Even the complete table of their positions together with the gate position agrees. The spaces of shortest monotone plays have the same integral homology. Yet one board admits a red-and-blue marking that the other cannot accept.

The two underlying spaces are known. The experiments here use a specific four-triangle exchange, an edge-marking game, and a second puzzle in which the player rearranges the board while preserving what an observer sees. The board and the physical scoring variants are proposals. No test on fabricated parts is claimed.

## Play the two boards

Use eight numbered switches and a gate G. Start with just G on. Finish with all eight numbers on and G off. Change one switch per move and never turn everything off. With G off any nonempty set of numbers is allowed. With G on use these permissions.

- Zero or one number is always allowed.
- Two numbers may be on unless they are **12, 34, 56 or 78**. Write 12 for the pair 1 and 2.
- Three numbers must form one of the sixteen triples in the selected board's table.
- Four or more numbers are forbidden.

| Table | Permitted triples |
|---|---|
| Both boards | 135 136 147 148 157 168 237 238 245 246 458 467 |
| Add for T | 257 268 358 367 |
| Add for P | 258 267 357 368 |

For a quick test raise 2 and 5 while G is on, then try 7. T accepts it and P blocks it. The timing comparison below concerns **separate histograms** collected uniformly over all shortest plays. A chosen three-number probe or correlated records from the same play reveal more.

The [gate construction](../spaces/face_gate.md#one-gate-for-any-finite-complex) implements the rules with a list of forbidden groups. Install a nonempty test and include G in each forbidden numbered group test. Block the four missing pairs, all omitted triples containing none of those pairs, and any four-number group with all its proper subsets permitted. The last precaution matters when changing boards later. The rule can also be checked by a keeper using sixteen triple cards.

### Why two labels cannot separate them

Write $L$ for the simplicial complex of allowed numbered subsets with G on. Its counts of vertices, edges and triangles are $(8,24,16)$. Every vertex has six neighbors and belongs to six triangles. Every allowed edge belongs to two triangles. These facts hold for both tables. On the six labels involved in the exchange, the old and new triples each cover exactly the same twelve pairs once. This is a **Pasch trade**.

Each board has $255+1+8+24+16=304$ positions. Nine flips are necessary and sufficient. In a shortest order the set $S$ raised before G is a nonempty face of $L$. Its members can occur in any order, then G, then the complement in any order. Thus the count is

$$
8\cdot1!7!+24\cdot2!6!+16\cdot3!5!=86\,400.
$$

Fix the gate slot, hence $s=|S|$. For two specified numbers, the counts of faces of size $s$ containing both, each individually and neither follow by incidence and subtraction. They agree for every labeled pair, including the four missing pairs. Fix two distinct numbered slots other than G. If $k$ of them are before G, each compatible face contributes $(s-k)!(6-s+k)!$ orders. This proves equality of the entire three-slot table. By contrast, demanding that precisely 257 precede G gives $3!5!=720$ plays on T and none on P.

## A marking challenge with twelve counters

Make a space for each of the 24 permitted pairs. Use up to six red and six blue counters. Each space can hold one of each color. On **every** permitted triple, count the marks on its three constituent pairs separately for each color. Each color must appear zero or twice. For a triple $i<j<k$, score one hit if $ij$ is red and $jk$ is blue. Win with an odd total.

T has the following solution.

| Color | Mark these pairs |
|---|---|
| Red | 24 26 28 38 45 58 |
| Blue | 24 25 27 37 46 67 |

Only 246 scores. On P even unlimited counters subject to one of each color per space cannot win.

### A small impossibility certificate

Calculate modulo two. Toggling one color on all edges incident to a vertex preserves the triangle condition and the hit parity. For example toggling red according to bits $f_i$ on vertices changes the hit sum by $\sum_{i<j<k}(f_i+f_j)B_{jk}$, summed over listed triangles, with $B$ the blue bits. On one triangle the summand equals $f_iB_{ij}+f_iB_{ik}+f_jB_{jk}$ by blue parity. Each edge contribution occurs twice. For toggling blue, sum the analogous edge terms $R_{ij}f_j$ over triangle boundaries.

By vertex toggles clear the spanning tree **13 14 15 16 17 18 23** in each color. These toggles are for the proof and can temporarily exceed the counter allowance. The two bits on 25 and 26 now determine every other edge. For a hand verification, infer the last unknown edge of each successive triangle.

| Board | Propagation order |
|---|---|
| T | 135 136 147 148 157 168 257 237 268 238 358 367 458 245 246 |
| P | 135 136 147 148 157 168 357 237 267 368 238 258 458 245 246 |

On T the two single-bit solutions are the rows of the winning table. On P they are **25 45 58** and **26 46 67**. Each also passes the remaining triangle. All normalized markings are sums of these two rows. On P, pairing either row with itself gives two hits, and pairing distinct rows gives zero. Bilinearity proves the impossibility. This is a finite way to play the degree-one [cup product](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=215) evaluated on the sum of all triangles.

## Which spaces the counters detect

In the [monotone path model](../spaces/face_path_space.md#the-slice-theorem) G decreases and the numbers increase, with pauses and simultaneous motion allowed. The endpoints use disjoint groups and the first group is a singleton. The equal-weight slice fixes half the weight at G and distributes the other half over a face of $L$. Thus the space of these plays is homotopy equivalent to $|L|$. This comparison concerns the **space of plays**. The whole configuration space instead has the homotopy type of the suspension of $|L|$.

To inspect a vertex, delete it from each incident triple. The resulting edges form its link. Each link is a disjoint union of cycles since every edge occurs twice. Join triangles across shared edges to obtain the dual graph. Both boards have connected dual graphs. One can check orientability directly using the following cyclic orders. Each shared edge occurs once in each direction.

~~~text
T   135 163 174 148 157 186 237 283 254 246 275 268 385 367 458 476
P   135 163 174 148 157 186 273 238 254 246 285 267 375 368 458 476
~~~

On T every link is a six-cycle. Euler characteristic $8-24+16=0$ identifies a torus. On P only two links split. At 5 they are the triangles on 137 and 248. At 6 they are the triangles on 138 and 247. Split each of these vertices into one vertex per link cycle. The dual graph and the edge and triangle counts stay unchanged. The resulting closed connected orientable surface has characteristic $10-24+16=2$, hence is a sphere.

P is obtained by identifying two disjoint pairs of points of this sphere. It has the homotopy type $S^2\vee S^1\vee S^1$. Indeed attach an interval for each identification, then contract each interval. Attaching the intervals to a connected sphere adds two independent circles up to homotopy. Both T and P therefore have integral homology $\mathbb Z,\mathbb Z^2,\mathbb Z$ in degrees zero through two and zero above. The cup products distinguish them. Suspension erases this particular contrast since suspending the torus splits off the same two 2-spheres and one 3-sphere as suspending P.

### Why eight numbers in the uniform degree-two setting

Restrict to pure two-dimensional simplicial complexes in which every edge belongs to exactly two distinct triangles and the vertex degrees are uniform. Seek a torus and a twice-pinched sphere as above. Euler characteristic zero gives $E=3V$ using $3F=2E$, so a simple graph needs at least seven vertices. At seven the graph must be complete. A singular vertex would have a link consisting of two three-cycles. This partitions the other six vertices into two groups of three. The six triangles at the chosen vertex never meet a cross pair. But the other eight triangles can cover at most sixteen cross-pair incidences, short of the required $2\cdot9=18$. No pinches are possible.

Eight works by the displayed pair. This minimality statement is confined to the stated uniform degree-two model. At eight every vertex has degree six, so the missing edges form a perfect matching. The result uses eight numbered controls plus the gate. It is a partial twofold triple system, with four pairs absent.

## Change the board without changing the timing

Keep the missing pairs fixed. Lay out the 32 possible triple cards, each using one number from three distinct pairs. Select the sixteen for T. A move trades four selected cards for four unselected ones, preserving two occurrences of every allowed pair. Require the selected cards to stay connected through shared edges. Check this by starting at one card and repeatedly adding cards that share a pair with a reached card.

**Goal.** Exchange the entire table for its complement among the 32 cards. This takes four moves and has **32 shortest solutions**. Allowing disconnected intermediate card sets raises that count to 96. In every setting the original two-label timing tables remain identical.

One solution keeps edge connectivity throughout.

| Move | Take out | Put in |
|---|---|---|
| 1 | 257 268 358 367 | 258 267 357 368 |
| 2 | 157 168 458 467 | 158 167 457 468 |
| 3 | 136 147 237 246 | 137 146 236 247 |
| 4 | 135 148 238 245 | 138 145 235 248 |

### A hand classification of all 76 tables

Regard the four missing pairs as groups with each number within its group labeled by a bit. A sheet consists of all triples omitting a specified group. Each sheet contains four selected triples. Indeed the sizes of any two sheets sum to eight by counting edges between the other two groups. The analogous equations at a fixed label give two appearances in each sheet using its group.

Thus the four selected three-bit words in a sheet are balanced in each bit. Each two-bit marginal has row and column sums two, so it either contains every pattern once or forces equality or inequality of those bits.

- A forced relation determines all four words, allowing the third bit freely. No other pair in that sheet is forced.
- Otherwise the third bit is a function of the first two that flips when either input flips. The words are exactly one parity class of the three bits.

A forced relation in one sheet has to be complemented in the other sheet containing the same two groups, to restore the required two uses per edge. Pair these two sheets. The paired sheets form a matching on four indices, and each unmatched sheet has its own free parity bit. Conversely every such choice works.

| Matching size | Choices | Geometry |
|---|---:|---|
| 2 | $3\cdot2^2=12$ | Torus |
| 1 | $6\cdot2^3=48$ | Twice-pinched sphere |
| 0 | $2^4=16$ | Two spheres meeting at four points |

For the first two rows it suffices to check a representative. The printed T and P have matching sizes two and one respectively. Any matching of a fixed size can be carried to any other by permuting groups. With two pairs, interchanging the two labels in an appropriate group reverses either relation independently. With one pair of sheets omitting groups $c,d$, the other two groups are $a,b$. To adjust the two unmatched parity bits independently, swap labels within $a$ or $b$ as needed. This may change the sign of the forced relation. Exchanging groups $c,d$ restores that sign if necessary while preserving both parity bits.

For no paired sheets, all parity vectors are equivalent to zero. If the four sheet parities are $p_i$, swap the two labels of group $i$ when $p_i+\sum_j p_j$ is odd. Every resulting sheet has even parity. The all-zero triples form a tetrahedron boundary. The rest consist of one zero and two ones. These remaining twelve triangles form a second sphere. They are the boundary of a tetrahedron on the four one-labels with each triangular face subdivided by the zero-label of the omitted group. The two spheres share exactly the four zero-labels. Their union has second homology of rank two, so edge connectivity here tests exactly whether the original integral homology has been preserved.

### Why the move graph is three rings of octahedra

A sheet changes by four removals when its parity flips. Changing from a parity class to a forced relation takes two removals. So does changing the two groups of a forced relation. Reversing a relation on the same two groups takes four. These counts follow by intersecting the two sets of four words.

Consequently a four-card move can only flip one unmatched parity or insert or delete one matching edge, choosing the new signs freely. Changing partner without one of these operations changes at least three sheets, and reversing a matched sign would reverse it on both sheets. All admissible moves are Pasch trades. For example, inserting a matching edge changes two sheets. Within either one, the removed and added words have the same fixed third bit and opposite relations on the other two bits. The two sheets use opposite relations. This gives the four-for-four exchange on six labels.

When edge connectivity is mandatory the empty matching is forbidden. A single matching edge extends to just one perfect matching. Its three possible underlying perfect matchings therefore give separate components.

Fix one perfect matching. Its two independent signs give the four torus vertices of a square. Drop one matching edge. Its four possible replacement parity pairs give four intermediate boards, each adjacent to the two tori differing in the dropped sign. Flipping one of the new parity bits links those four boards in a cycle. Each side of the square has thus become the graph of an octahedron with the two tori as opposite tips. Each component has $4+4\cdot4=20$ boards.

Complementing T reverses both its signs. There are two choices of which sign to reverse first and four choices of intermediate board on each side, giving $2\cdot4^2=32$ shortest routes. Four moves are necessary since all sixteen original cards must leave. If edge connectivity is waived, the sixteen empty matchings form a four-dimensional cube connecting the components. A new shortest route must drop both edges and then restore both. The drop and restoration orders are independent, and each drop chooses two parity bits. This adds $2\cdot2\cdot4^2=64$ routes.

## Relation to published work

[Datta and Nilakantan, *Two-dimensional weak pseudomanifolds on eight vertices*](https://doi.org/10.1007/BF02829752) already classify these spaces. Their $T_2$ is the degree-six torus by Lemma 4.6, and $P_{36}$ is the degree-six twice-pinched sphere in their §2 list. Their classification is up to relabeling. The count above keeps all labels and the specified missing pairs fixed.

[Bennett et al., *Small surface trades in triangular embeddings*](https://doi.org/10.1016/j.disc.2006.04.027) study trades in partial twofold triple systems, including the obstruction that a trade can produce a pseudosurface. Here a trade producing precisely that obstruction is a legal move. For background on the interpretation of two face colors as two systems of triples, see [Grannell, Griggs and Knor](https://doi.org/10.1017/S0017089504001922). They discuss complete and complete tripartite graphs. Our underlying graph is complete four-partite with two vertices per part. T gives a biembedding of two partial Steiner triple systems. One color is **135 147 168 238 246 257 367 458**, the other its complement in T. Each color covers every present pair once. P cannot be colored that way, since a three-cycle in a vertex link would require alternating two face colors around an odd cycle.

The investigation here concerns the matched puzzle observations, the marking test and the constrained rearrangement graph. It does not establish priority for any classification, incidence design or trade.

## Reproduce the checks

Run `python -B -m unittest lab.test_pinched_gate` from the repository root. The standard-library tests choose a pair still short of its two occurrences and branch over all admissible completions of that pair. This search does not assume the sheet classification. It finds 120 labeled tables on the complete seven-vertex graph, all tori, and the 76 tables above on the specified eight-vertex graph. The checks compute link components, dual connectivity and orientations, solve the marking equations, compare every labeled pair's slot histogram, and count shortest exchanges by breadth-first search. They use no stored search output.
