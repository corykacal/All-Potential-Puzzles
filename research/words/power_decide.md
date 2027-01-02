# Decidable based loops, universal free homotopy

**For one fixed housing the entire based word problem is decidable, yet free homotopy on a specified list of three-scan probes can encode any computably enumerable equivalence relation.** Even the entire public list freely generates. Its based equations are exactly the ones obtained by cancelling adjacent inverse letters.

Use the [nine-reading realization](../universal/group_axes.md) of a finite presentation. The moving point or fixed-orientation solid translates between fixed endpoints under projected travel caps. Contact, waits and reversals are allowed. Take the space of successful motions with the uniform topology. The objects being compared are loops **of solutions**. A based deformation keeps the designated solution fixed at the seam of the loop. A free deformation lets that solution vary. The physical start and end positions remain fixed in both cases.

Fix two marks $X,Y$. Query a positive unary length $t$ with three passes, using respectively $X,Y,(XY)^{-1}$. Denote the result by

$$
D(t)=X^tY^t(XY)^{-t}.
$$

A computable rule gives distinct public addresses $t_{e,i}$. If program $e$ enumerates an equivalence relation $E_e$ on natural numbers, then

$$
D(t_{e,i})\text{ and }D(t_{e,j})\text{ are freely homotopic}
\quad\Longleftrightarrow\quad i\ E_e\ j .
$$

This is the exact class of possible relations on computable lists in finitely presented hosts. Conjugacy is computably enumerable by listing conjugators and dovetailing proofs of the equality, and [free homotopy of loops is conjugacy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=47). What needs proof here is that the **entire ambient word problem** can simultaneously be decidable. The [earlier construction](power_relations.md#holding-or-releasing-the-base-motion) only used free reduction for the public list.

## A computable group with the desired conjugacies

Take the free group on letters $a_{e,i}$ and let a second free group on $c_s$ act by permuting its basis. At step $s$ of a fixed dovetailing of all programs, exchange $a_{e,i}$ and $a_{e,j}$ if that step reports the pair $(i,j)$ from program $e$. Use the identity if no valid report occurs. Schedule at most one report per step. Form the semidirect product $H$ of these two groups, with conjugation by $c_s$ implementing the indicated swap.

Equality in $H$ is decidable on this countable set of generators. For any mentioned $s$ it suffices to simulate the first $s$ steps, which determines a permutation and its inverse. Move the $c_s$ letters to the right and freely reduce the two parts. No test for future reports is needed.

The public elements $a_{e,i}$ form a free basis of the normal factor. They are conjugate exactly within orbits of the reported swaps. One direction uses products of the $c_s$. For the other, send the $c_s$ to zero and each public letter to the basis vector of its orbit in the free abelian group on the orbits. This homomorphism separates different orbits. It need not be computable. For every program the resulting relation is the equivalence closure of its reports.

## When does the power substitution preserve decidability?

Let $P\subseteq\mathbb N$ contain $0,1$ and have distinct positive differences. Assume membership is decidable and, given $d>0$, one can return the pair $t,u\in P$ with $t-u=d$ or report that none exists. Index generators $h_t$ of a group $H$ computably by the remaining entries. Set $h_0=h_1=1$. Recall the [power substitution](power_relations.md#the-substitution-theorem)

$$
G=\langle X,Y,Z,H\mid X^tY^tZ^t=h_t\text{ for }t\in P\rangle .
$$

**Lemma.** Under these hypotheses $G$ has decidable word problem if and only if $H$ does on the given generators.

One direction is immediate since $h_t\mapsto D(t)$ embeds $H$. For the other direction the challenge is the infinite list of possible faces. We show how to search for a filling without ever having to decide whether an arbitrary element of $H$ appears among the $h_t$.

**Addresses satisfying the hypotheses.** One simple choice is $\{0\}\cup\{3^j:j\ge0\}$. A difference between two powers uniquely reveals the lower exponent by divisibility by three, and after that division the result is $3^k-1>1$. A difference from zero instead leaves one. The larger term is at most $3d/2$.

The denser [computable infinite list](power_relations.md#one-infinite-list) works after a small deletion. Retain $0,1$. For each further candidate $t$ retain it if $t-u\ge t^{2/5}$ for the most recent retained $u$. Test this using integers. Up to $x$ at most $x^{2/5}$ terms are discarded since their positive gaps are all distinct even in the original list. Its counting exponent $\sqrt2-1$ exceeds $2/5$, so the new list still has $i$th term $i^{1+\sqrt2+o(1)}$. Every pair of retained terms at distance $d$ has larger term at most $d^{5/2}$. This supplies the finite search. Alternate public and auxiliary addresses using a computable pairing of $(e,i)$ for the public slots.

## A finite search for a filling

Use the [developed complex of groups](power_relations.md#a-midpoint-carrying-the-group). Keep each disk as **one** cell with circuit $A,B,C,M,A$. It is a unit equilateral triangle with $M$ marked halfway along $CA$. The radii used for the proof of developability do not appear in our edge paths. Every open edge and open cell has trivial stabilizer. The four vertex groups in order are the cyclic groups on $X,Y,Z$, and $H$. The four turns of face $t$ in positive order are

$$
X^t,\quad Y^t,\quad Z^t,\quad h_t^{-1}.
$$

The product is one. The reverse circuit reverses their order and inverts them. All boundary edge symbols of the base circuit are one in the tree presentation, including the fourth by face zero.

### How to record a path

Use a cyclic walk in the base circuit with one local group word at each turn. Its value is the product of the words in cyclic order, well defined up to conjugacy. To represent a group word, travel from $A$ along the tree to each letter's vertex and return, using that letter at its vertex and identities at the other turns. Combine successive labels at the same visit in their actual order. A walk without edges has just one local word, decidable by the corresponding local solver.

In the development, choose a lift of a directed edge of the walk. The lifts of each edge type are indexed by group elements because their stabilizer is trivial. An incoming edge with index $g$ and a turn labeled $b$ determine the outgoing edge of the indicated type with index $gb$. The common vertex is the coset of its local group containing both. For identity words this rule closes up consistently, including the turn back to the first edge. The corner labels above are exactly the index changes around a developed cell. Thus a turn of label one into the reverse edge is an actual backtrack.

### Moves in the search

The following are operations on the **recorded** walk. No development has to be built.

1. Remove any backtrack with identity turn. Multiply the two adjacent labels at its other end.
2. At $A,B,C$ try replacing two consecutive boundary edges by the complementary boundary of a single face or of two faces joined at a common edge through the turn. The displayed two-edge path must agree in edge types and middle label. The other side is traversed between the same endpoints. In each move include the endpoint corrections from the cell words.

More explicitly, a face word alternates vertex labels with edges. Form a two-face boundary by gluing along oppositely traversed copies of the common edge, multiplying the resulting adjacent vertex labels. For either size, rotate the boundary word to $U V$, with $U$ consisting of the two exposed edges and their middle label only. Replace $U$ by $V^{-1}$, merging neighboring labels. The relation $UV=1$ makes the replacement valid. It gives exactly the complementary lifted path when the face or faces are present, since the same label rule determines every next lifted edge. This convention includes endpoint labels in $V$ even when their values are nontrivial in $H$.

For a two-edge contour there is only one label at the other endpoint. Keep it once when removing a spur or inserting the complementary path, even though both ends of the replaced portion meet there. Doubling it could incorrectly erase an involution.

At a cyclic vertex, a single face switches boundary edge types with turn exponent $\pm t$. Two faces switch twice, giving an exponent $\pm(t-u)$ on a return to the original type. For this second move require distinct indices. Equal indices in the developed link would immediately retrace the same sector. Membership in $P$ and inversion of nonzero differences give a **finite, computable** set of choices, allowing both orientations. At $M$ only the backtrack rule is used. All matching and merging at $M$ use equality and multiplication in $H$.

Every move preserves triviality in $G$. Accept only upon reaching a single trivial local word. To make rejection decidable, for an initial walk of $n>0$ edges use a budget of $\lfloor n^2/3\rfloor$ cells, charging one or two cells for each move of type 2. Backtrack erasures cost nothing and decrease edge count by two. A one-face move preserves edge count and a two-face move adds two edges. Thus the whole search tree is finite.

### Why the search suffices

Suppose the group word is trivial. The closed developed walk bounds a reduced disc diagram by [Hruska, Theorem 4.6](https://msp.org/gt/2004/8-1/gt-v8-n1-p05-p.pdf#page=18). This is a finite contractible planar complex, possibly with cut vertices or spurs. Here the development is simply connected as a cell complex, and the cells are taken before the auxiliary subdivision. Each projects to the four distinct vertex types, so a cell boundary has no self-identification.

The diagram with its intrinsic piecewise Euclidean metric is CAT(0). Indeed reduction prevents adjacent sectors folding onto one another along an edge. Every interior link circuit therefore has length at least $2\pi$ by the developed link calculation. Boundary links are unions of intervals and points. To apply the metric link criterion one may subdivide each flat-sided face by its radii. They add no curvature. This is the argument of [Hruska, Proposition 4.7](https://msp.org/gt/2004/8-1/gt-v8-n1-p05-p.pdf#page=18).

**A smaller area budget.** Subdivide each face into four congruent equilateral triangles by joining the side midpoints of $ABC$. The midpoint on $CA$ is already $M$, so this agrees on shared edges. Ignore edges incident to no face for the count. Let $b$ be the number of small edges incident to exactly one triangle and $I$ the number incident to two. Each edge on the original contour contributes at most two exposed small edges, hence $b\le2n$.

Inside each small triangle join each pair of edge midpoints by a straight segment. At the midpoint of an interior small edge, four segment ends meet. Pair opposite ends to continue straight in the two incident triangles. This gives two transverse passages there. Every continued path is a local geodesic and hence a geodesic in the CAT(0) diagram. Consequently there are no closed paths or self-crossings, and a pair of paths cannot cross twice, by uniqueness of the geodesic between two points. Stop paths at all exposed edge midpoints, even if two ends coincide there.

There are two ends for each exposed edge and thus $b$ paths. Each interior small edge contributes one crossing, so $I\le\binom b2$. Counting incidences for the $F$ original cells gives

$$
12F=2I+b\le b^2\le4n^2.
$$

Thus even $\lfloor n^2/3\rfloor$ cells suffice, including for diagrams with spurs and cut vertices.

There is always a permitted move on a nontrivial diagram. Give each exterior corner angle $\pi$. Curvatures, computed as $2\pi$ minus total angle, sum to $2\pi$ by [combinatorial Gauss–Bonnet, Definition 4.8 and Theorem 4.10](https://msp.org/gt/2004/8-1/gt-v8-n1-p05-p.pdf#page=19). Interior vertices have nonpositive curvature. A cut vertex has at least two exterior corners, hence cannot contribute positively. A positive vertex is therefore either a spur tip or a vertex with a single exterior corner and incident face angle sum below $\pi$.

At $M$ even **one** sector has angle $\pi$. At the other three types each sector has angle $\pi/3$. Consequently every positive vertex other than a spur gives a fan of exactly one or two sectors at $A,B,C$, with the two outer edges consecutive on the contour. These are precisely the candidates searched above.

At a spur remove its last edge. At a one-sector vertex collapse the face along one exposed edge and prune the other edge incident to that vertex. For two sectors collapse each face along its own exposed edge, then prune the edge shared through that vertex. These elementary collapses preserve contractibility and give the complementary boundary walk with its new turns. Other shared edges can become spurs. There is no need to assume that the residual diagram has a simple boundary. It remains reduced because surviving cells were already adjacent wherever they share an edge. Continuing down to a point gives a branch within the original budget. The last local word is trivial because the initial word was trivial, every move preserved triviality and the local groups embed. This proves the lemma.

### Polynomial certificates for the powers of three

For $P=\{0,1,3,9,\ldots\}$ and the swap action above, the word problem of $G$ is in **NP** on ordinary uncompressed $X,Y$ words of length $L$. Use consecutive powers for alternating public and auxiliary slots, Cantor pairing for the public indices, and count the steps of one fixed dovetailing Turing machine. A certificate lists the chosen moves. The initial edge count is $O(L)$ and the budget and edge growth bound give $O(L^2)$ moves including backtrack erasures. Let $S$ be one plus the sum of absolute cyclic turn exponents. Initially $S=O(1+L)$ and backtracks cannot increase it. A turn of exponent $k$ selects at most two faces, both with indices at most $3|k|/2$. Each face contributes at most three cyclic labels of that magnitude, so one move gives $S'\le10S$. Thus every exponent has $O(1+L^2)$ bits and a face $3^j$ has $j=O(1+L^2)$. The verifier can check these powers and their differences by binary arithmetic. The full list of $H$ turns, kept as words, has $O(1+L^2)$ letters since each face adds at most one. Every auxiliary index $s$ is $O(1+L^2)$, so the first $s$ machine steps take polynomial time to replay and any reported indices have polynomial bit length. Applying the swaps and freely reducing therefore verifies each choice in polynomial time. This does not give a polynomial bound for the denser list or for the final finitely presented group.

## From the lemma to one finite housing

The two-generator group $G$ has decidable word problem by the lemma. In particular it is recursively presented, since one can list all its trivial words. Apply [Wagner, Theorem A, clauses 1, 2 and 5](https://arxiv.org/pdf/2404.00841#page=1) to embed $G$ as a malnormal subgroup of a finitely presented group $J$ with decidable word problem.

Malnormality of $H$ in $G$ from the midpoint construction, and of $G$ in $J$, means that a conjugator in $J$ between nonidentity elements of $H$ must belong to $G$ and then to $H$. Every public element has infinite order. The orbit test therefore still gives the exact answer in $J$, with no new conjugacies supplied by the ambient group. Fix words for the two elements $X,Y$ in the generators of $J$ once. All public probes are then computable. Realize this single finite presentation by the motion construction. The decidable ambient word problem applies to **all** finite words of the presentation's marked loops.

For example let a program report $(2j,2j+1)$ exactly if machine $j$ halts on empty input. Take the equivalence closure, which can itself be enumerated. Then the two designated loops always differ as based classes. They deform into one another with movable base motion precisely when the machine halts.

There cannot even be a total computable upper bound, in terms of the lengths of the two written probes, for the shortest word representing a conjugator when one exists. Such a bound would give a terminating finite search using the ambient word solver, deciding halting. This concerns the number of marked letters in the connecting loop. It gives no metric lower bound on every possible physical deformation.

### Several loops sharing a moving base motion

Take two finite ordered lists of public probes of the same length. Require a deformation of each entry to its counterpart, with **one common base motion at every time**. Such a deformation exists precisely when corresponding entries lie in the same orbit and the two lists have the same pattern of repetitions.

Indeed the track of the common base motion must conjugate all entries at once, preserving equality and inequality. Conversely those conditions give a finite partial bijection inside each orbit. Close its open chains to obtain a permutation with finite support. The reported swaps generate every such permutation, since a transposition between the ends of a finite path can be obtained by swapping along the path and back, omitting the last swap on the return. A product of $c_s$ therefore gives one conjugator for all the entries. Slide the base motion along its representative loop for all entries together, then use the individual based homotopies at the original base motion.

For [signed words on these probes](power_words.md), two noncommuting entries force a canonical position of the shared seam. The resulting compiler needs no orbit decisions to list every possible alignment condition.

## Scope and precedents

The split between decidable word problem and undecidable conjugacy is classical. Even universality for computably enumerable equivalence relations on a freely independent list follows by combining results of [Miller](https://www.jstor.org/stable/j.ctt1b7x83g). Here is the reduction to make the prior scope precise.

Take a finitely presented group $B$ whose word equality realizes a universal computably enumerable equivalence relation on a computable list $w_i$. See [Nies and Sorbi, Theorem 2.5 and Corollary 2.6](https://www.cs.auckland.ac.nz/~nies/papersnew/NiesSorbi_wordproblems.pdf#page=4). Put $K=B*F(g,t)$ using two fresh letters and $v_i=g^i w_i t g^{-i}$. In $K$ the $v_i,v_j$ are conjugate exactly when $w_i=w_j$ in $B$. Indeed one can discard the outside conjugations and use free-product cyclic normal forms on $w_i t,w_j t$, including the single-syllable case $t$.

In the Miller machine of $K$, the words $qv_i,qv_j$ are conjugate exactly when $v_i,v_j$ are conjugate in $K$, by [Miller's lemma as stated by Gillis, Lemma 1](https://arxiv.org/pdf/2401.08869#page=1). The machine is finitely presented and has decidable word problem by its [free-by-free description](https://arxiv.org/pdf/2401.08869#page=4). Inside its free base group we may kill $q$ and the original letters of $B$. The resulting $g^i t g^{-i}$ freely generate by free reduction, so the original list does too. Our additional constraint is to obtain the universal conjugacy test on three synchronized powers of the same two marks for every query.

The finite branching proof gives a decision algorithm before embedding, without a practical running-time guarantee. The final host uses an embedding theorem. The decision algorithm takes symbolic descriptions of marked loop classes. No numerical solver, manufactured housing or claim of historical priority is supplied.

## Formal scope

[OrbitConjugacy.lean](../../proofs/OrbitConjugacy.lean) checks how to realize endpoint transpositions along paths and extend finite lists using swaps. `orbit_iff` and `simultaneous` prove the single and joint criteria under the stated action and separation hypotheses. `Malnormal.compose` and `ambient` check transfer to an ambient group for distinct nonidentity marks. The proof assumes the conjugating swaps, a separating invariant and the embeddings. Constructing the groups, deciding their word problems, computing address sets and passing to physical motions remain mathematical arguments.
