# Same pairwise fits, nineteen times as many shortest solutions

Put six labeled toggles in two groups of three. Begin with the first group on and finish with the other group on. Flip one toggle at a time. Never allow an empty selection.

* On the **open board** every nonempty selection works.
* On the **restricted board** a selection containing members of both groups can have at most two toggles on.

Every pair is compatible on both boards. Every pair of common start and finish states has the same shortest distance on both boards. Yet the six-move transfer between the two groups has **684 shortest solutions on the open board and 36 on the restricted board**. The factor of 19 is the largest possible on six toggles under the rules below. A test based on singleton transfers alone would miss the entire difference.

For a tabletop version use six counters and a keeper checking the rules after each individual toggle. [Exchange](../puzzles/exchange.md) implements these rules in a proposed guided mechanism with three clamp settings. The [capacity theorem](face_capacity.md) covers the case in which only a limited number of controls can be high at once. Invisible selector choices and alternate grip positions are outside the count, as in [Handoff](../departure/handoff.md).

## Face moves and their distances

Let K be a finite simplicial complex. Every subset of any allowed selection is a face. During play use only **nonempty** faces, one vertex insertion or deletion per move. The graph G has the same vertices as K and one edge per allowed pair. Different labeled face sequences count separately. Let $A,B$ be nonempty faces, $a=|A|$, $b=|B|$ and $\delta$ the minimum graph distance from a member of A to a member of B. If there is no such graph path there is no solution.

The exact shortest distance is

$$
D(A,B)=
\begin{cases}
|A\triangle B| & A\cap B\ne\varnothing,\\
a+b+2\delta-2 & A\cap B=\varnothing.
\end{cases}
$$

For intersecting faces keep their intersection. Removing everything else from A and then inserting what B still needs achieves the required number of changes. For disjoint faces shrink A to one endpoint of a shortest connecting graph path, follow it by adding each next vertex and dropping the previous one, then grow B. This costs the displayed amount.

**Lower bound for disjoint faces.** Follow each continuous period of presence of a vertex through a proposed solution. A vertex removed and reinserted has two separate periods. Exactly a periods start in the initial state and b end in the last state. If h periods are wholly internal, the length is $a+b+2h$.

Each period occupies an interval of state indices. There is a chain of overlapping intervals from the initial state to the final state because each pair of consecutive states shares a vertex. Choose a chain with the fewest intervals. Only its endpoints can touch the initial or final state. Overlap between two distinct periods gives an edge of G. Thus the chain traces a graph walk of at most $h+1$ edges, proving $\delta\le h+1$. Equality requires that **every internal period** occur on a shortest connecting path. In particular no such period can reuse a vertex, belong to A or B, or occur as an extra detour.

For singleton endpoints every shortest solution alternates between one vertex and the pair on the next edge. This gives exactly the graph geodesics, one lift each, at twice their distance. The singleton distance on the clique complex already follows from [Ito, Ono and Otachi, Lemma 1 with k equal to one](https://arxiv.org/pdf/1412.3976#page=6). The interval argument works also when some cliques of G are missing as faces. Only vertices and edges are needed to realize a singleton lift.

The [Lean proof](../../proofs/FaceLift.lean) formalizes the singleton structure in `FaceLift.geodesic_size` and `FaceLift.alternates`. The counts and the comparison between complexes below are handwritten arguments checked against finite enumeration.

## Counting the shortest solutions

### Intersecting faces or a direct edge

Suppose $A\cap B\ne\varnothing$ or $\delta=1$. Let $D=A\triangle B$ in this subsection. A shortest solution uses every toggle of D exactly once. A subset $F\subset D$ is forbidden as a prefix set if $A\triangle F$ is empty or absent from K. Neither endpoint is forbidden.

Take all strict chains of forbidden prefix sets $F_1\subsetneq\cdots\subsetneq F_t$, including the empty chain. Adjoin $F_0=\varnothing$ and $F_{t+1}=D$. The exact number is

$$
\sum_{\text{chains}}(-1)^t\prod_{i=0}^{t}(|F_{i+1}|-|F_i|)! .
$$

This is inclusion–exclusion on the permutations. Two incomparable prefix sets cannot occur in one permutation. For a chain the permutation has a fixed set of items in each block and arbitrary order within each block. The [checker](../../lab/test_face_census.py) evaluates the sum by subtracting permutations according to their last forbidden prefix.

For example, changing $\{1,2\}$ into $\{2,3\}$ costs two moves on a triangle graph. If the filled triangle is allowed, either order works. If only its edges are allowed, remove 1 first. The intersection guarantees a shortest solution but does not make all orders legal.

### Disjoint faces separated by at least two graph edges

For a vertex x outside A define

$$
L_A(x)=
\sum_{\substack{\varnothing\ne S\subseteq A\\S\cup\{x\}\in K}}
|S|!\,(a-|S|)! .
$$

Define $L_B(y)$ similarly. Take x among the outside neighbors of A and y among the outside neighbors of B. Let $g(x,y)$ count graph geodesics from x to y, including one empty walk when $x=y$. For finite $\delta\ge2$ the count is

$$
\sum_{\operatorname{dist}_G(x,y)=\delta-2} L_A(x)\,g(x,y)\,L_B(y).
$$

To see the factorization, take a shortest solution. Its internal periods form the interior of a shortest connecting path. No two nonconsecutive vertices of that path can coexist, since their edge would shorten it. No member of A can coexist with the second interior vertex, or with B if there is only one interior vertex. The analogous restriction holds at the far end. Consecutive interior periods therefore progress in path order, without a choice of overlap pattern. Equivalently, the shortest interval chain must reach farther right at each step, and the intervening singleton states are compulsory.

The first new vertex x enters with exactly some nonempty set S of A still active. Remove $A\setminus S$ in arbitrary order before that insertion and S in arbitrary order afterward, reaching the singleton x. Downward closure makes all these choices legal exactly when $S\cup\{x\}$ is a face. This accounts for $L_A(x)$. Apply the reverse argument at y. Between those singleton states every graph geodesic of the required length has one lift. Every shortest solution determines its x, y and interior route uniquely. Counting separately for every possible choice of an initial vertex *within* S would overcount.

For two disjoint pairs joined through a common middle vertex, keep only the edges or fill in both triangles containing the middle. Both transfers cost six. The sparse count is four and the filled count is sixteen.

## Sharp change in multiplicity at fixed graph

Fix the same n vertices, graph G and reachable endpoint faces A and B in two complexes. For $n\ge2$, the ratio of the larger shortest count to the smaller is at most

$$
\boxed{\binom n{\lfloor n/2\rfloor}-1}.
$$

This is attained for every n. The smallest admissible complex for this comparison contains all graph edges, all vertices, A, B and their subsets. Adding more faces cannot remove any shortest sequence because the distance stays fixed.

1. **Overlap.** Write $p=|A\setminus B|$, $q=|B\setminus A|$. The sparse complex gives exactly $p!q!$ orders. An intermediate selection mixing both exclusive sides would also contain the common part, requiring a mixed face of size at least three. At most $(p+q)!$ orders exist, giving ratio at most $\binom{p+q}{p}$. Here $p+q\le n-1$.
2. **Disjoint with a direct edge.** Group permutations by the last element of A to leave and the first element of B to arrive. They coexist and must be adjacent. For each such edge the sparse complex permits exactly $(a-1)!(b-1)!$ permutations. For fixed removal and insertion orders, the larger complex allows at most $\binom{a+b}a-1$ interleavings. Removing all of A before adding any B would empty the board.
3. **Farther apart.** If x has t neighbors in A, the sparse factor is $t(a-1)!$. For each removal order, inserting x with at least one A still present is possible only if the last member to leave is one of those t neighbors. There are at most a insertion slots. Thus $L_A(x)$ grows by at most a factor a. The same reasoning gives a factor b at the far end, bounding the ratio by $ab$.

All three bounds fit the claimed maximum. In case 1 the central coefficient at $n-1$ is at least one below the central coefficient at n by Pascal's identity. In case 3 the interleavings of a removals and b insertions include the all-removals-first word and the $ab$ distinct words obtained by exchanging one removal position with one insertion position in that word.

For equality take the complete graph and split the vertices into two disjoint groups A and B as evenly as possible. Use the sparse complex and the full simplex. Every interleaving in case 2 except the one emptying the board is now legal. The sparse count is $a!b!$ and the full count is $n!-a!b!$. At six vertices this gives the opening example.

## Exhaustive falsification test

The [standalone Python test](../../lab/test_face_census.py) uses no face compiler, third-party package or saved datasets. From the project root run the first command for a quick regression and the second for all six sizes.

~~~powershell
py -3 -B lab/test_face_census.py
py -3 -B lab/test_face_census.py --full
~~~

Every vertex must occur as a singleton. Isolated vertices are allowed. The census uses one representative per relabeling class and every unordered pair of nonempty faces **including equal endpoints** within each representative. The last two columns weight a class by its number of labeled complexes.

| Vertices | Classes | Labeled complexes | Endpoint pairs tested | Labeled pairs represented | Labeled pairs unreachable |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | 1 | 0 |
| 2 | 2 | 2 | 9 | 9 | 1 |
| 3 | 5 | 9 | 80 | 130 | 12 |
| 4 | 20 | 114 | 985 | 4,901 | 187 |
| 5 | 180 | 6,894 | 27,791 | 964,386 | 5,740 |
| 6 | 16,143 | 7,785,062 | 8,538,074 | 4,050,867,190 | 697,651 |

**Enumeration.** Start with singleton faces and every vertex permutation. At each cardinality a candidate face is eligible exactly when all its immediate subfaces are present. Choose any subset of eligible faces, once per orbit under permutations preserving the preceding levels. Continue with only the permutations that preserve this choice. Any isomorphism preserves each cardinality, so this produces one representative per class by induction. At a leaf, divide $n!$ by the surviving group order for its multiplicity. A second enumeration of all labeled four-vertex families checks both coverage and multiplicities directly.

**Comparison.** For each representative the reference search constructs the graph of all nonempty faces and runs breadth-first search from every face, adding counts from all equal-distance predecessors. A separate calculation uses G, the prefix formula and the two endpoint factors. The checker also compares each count with the predicted sparse minimum at that graph and the universal factor above. Across **8,566,940** directly tested pairs there were no mismatches. No continuous geometry, actuator reliability or human difficulty follows from these discrete counts.
