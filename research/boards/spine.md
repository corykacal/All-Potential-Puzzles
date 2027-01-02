# The minimum number of stations for a reversible implementation

A solution that goes through A then B and another that goes through B then A force a design choice. On a board where every affordable finish must follow the intended directions, putting both solutions through the same pair of physical stations is impossible. **One of the stations must occur twice even if no player ever needs to visit it twice.**

This note gives an exact minimum, a construction that attains it, and an algorithm that finds the minimum without expanding the solution list. It concerns a particular physical interface. A ratchet, a stateful gate, an external judge who rejects backward moves, or a change in the meaning of a station changes the question.

## A puzzle to try on paper

Put a counter at S. You have eleven points. Move either way along a row, paying its price. Reach T before running out of points. Find all four ways. The subscripts distinguish two locations with the same role.

| Endpoints | Cost | Endpoints | Cost |
|---|---:|---|---:|
| S and A₁ | 3 | S and B | 5 |
| A₁ and B | 3 | A₁ and T | 7 |
| B and A₂ | 3 | B and T | 5 |
| A₂ and T | 3 | | |

The intended rule in the source puzzle was quite different. Start at S, visit A or B, optionally go to the other one, then finish at T. Formally there are six directed edges S→A, S→B, A→B, B→A, A→T and B→T, each costing one with budget three. There are four answers. Their station words are SAT, SBT, SABT and SBAT. The first two cost ten on the board and the last two cost eleven. The common list S A B A T accommodates them all. No list of length four does. The table therefore has the minimum number of stations in the following model.

## What counts as an implementation

* The source is a finite directed multigraph. Parallel arcs have distinct IDs. Its distinct endpoints are $s,t$. Nonnegative integer weights sum along a walk. Stop on the first hit of $t$. Retain the edge records with sum at most $B$, a nonnegative integer. Assume this family is finite and nonempty.
* The board has a designated start and finish. Each station bears one fixed source label. The endpoints bear $s,t$. A reversible row has a designated forward direction, an original arc ID with matching endpoint labels, and one positive integer price paid identically in either direction. A player arriving at a station can choose any incident row. All state that can change these choices must be counted. Motion inside a station has already been identified as quiet.
* The designer chooses a single cap $C$. Submit a walk when it first reaches the physical finish at total price at most $C$. Every submission must traverse only forward rows. Reading arc IDs must give a bijection between submissions and the successful source records. In particular, an extra cheap encoding of a correct answer counts as a failure. No other test may disqualify a submitted walk.

The resource is the number of stations. It need not track volume, row count, price range, or manufacturability. The designer's freedom to choose $C$ matters, as shown by the [fixed-cap counterexample](spine_bounds.md).

## Minimum station theorem

Let $W$ consist of the station words of successful source records, including both endpoints. A **spine** is a list of labels containing each member of $W$ as a subsequence, possibly with gaps. The minimum number of physical stations equals the length of a shortest common supersequence of $W$.

### Necessity

Discard rows and stations used by no submission. There are no forward departures from the physical finish in the remaining board. Every surviving station has a directed route from the start and a directed continuation to the finish. Define $D(x)$ and $F(x)$ as their respective minimum physical prices, using only the retained forward arcs.

Consider a retained row $u\to v$ of price $c$ with $v$ different from the finish. Because it occurs in a submission,

$$D(u)+c+F(v)\le C.$$

A cheapest arrival at $v$, the same row traversed backward, and a cheapest departure from $u$ form a walk with its first hit at the finish. The arrival cannot pass through the finish because that station has no forward departure. The interface allows the concatenation even if it repeats stations. Exactness requires

$$D(v)+c+F(u)>C.$$

Subtract to obtain $D(u)-F(u)<D(v)-F(v)$. Sort the nonterminal stations by this potential, breaking ties arbitrarily. Put the finish last. Every retained row goes strictly forward in the list. Consequently every submission reads a subsequence of its labels. Surjectivity gives a spine, even if two original arc records spell the same station word. This bound does not need uniqueness.

### Sufficiency

Choose a shortest spine $a_0,\ldots,a_{L-1}$. It starts with $s$ and ends with $t$. Every terminal letter can be matched at the last $t$ and none is needed internally, so there is only one $t$. There may be later copies of $s$.

Make one station per position. For each position $i$ and each original outgoing arc $e$ to label $v$, put a row to the earliest $j>i$ carrying $v$, if any. Keep the arc ID. For a prescribed successful source record the next location is now forced. Matching as early as possible always works, because at each step the chosen position is no later than the corresponding position in any embedding. Induction gives a unique directed lift. Parallel arcs retain distinct rows even when their endpoints coincide.

There might still be spurious expensive directed walks or backward traversals. Set

$$K=\lfloor B/2\rfloor+1,\qquad c(i,j,e)=K(j-i)+w(e),\qquad C=K(L-1)+B.$$

Charge this price both ways. On any walk from position zero to the finish, subtract the fixed offset $K(L-1)$. Signed displacements telescope. The residual is

$$\sum_{\text{all crossings}} w(e)+2K\sum_{\text{backward crossings}}(j-i).$$

One backward crossing already exceeds $B$. A purely forward walk qualifies precisely when its projected cost is at most $B$. It projects to a first-hit walk because $t$ occurs only last. Thus every submission is intended, and each intended record has exactly one submission. This proves the minimum. ∎

## Search directly on the graph

The [compiler](../../lab/spine.py) uses neither a solution list nor a list of all subsequences. First delete arcs leaving $t$. Write $d(v)$ for the cheapest source arrival and $f(v)$ for the cheapest continuation. Keep only arcs satisfying $d(u)+w(e)+f(v)\le B$. If $d(t)>B$, the compiler reports an empty family. A cycle of free arcs among the retained arcs can be repeated arbitrarily often before finishing. Conversely, with nonnegative integer prices, a sufficiently long affordable walk repeats a pair of station and accumulated cost. That repetition gives a free cycle. The compiler rejects precisely this infinite case after the empty-family check. A finite board with positive prices and finite cap could not realize it.

For each partial tape, greedily scan every successful station word against it in thought. Group its unfinished words by their **next required label**. In group $v$, store only $x(v)$, the minimum cost of the source prefix through that occurrence of $v$, including its incoming arc even though its station letter is still waiting. Use $B+1$ for an empty group. Initially only $x(s)=0$ is finite.

To append letter $u$ use the following update.

1. Save $p=x(u)$. If the group is empty the letter is useless. Otherwise clear that group.
2. For each retained arc $e:u\to v$ with $p+w(e)+f(v)\le B$, assign $x(v)\gets\min(x(v),p+w(e))$. Read $p$ from the saved value even for a self-loop.
3. Leave all other groups unchanged. Consuming $t$ introduces no successors.

**Why a single number per label suffices.** The prefix witnessing $p$ can be followed by every suffix affordable after a more expensive prefix in the same group. Replacing the suffix leaves the greedy scan stuck at exactly the same waiting occurrence of $u$ until the new letter is consumed. The continuation distance test is necessary and sufficient for an extension after the proposed edge. These facts prove the minimum-cost invariant by induction. They would fail for path-dependent rules such as a prohibition on reusing a row unless the extra history were part of the source state.

All groups are empty exactly when the whole family embeds. Breadth-first search with one edge per appended letter therefore returns a shortest tape. At most $(B+2)^n$ vectors exist for $n$ labels. This is a worst-case bound, not a scalability claim. Hitting the default 100,000-vector limit reports an unresolved search. No approximation is substituted.

## Reproduce and challenge the claim

Run from the root with standard-library Python.

~~~console
python -B lab/spine.py
python -B -m unittest lab.test_spine
~~~

For another instance pass a JSON path. The two-order input is

~~~json
{"vertices":4,"start":0,"goal":3,"budget":3,
 "edges":[[0,1,1],[0,2,1],[1,2,1],[2,1,1],[1,3,1],[2,3,1]]}
~~~

The result uses 13 search vectors, five stations, seven rows, offset eight and cap eleven. Source arc IDs and station positions start at zero. The [tests](../../lab/test_spine.py) compare small weighted cases with direct word optimization and an independent two-way walk enumerator. The latter checks the multiset of signed arc records and residual costs. It prunes by undirected distance only. See the separate census for agreement over small directed graphs and [interval bounds](spine_bounds.md) for another optimization formulation.

## What has been checked

The [potential proof](../../proofs/Prices.lean) establishes the pricing argument with its stated endpoint conventions. [Greedy.common](../../proofs/Greedy.lean) proves the embedding criterion and the earliest-choice guarantee for an arbitrary family of words. [StationBound.lower_bound](../../proofs/StationBound.lean) derives the first-hit lower bound from coverage and the exclusion of affordable reversals. [StationTheorem.minimum](../../proofs/StationTheorem.lean) proves the minimum station theorem in both directions with the prices above, and that the first board on this page has the fewest stations. [SpineSearch.fewest](../../proofs/SpineSearch.lean) proves that the compressed search finds this minimum. The Python compiler has finite tests. See the [independent census](spine_census.md) for the graph populations and [the prior-art comparison](spine_prior.md) for the earlier scheduling problems. A [channel representation](../universal/realization.md) still needs an independent motion and scoring audit for any particular build.

The word problem is classical. See [Räihä and Ukkonen on shortest common supersequence](https://www.cs.umd.edu/~gasarch/TOPICS/floodit/SubsequenceA2.pdf) and [Bille, Gørtz and Skjoldjensen on subsequence automata](https://www.sciencedirect.com/science/article/pii/S1570866717300370). The claim to investigate here is the exact physical cost interpretation together with the budget-prefix computation. General word-problem hardness alone does not classify these graph-generated instances. No priority claim is assumed.
