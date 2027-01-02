# How many copies of a station does a puzzle need?

A player can finish every legal route without revisiting a station and still need a board with **arbitrarily many times** as many stations as the source graph. The obstruction is the order in which different solutions visit the same labels. This note gives a small exact example, a search that works without listing solutions, and a family approaching the largest possible multiplicative gap.

These are handwritten arguments with small independent computational checks. They extend the model in [Reversible prices](../universal/prices.md) and concern the discrete board. Width, assembly, price readability and the physical fidelity of a ball in a channel require [separate checks](../universal/realization.md).

## Scope of the station count

Take a finite directed multigraph with distinct start $s$ and goal $t$, nonnegative integer edge weights and source budget $B$. Stop at the first hit of $t$. Assume the successful edge words form a finite, nonempty set. Delete the outgoing edges of $t$ and trim to successful edges. Finiteness excludes a reachable zero-cost cycle on these trimmed routes.

Each physical station has one source label. Each physical row projects to one directed source edge with the corresponding endpoints. Copies and parallel rows are allowed. A traversal costs the same positive integer in either direction. The designer chooses one cap before play. Every qualifying finish must be forward, and projection must give a bijection onto the successful source edge words.

A **spine** is a list of labels containing all successful vertex sequences as subsequences, with both endpoints included. The minimum physical station count is the shortest spine length.

- For the lower bound, trim the physical rows to successful plays. The difference of the cheapest directed arrival and departure prices strictly increases along each surviving row between nonterminal stations. A failure would admit a single reversal between two directed walks. Put the terminal last. Any topological listing of the live stations gives a spine. The [formal rank argument](../../proofs/Prices.lean) uses the endpoint convention, so excluding terminal rows from the reversal test matters here.
- For the upper bound, a shortest spine begins at $s$ and has a single $t$ at its end. From occurrence $i$ of $u$ give each source edge $u\to v$ a row to the first $v$ strictly after $i$, if present. Greedy matching succeeds whenever any embedding exists. Row identity preserves parallel edges. An edge word now has at most one forward encoding. Apply the [potential prices](../universal/prices.md) in spine order. The cap eliminates all reversals and all over-budget forward words, including unintended recombinations.

**Why the cap must be a design choice.** Take the union of the following three unit-weight routes, including every recombination of their edges, at $B=3$.

    s u v t
    s v w t
    s x u t

The source is a DAG. The spine $s,x,u,v,w,t$ uses the minimum six stations. If an external rule fixes the physical cap at 3, each three-row route forces all its rows to cost 1. With one station per label this makes $s\to v\leftarrow u\to t$ affordable, using the middle row backwards. Thus six stations cannot suffice under that rule. A larger tree of distinct prefixes does work at cap 3. Share only the terminal, charge each nonterminal edge 1 and set every terminal row to exhaust the remaining allowance on its prefix. A detour before first hit then overspends.

## An exact search on budget thresholds

Let $d(v)$ be the minimum source cost from $s$ and $f(v)$ the minimum to $t$. Keep the integer interval

$$
I_v=[d(v),B-f(v)].
$$

Every directed prefix ending at $v$ within its upper limit extends to a solution by appending a cheapest suffix. For a candidate spine prefix $W$, let $h_v$ be the greatest integer in $I_v$ such that **all** source prefixes ending at $v$ of cost at most that integer occur as subsequences of $W$. Use $d(v)-1$ if none qualifies. Prefixes include the starting vertex even when they have no edges.

Initially $h_v=d(v)-1$. On appending one letter $v$, only its own threshold changes, according to

$$
h'_v=\min\left(B-f(v),\ \min_{e:u\to v}\{h_u+w(e)\}\right).
$$

Use the old vector even for a self-loop, with an empty minimum equal to infinity. A completed spine has $h_t=B$.

**Proof.** To embed every prefix ending with $e$ at budget $j$, the old word must already contain every predecessor prefix of cost at most $j-w(e)$. Necessity follows by removing the final $v$ from each embedding, even if the embedding ended earlier. Sufficiency follows by using the appended $v$. A predecessor bound below $d(u)$ has no requirements. It cannot exceed $B-f(u)$ because $f(u)\le w(e)+f(v)$. The empty-edge prefix at $s$ is handled by the appended $s$ itself. A newly appended letter cannot help a word ending in another letter. ∎

Breadth-first search on threshold vectors finds the optimum. Skip unchanged moves. A componentwise larger vector reached at no greater cost dominates a smaller one by monotonicity. The state bound is $\prod_v(B-f(v)-d(v)+2)$, which can be large for binary-encoded budgets. Prefix thresholds can jump across many costs at once.

### The same optimum by contracting levels

For each vertex arrange its levels $(v,j)$, $j\in I_v$, in a chain of increasing $j$. For every edge $e:u\to v$, add the strict precedence

$$
(u,j-w(e))\longrightarrow(v,j)
$$

whenever both levels exist. Partition each chain into contiguous blocks. Contract each block, keeping the chain order between consecutive blocks and every strict precedence. A strict precedence inside one block is a forbidden self-loop.

**The shortest spine length equals the fewest blocks with an acyclic contracted graph.**

In a complete spine assign $(v,j)$ the first prefix length at which $h_v\ge j$. That position carries the letter $v$. Equal positions form contiguous blocks on one chain. The update rule enforces every strict precedence and remaining chain order. Conversely read the block labels in topological order. For any successful walk, its vertices paired with the actual accumulated costs lie in their intervals. Consecutive pairs satisfy strict precedence, even when the source edge is a loop. Their blocks exhibit the required subsequence. ∎

This also relates the amount of copying to the price of a specific label. With arbitrary positive station costs depending only on the label, minimize the sum of block costs in the same formulation. The proof uses the same two maps.

### A lower bound from separate intervals

Choose a subinterval $[a_v,b_v]\subseteq I_v$ at each selected vertex. On these vertices keep the arcs satisfying $a_u+w(e)\le b_v$. Let $\tau$ be the smallest number of vertices whose removal makes this auxiliary graph acyclic, its directed feedback vertex number.

Every feasible partition needs **at least $\tau$ cuts** internal to the chosen intervals. Indeed an uncut vertex has one block for its whole selected interval. For a retained arc, the level $a_u+w(e)$ belongs to $I_v$ because $d(v)\le d(u)+w(e)$. Its block precedes or equals the block containing $b_v$. The strict precedence from $(u,a_u)$ therefore orders the blocks at any two uncut endpoints, ruling out a directed cycle among them. The vertices cut inside their intervals must meet every cycle.

Start with one station per live label. Add the lower bounds for any collection of interval tests that share no candidate cut on any chain. Fractional weights also work if their sum over tests containing each candidate cut is at most one. This is useful on heterogeneous weighted graphs. Different tests can overlap at a level while using distinct gaps between consecutive levels.

## Exact examples with one common budget

Take any directed graph $D$ on $q$ internal vertices. Add $s\to v$ and $v\to t$ for every $v$, with no other terminal edges. Give all edges unit weight and set $B=k+1$ for $k\ge1$. Successful internal words are exactly the directed walks in $D$ on one to $k$ vertices. Let $L(D,k)$ be the minimum number of **internal** stations. Add 2 for the full board.

All internal intervals are $[1,k]$. Apply the preceding cut test separately to every $[j,j+1]$. Each test sees the whole graph $D$. Thus

$$
q+(k-1)\tau(D)\ \le\ L(D,k)\ \le\ kq.
$$

The upper bound concatenates $k$ arbitrary listings of all vertices. The lower bound means that every extra allowed step can force a fresh set of copies even when no single route visits any vertex twice.

**Two internal visits.** At $k=2$ the lower bound is exact. For a minimum feedback vertex set $F$, list $F$, then a topological order of $D-F$, then $F$ again. Every allowed ordered pair occurs. This is the classical length-two supersequence connection to feedback vertex sets, discussed in [Timkovsky's work on supersequences](https://doi.org/10.1007/978-3-540-89097-3_25). For an undirected graph replace every edge by both orientations. Its vertex covers are exactly the feedback vertex sets. Hence minimizing stations is NP-hard even at source budget 3 with all weights 1, no loops and at most one visit to each label on any solution.

**Complete loopless graph with both directions.** For $q\ge2$,

$$
L(D,k)=q+(k-1)(q-1).
$$

The feedback vertex number is $q-1$. Repeat a fixed cyclic listing. A greedy match takes at most $q$ positions for the initial letter and at most $q-1$ more for each new letter because neighbors differ. This also proves the largest possible $L$ among all loopless graphs on $q$ internal vertices. The sum of per-label visit maxima is only $q\lceil k/2\rceil$. Each label can alternate with one partner. At $k=2$ even $q=2$ forces an extra station, witnessed by the two orders $ab$ and $ba$.

**Complete bipartite graph with both directions.** Let the two nonempty parts have sizes $a\le b$, and let $A,B'$ denote arbitrary listings of their vertices. Write $q=a+b$. Then

$$
L(D,2h)=hq+a,\qquad L(D,2h+1)=(h+1)q.
$$

For odd length each vertex needs $h+1$ copies by alternating with a neighbor. The listing $(AB')^{h+1}$ suffices. For even length each vertex needs at least $h$ copies. Two neighbors each appearing just $h$ times cannot support both alternating orders of length $2h$. The letters receiving extras therefore form a vertex cover of size at least $a$, witnessed by $a$ disjoint edges. The word $(AB')^h A$ attains the bound. In both constructions align the first letter to a block in its own part, then use successive blocks.

A five-vertex source already separates three estimates. Take the internal star with center $a$ and leaves $b,c$, in both directions, and $k=4$. The maximum-visit sum and the separate interval bound both predict at least 6 internal stations. The exact minimum is 7, attained by $abcabca$. The full board has 9 stations. Solving each interval independently misses the compatibility of consecutive choices.

## Arbitrarily large gaps even without a repeated visit

Write $M$ for the sum over internal labels of their maximum visit counts across successful walks. Fix $k\ge2$. Over the above unit-weight sources with $M=q$, the supremum of $L/M$ is **exactly $k$**. Moreover there are examples with $k$ growing logarithmically in $q$ and $L/M=\Omega(\log q)$. The same supremum and growth hold including the two endpoints in both counts.

The upper bound follows from $L\le kq$. For the lower bound it suffices to construct directed graphs with no cycle shorter than $k$ and with every induced acyclic subset small. A repeated vertex on a walk of at most $k$ vertices would give a closed subwalk of length at most $k-1$, hence a forbidden cycle. The acyclic subset bound forces large $\tau(D)$.

**Existence proof.** Fix $0<\delta<1/4$ and a constant $d>3\log(3)/\delta^2$. On $N>d$ vertices choose every ordered pair of distinct vertices independently with probability $d/N$. Put $r=\lceil\delta N\rceil$. The probability that any two disjoint sets of $r$ vertices lack an arc from the first to the second is at most

$$
3^N(1-d/N)^{r^2}\le \exp\{N(\log 3-d\delta^2)\}.
$$

There are at most three membership choices per vertex. On the complementary event no induced acyclic subset has $2r$ vertices, because its first and last $r$ vertices in a topological listing would lack arcs from last to first.

Use either fixed $k$ or $k=\lfloor\frac12\log_d N\rfloor$. The expected number of directed simple cycles shorter than $k$ is at most $\sum_{\ell=2}^{k-1}d^\ell/\ell=O_d(d^k)$, hence $O_d(\sqrt N)$ for sufficiently large $N$ in either case. By Markov's inequality, with probability tending to one there are fewer than $N^{3/4}$ such cycles. Choose an outcome satisfying both properties. Delete one vertex from each short cycle. The remaining $q=N-o(N)$ vertices still have no induced acyclic subset of size $2r$. Thus

$$
\tau(D)\ge q-2r+1,\qquad
\frac{L(D,k)}{M}\ge k-(k-1)(2\delta+o(1)).
$$

Taking arbitrarily small fixed $\delta$ proves the supremum for fixed $k$. Taking one fixed $\delta$ proves the logarithmic examples. ∎

The construction adapts a classical [random graph and deletion argument](https://appliedcombinatorics.org/book/s_ramsey_girth.html). Related directed girth and coloring questions appear in [Keevash, Li, Mohar and Reed](https://people.maths.ox.ac.uk/keevash/papers/digraph-girth-chromatic-journal.pdf). Our estimate needs control of the **largest** induced acyclic set. A lower bound on the number of acyclic color classes alone would not give that control.

## Independent checks and related questions

For small sources, compare breadth-first search on the thresholds with an explicit list of all successful vertex words. On the explicit side, try each possible first letter, delete it from the front of each word beginning with that letter, discard empty words and merge identical remainders. Memoize the smallest remaining length. This independent computation was run in memory. Totals include endpoints.

| Source population | Graph and budget pairs | Nonempty pairs | Largest successful list | Sum of optimal station counts over nonempty pairs |
|---|---:|---:|---:|---:|
| Four vertices, 12 optional unit arcs, budgets 1 through 5 | 20,480 | 14,208 | 121 | 67,597 |
| Three vertices, optional weighted arcs, budgets 0 through 5 | 10,368 | 7,587 | 376 | 32,317 |

Both methods agreed on every nonempty pair. To reproduce, order the vertices $s,a,b,t$ or $s,a,t$. From each nonterminal allow every destination including itself. In the weighted run each of the three increasing ordered pairs has choices absent, 0, 1, 2. The remaining three pairs have choices absent, 1, 2. This excludes zero-cost cycles while retaining loops, returns to start and direct finishes. These arithmetic tests give regression targets. The new station bounds have not been formalized in Lean.

[Laing, Cypher and Duncan](https://doi.org/10.1007/s002240010011) use supersequences to allocate buffers along network routes, minimizing the largest allocation at any one node. The interval formulation here minimizes total copies with a single score cap and identifiable edge records. [Non-adaptive shortest-path relaxation](https://arxiv.org/abs/2305.09230) also asks one ordering to cover many paths, using edge updates. Historical priority for the extensions here has not been established.
