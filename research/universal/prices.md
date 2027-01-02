# When can reversible motion implement a directed algorithm?

**Working paper.** Give a player a board of reversible rows. A successful play must respect a directed program and its budget, even though the ball can traverse any row backwards. We determine exactly when this can be done **without making a second copy of a state**. If copies are allowed, their minimum number has a separate characterization by shortest common supersequences.

The result is about recording and scoring movement. The mechanism does not run the program autonomously. A reader checks the final total. Unaffordable walks can still happen. No motor, ratchet or one-way bearing is assumed.

## A precise requirement

Take a finite directed multigraph with distinct start s and terminal t. Each identifiable arc e has a nonnegative integer weight w(e). A solution is an ordered list of arcs from s to t with sum at most B. Stop on first arrival at t. Delete outgoing arcs of t and assume at least one solution. We can also ask for every walk ending at t, allowing earlier visits, if we keep those arcs and use the endpoint convention throughout.

Trim to arcs on at least one solution. If d and f are directed shortest costs from s and to t respectively, keep u→v exactly when

$$
d(u)+w(e)+f(v)\le B.
$$

The cheapest prefix, this edge and the cheapest suffix give the witness. Keep only incident stations. The prefix may already have visited u or v because walks can repeat stations.

Give each remaining arc one physical row between its endpoints with one positive integer price c(e), the same in both directions. Distinct rows remain distinct, including antiparallel ones. Reversing a row is a reverse event even when a different row would have permitted that move in the forward direction. The only test is a common total cap C at the finish. We demand exactly the original successful row records and **no** successful reverse traversal. The reader need not know which way a row was crossed to charge its price.

## Theorem 1 · no copies

Such a pricing exists **if and only if the trimmed graph is acyclic**. This holds even if we merely ask for a correct yes/no verdict for every record. In the positive case we can additionally preserve every successful price up to a common offset.

**Necessity.** Compute forward-only distances D(v) from s and F(v) to t using the proposed physical prices. Every retained row u→v must occur in a successful forward play, so

$$
D(u)+c(e)+F(v)\le C.
$$

If v is not terminal, taking the cheapest forward route to v, then e backwards, then a cheapest forward route from u to the finish must fail. Therefore

$$
D(v)+c(e)+F(u)>C.
$$

Subtract. D−F strictly increases from u to v. Such a strict order excludes a cycle. In first-hit play we omit rows entering t from the second test and put the sink last. No cycle can pass through it. In endpoint play both inequalities hold on every row. This argument did not assume that forward scores had to match the source weights.

**Sufficiency.** Give each vertex an increasing integer topological rank r with r(s)=0. Put K=⌊B/2⌋+1 and P(v)=Kr(v). Charge

$$
c(e)=w(e)+P(v)-P(u),\qquad C=B+P(t)-P(s).
$$

Forward traversal pays exactly the desired weight after subtracting the change in P. Backward traversal pays w(e)+2(P(v)−P(u)) after that subtraction, which exceeds B on its own. The subtracted terms telescope. All adjusted charges are nonnegative, so every walk containing a reversal fails, and every all-forward walk passes precisely at the original budget. ∎

This is a sharp distinction between a graph that once contained a loop and a loop whose **every row remains affordable**. The rows need not be affordable on the same solution. For instance, at B=3 use unit edges s→A, s→B, A→B, B→A, A→t and B→t. Both orders AB and BA occur on affordable solutions. No individual solution visits a core station twice, yet one physical copy per station is impossible.

## Theorem 2 · why a potential is forced

Suppose every affordable forward record has physical price equal to its source price plus the same constant. For each v take any prefix extendible within budget. Append a cheapest source suffix from v to t. This works for every such prefix. Subtracting the two whole-route totals shows that physical prefix price minus source prefix price is independent of which prefix arrived. Call it P(v).

For any retained arc u→v, take a successful record using the arc. Compare its prefix before and after that row. The price is necessarily w(e)+P(v)−P(u). Thus potential pricing exhausts the available freedom when an exact common offset is required. This claim applies to the trimmed graph. It need not hold on irrelevant, never used arcs. See [price optimization](../travel/price_limits.md) for the sharper constraints that can reduce the cap on a particular board.

## What Lean checks

[Prices.lean](../../proofs/Prices.lean) uses Lean 4.12 core. Run `lean proofs/Prices.lean`. The negative theorem uses only the exclusion of a single reversed row flanked by forward walks. The positive theorem assumes an increasing natural rank, avoiding a separate formalization of topological sorting.

| Statement | Exact scope |
|---|---|
| `live_order` and `no_live_cycle` | Derive a strict order on the live rows from physical prices, then rule out nonempty directed cycles when all rows are live. Endpoint convention. |
| `compile` | Construct a potential and positive symmetric prices from any increasing rank. |
| `dichotomy`, `exact_records`, `unique_encoding` | Check a price certificate on all walks. Successful board records are the unique forward encodings of successful directed walks. |

[PriceTheorem.lean](../../proofs/PriceTheorem.lean) proves both theorems of this page completely, with trimming, both stopping conventions, the sorting of a finite graph and the forced potential. [Layers.lean](../../proofs/Layers.lean) handles a different construction with copies and first-hit padding. The mapping between these discrete results and a ball traveling through real channels has its own [geometric hypotheses](realization.md).

## Prior work and scope

The cancellation is the usual [potential reweighting identity](https://courses.grainger.illinois.edu/cs473/fa2024/notes/G-mincostflow.pdf#page=8). [Nanongkai and Scquizzato, Lemma 5](https://link.springer.com/article/10.1007/s00446-021-00418-2) use an undirected layered graph and an exact distance to test directed reachability. [Bodwin's path systems](https://arxiv.org/abs/1804.09745) study which path families can be made uniquely shortest. Here every affordable edge record shares one pair of endpoints and the question is whether an entire budget language survives the reversal of every physical row. These distinctions motivate the research. They do not establish priority.
