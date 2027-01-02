# How many hidden poses does a station need?

Take three entrances and three exits. Each trip costs 15 flips and has 86,400 shortest orders. Record the exact slots of any two numbered switches together with all transfer pulses. Every entrance and exit gives the same histogram. Even the integral homology groups of the continuous optimal plays agree. **One machine can use a single common landing. A second machine needs at least three distinct landings.** With $n$ entrances the second minimum is exactly $n$.

The distinction is physical in the model. At an actual common resting pose a player can use any incoming motion with any outgoing motion. If the two legs have to agree on something else, that information is still in the machine. We count actual point poses at the interface. This gives no lower bound on part count or on the dimension of a continuously adjustable joint.

## The factorization at a station

Consider a finite table of missions $s_i\to t_j$ of optimal costs $C_{ij}$ and nonempty optimal motion spaces $T_{ij}$ of finite simplicial homotopy type. Use strictly positive length with unrestricted splicing at a common full state. Start with a two-stage mechanism in which every optimum crosses one marked point dock exactly once. Allow pauses. Require the two stages to meet only at the docks and the optimal legs to have attained costs and finite simplicial types. Within this model, keeping the table up to homotopy and a common additive price shift has an exact answer.

For each available approach $(i,r)$ give a price $A_{ir}$ and an optimal motion type $U_{ir}$. Give departures prices $B_{rj}$ and types $V_{rj}$. Ignore pairs with an unavailable leg. Then the minimum number of docks is the least number of indices $r$ permitting

$$
C_{ij}=\min_r (A_{ir}+B_{rj}),\qquad
T_{ij}\simeq \coprod_{r:\ A_{ir}+B_{rj}=C_{ij}}
        U_{ir}\times V_{rj}.
$$

**Necessity.** On a shortest trip both legs are shortest. Every choice of shortest legs for a winning dock works. Reparametrize by length, then split at the approach distance. The choice of dock is locally constant since the finitely many closed sets of paths hitting each dock are disjoint on the optimum. Concatenation at fixed length is continuous in both directions. Restoring arbitrary schedules adds a contractible factor. See the [common landing proof](../universal/universal_realization.md#why-actual-common-landings-force-products). Subtract any common price shift from all approach prices.

**Sufficiency.** Build the bipartite graph with terminals on one side and docks on the other. Include one [point-glued chamber](../universal/universal_realization.md#real-stations-where-a-player-chooses-the-next-road) per available leg with the indicated type. Discard unused docks. If all listed leg prices have absolute value at most $M$, add $K>3M$ to each. Every two-leg trip now costs at most $2(K+M)$, strictly less than $4(K-M)$ for any detour with at least four legs. Every mission has some two-leg trip. The construction gives exactly the stated types and adds $2K$ everywhere. This offset matters for an undirected machine. Arbitrary unshifted tables can violate shortest-route inequalities. For a constant positive table one can often realize the original costs directly, as below. This is an ideal mathematical mechanism with separately priced controls.

If each $T_{ij}$ is connected and $C_{ij}=u_i+v_j$, the answer simplifies. All winners for the same dock form a rectangle of rows and columns. Two opposite cells using it give two crossed trips of the same combined optimal price, so both crossed cells must also use it. Connectedness excludes more than one winning dock per cell. Thus the exact minimum is the **fewest rectangles partitioning the table on which the types factor as row times column**. Conversely use one dock per rectangle and prices $u_i,v_j$ within it. The argument above handles the offset.

The [separator proof](dock_separator.md) strengthens the lower bound at constant cost. A shortest play can visit several docks. If deleting the finite set of docks separates the two sides inside a subspace containing every optimum, the first genuine crossing supplies the rectangle label. The proof also explains why merely hitting every optimum is a weaker hypothesis.

## A test using products

Let $w$ be a numerical homotopy invariant multiplicative on products of connected spaces. Nonempty factors of a connected product are connected. On a rectangle the table $P_{ij}=w(T_{ij})$ must therefore obey

$$
P_{ij}P_{uv}=P_{iv}P_{uj}.
$$

If the diagonal has value $a$ and all other cells have value $b$, distinct nonnegative $a,b$ forbid any two diagonal cells from sharing a rectangle. The lower bound is $n$. One dock per row always works by making the incoming leg contractible. For general tables, extending each rectangle by zeros gives a sum of rank-one matrices, hence the ordinary rank over the rationals is another lower bound for rational-valued tests.

Two useful choices over the field with two elements are the sum of all Betti numbers and

$$
w(X)=2^{q(X)},\qquad
q(X)=\dim\left(H^2(X)\Big/\operatorname{span}\{x\smile y:x,y\in H^1(X)\}\right).
$$

In a product of connected spaces, degree two consists of the two separate degree-two groups and the tensor product of the degree-one groups. Mixed cup products fill that tensor product exactly. The quotient retains the two separate quotients in direct sum. Thus $q$ adds and $w$ multiplies. This uses the [cohomology cross product, Hatcher, Theorem 3.15](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=227). The argument also works for factors of the finite types above since each is a retract of their product.

For a binary table with two different **positive** weights, every feasible rectangle has constant rows or constant columns. Indeed two rows must be proportional throughout the rectangle. If one row takes both values, the ratio must be one. Otherwise all rows are constant. Conversely either pattern works with one factor a point. For two fixed types distinguished by these weights this turns the full homotopy problem into a finite partition problem.

## Constructing the two machines

Use a singleton control per entrance $s_i$ and per dock $r_i$. Each exit $t_j$ has $s$ numbered controls. Put a road from each $s_i$ to its $r_i$ and one from each $r_i$ to every $t_j$. For the comparison machine merge the docks, using just one road to each exit. Join roads at complete landings only. Each road has a private pulse. Use [the chamber marker construction](../universal/universal_realization.md#real-stations-where-a-player-chooses-the-next-road) so partially set exit controls cannot be used to slip between roads.

1. Start with the entrance on. Raise the first pulse, lower the entrance, raise the dock control and lower the first pulse.
2. Raise the second pulse and lower the dock. Now raise a nonempty allowed set of numbered controls in any order. Lower the pulse and raise the remaining numbers in any order.

All flips cost one. The allowed sets including the empty set form a simplicial complex $L$. While the second pulse is on, the lit numbered set must belong to $L$. After release any nonempty set works. The first road has a unique shortest order and contractible optimal motion space. The second has the [gate motion type](../spaces/face_length.md) $|L|$. There are $s+7$ flips and

$$
\sum_{\varnothing\ne F\in L}|F|!\,(s-|F|)!
$$

shortest records. Taking a detour cannot improve this. Every trip needs a first and second road of their respective fixed prices. Additional completed roads cost strictly more. Partial retracings spend positive length.

The log identifies the chosen entrance and exit, the two pulse stages and dock actions by role, and the slots of the watched numbers. It conceals the private road and dock identities. Recordings are histograms over all shortest flip orders with unit multiplicity. Each set $F$ gives two independent permutations. Its contribution to a watched set $S$ depends only on $|F|$ and $F\cap S$. A player allowed to watch the actual dock, inspect a chamber or try a forbidden triple has a stronger observation.

### Six numbers and beyond

For $k\ge2$ take $s=2k+2$. Use the [sharp paired gates](../spaces/face_trade.md) with the odd gate on the diagonal and the even gate elsewhere. Use only even gates in the comparison machine. The labeled histograms coincide on any $k$ numbers. Both complexes contain the complete $(k-1)$-skeleton. The odd one gains one top cycle. The face counts agree, so the Betti number one dimension below also increases by one. Total Betti numbers differ by two. For $k=2$ they are 5 and 3, giving the lower bound even though every mission costs 13 flips with 1,728 shortest records. Trying 135 before release reveals an off-diagonal passage. Permuting the exits hides the diagonal.

### Eight numbers with equal homology

Use the following triples and all their subsets. Every road includes the common row and exactly one of the other two rows.

~~~text
common       135 136 147 148 157 168 237 238 245 246 458 467
ordinary     257 268 358 367
diagonal     258 267 357 368
~~~

The comparison machine uses only the ordinary row. The two complexes have identical edges and every edge belongs to precisely two triangles. Thus every pair of numbers has identical records by the intersection test above, including nonedges. The counts are $8\cdot7!+24\cdot2!\,6!+16\cdot3!\,5!=86{,}400$. Try 257 before pulse release to tell the two apart.

The ordinary link is a torus. The diagonal link is a sphere with two disjoint pairs of points identified, homotopy equivalent to a sphere with two circles wedged on. To see this, orient triangles consistently across edges and split vertices with disconnected links. The ordinary links are all hexagons. On the diagonal the links of 5 and 6 each split into two triangles, with neighbor groups $137|248$ and $138|247$ respectively. The normalized surfaces are connected with Euler characteristics $8-24+16=0$ and $10-24+16=2$. Gluing each pair of points back adds one circle up to homotopy.

Both have free integral homology of ranks $(1,2,1)$. On the torus two degree-one classes multiply to the fundamental cohomology class. On the wedge all their products vanish. Hence $q$ is respectively zero and one. The weights are 1 and 2, proving the sharp $n$-dock result even though every homology group agrees. The [cochain calculation](../../lab/dock_rank.py) directly evaluates $x(ab)y(bc)$ on each ordered triangle $a<b<c$ and reduces products modulo coboundaries. It does not need the surface classification.

## Verification and scope

| Evidence | What it establishes |
|---|---|
| [DockRank.lean](../../proofs/DockRank.lean) | The crossed cost inequality, product identity at equality, marked-cell bound, and exact $n$ threshold for constant integer costs and distinct natural weights. The numerical upper bound is algebraic. The theorem `selected_only` demonstrates why picking a favorable winner from many ties can lose the lower bound. |
| [Docking.lean](../../proofs/Docking.lean) | Positive integer edge charges and complete edge records. The shortest-word bijection through winning alternatives holds exactly when each optimum hits one selected state. Finite censuses then multiply and sum. |
| [GateLink.lean](../../proofs/GateLink.lean) | The family of finite masked records and top-cycle separation used for the first example. |
| [Graph and cochain tests](../../lab/test_dock_rank.py) | Full reversible search for three entrances at $k=2,3$ and for the eight-number example, comparison of every watched subset at the stated order, and binary cohomology computations. |
| Mathematical arguments above | Continuous motion types, geometric realization, multiplicativity of the cohomology tests and passage to the algebraic Lean hypotheses. No claim of a complete Lean proof of that passage or of tested hardware. |

Run `python -B lab/dock_rank.py --entries 3 --link pinched` and `python -B lab/test_dock_rank.py`. The two eight-number graphs have 928 and 2,754 registered states respectively. The first has 3,522 undirected flips and the second 10,542. These state counts refer to the exhibited boards. The lower bound counts poses only at the separating station.

The scalar factorization has the form of [Barvinok rank, Develin, Santos and Sturmfels, Proposition 2.1](https://arxiv.org/pdf/math/0312114#page=3). [Ziemiański, Proposition 5.6](https://arxiv.org/pdf/1502.04498#page=9) realizes finite types as directed path spaces. [Datta and Nilakantan](https://doi.org/10.1007/BF02829752) studied the eight-vertex complexes. The new question here is how many full physical landing states are forced by a **table** of optimal motion types under controlled observations. The examples and bounds are deductions under these rules. Historical priority is open.
