# How many switches can a loop challenge force?

Consider three requests. At the first request loop $x$ must contract. At the second $y$ must contract. At the third $z$ must contract. At **every** request the concatenation $xyz$ must have order exactly two. The loops themselves must be available throughout. Any two requests can share one setting by letting the third letter witness order two. Yet all three together need **two binary travel limits**. Replacing the single product test by all three pair products raises the minimum to **three**.

The [eight-stage example](third_row.md#one-loop-with-four-different-orders) asks about one marked loop. Here we can prescribe many words with shared letters. We prove an exact coloring law, a general criterion and a boundary for deciding whether such a specification is even possible.

## Experiment

Use one fixed housing and translating solid with fixed orientation, fixed endpoints, closed contact and continuous timed trajectories in the uniform metric. Each letter is one fixed based loop through successful trajectories at every requested setting, all at the same base trajectory. Multiply letters by concatenating the families and invert by traversing a family backwards. The order of a word is the least positive number of laps deformable to the constant loop through admissible families fixing the base. Write 0 for infinite order.

Requests may share settings. Only adjustable scalar travel limits count, with any number of permanent limits allowed. Increasing a limit preserves old solutions and induces a homomorphism on based loops. In particular it preserves every identity already true. Each binary control changes just one scalar upper limit. We impose no conditions at unrequested settings.

## Exact price of the product tests

Choose a nonempty finite vertex set and a hypergraph $H$ with edges of size at least two. Request $v$ requires letter $x_v$ to contract. For every edge $E$, the product $w_E$ of its letters in increasing vertex order must have order two at **every** request. Other individual letters at request $v$ are unconstrained. Let $\chi(H)$ be the smallest number of colors such that no edge is monochromatic.

**Theorem.** The minimum number of binary travel limits is
$$
\min\{d\ge 0:\binom d{\lfloor d/2\rfloor}\ge\chi(H)\}.
$$
The construction uses at most eleven additional permanent limits. This is a bound on adjustable readings, with no claim of optimal total size.

**Lower bound.** Label each vertex by the subset of high switches at its request. Send each vertex to a maximal **used** label containing its label. If an edge were sent to a single such label, all its letters would contract at that requested setting. Its product could not have order two. These maximal labels therefore color $H$ and form an antichain. [Sperner's theorem](https://link.springer.com/article/10.1007/BF01171114) gives the bound. Indeed a random permutation of the switches sees a particular size-$k$ label as a prefix set with probability $1/\binom dk$, and these events are disjoint for an antichain.

**Construction.** Assign distinct middle-layer subsets to the colors in a proper coloring. Give each vertex its color's setting. Start with a generator for each letter and impose $w_E^2=1$ for each edge at the bottom. Impose $x_v=1$ at the setting assigned to $v$. Exactly the letters of that color are explicitly killed there. For an edge $E$, choose one vertex in it of another color. Sending just that letter to the nonidentity of $\mathbb Z/2$ and all other letters to the identity respects all active relations and detects $w_E$. Thus its order is exactly two. A separate detecting homomorphism can be used for each edge. These are all tests on the same group.

[Marked presentation discs](../universal/loop_space.md#from-letters-to-a-finite-complex) give one finite two-dimensional complex filtered by the chosen subsets. The [eleven-reading realization](../universal/universal_layers.md#setting-and-resources) uses one additional adjustable upper limit per coordinate. The resulting motion spaces and common loops have the required behavior. For a single hyperedge on arbitrarily many vertices every proper nonempty subcollection of requests needs zero adjustable readings, retaining the full alphabet and product test. The whole collection still needs two.

Even ordinary graphs suffice to encode three-colorability as the question of fitting three binary controls. This is a direct reduction for the stated family. It complements the [extension criterion](diagram_cost.md#exact-dimension-by-extension) by allowing partial observations without specifying all group maps.

## The general criterion

Fix finitely many letters and a finite list of requested word orders at each setting. A word may be untested at other settings. Given proposed ranks $q_a$ on the controls, at each request $b$ form the group
$$
G_b=\langle X\mid w^m=1\ \text{for each positive order request }(w,m)
\ \text{at any }a\text{ with }q_a\le q_b\rangle .
$$

**These ranks work exactly when each word tested at $b$ has its requested order in $G_b$, for every $b$.** Necessity follows because any actual letter assignment factors through this presentation. For positive order $m$ the word already has order dividing $m$ in $G_b$. Passing to the image can only decrease that order. A requested infinite order also cannot be rescued from a finite one. For sufficiency, place every relation disc at its own request rank and every generator at the bottom. The same filtered construction realizes these presentations simultaneously, even at tied ranks. If an input specifies an order of relaxations, the ranks must additionally respect it.

For complete tables of individual letters this specializes to a finite test. Each requested order must divide the earlier order whenever ranks are comparable, with every integer dividing 0 and 0 dividing only 0. Sufficiency follows by projecting onto the single cyclic factor of the requested order, infinite cyclic for 0. Equivalently each ordered violation must be reversed on some control. Searching monotone rankings of at most as many levels as requests terminates for any fixed number of controls. For composite words even testing one setting can be undecidable.

## A length threshold for one setting

Require one designated letter of order exactly two and require a list of **positive words** to contract. Letters can be repeated. There are no other tests.

* For words of length at most two, join letters paired in an identity by an undirected edge. They are mutual inverses. Propagate the identity from all required one-letter identities across connected components. A forced target is impossible. Otherwise send its whole component to the nonidentity of $\mathbb Z/2$ and all other letters to the identity. This includes self-pair constraints.
* With length at most three there is **no general decision algorithm**, even with a bound of eleven permanent travel limits. The number of letters and equations may grow.

To see the second statement, fix a finitely presented group $G=\langle X\mid R\rangle$ with [undecidable word problem](../universal/loop_space.md#the-undecidable-question). For an input word $u$ introduce fresh $t,z$, require $R$ and $z^{-1}utu^{-1}t^{-1}$ to be identities, and require $z$ to have order two.

If $u=1$ in $G$ these equations force $z=1$ in every image. Otherwise take the group of finitely supported binary functions on $G$ under addition, acted on by $G$ by left translation. In the semidirect product use the original $G$ and let $t$ toggle just its identity coordinate. The commutator toggles two different coordinates, $1$ and $u$, and has order two. This group witnesses consistency. The finite presentation adjoining $z^2=1$ therefore gives $z$ exactly that order by the criterion above. We do not need a finite presentation of the whole function group.

To obtain positive short words, name each inverse by a fresh letter paired with its original in a two-letter identity. To shorten a long word beginning $ab$, replace that prefix by a fresh $c$ and require $cd=1$ and $abd=1$ for fresh $d$. These changes preserve solvability exactly. This reduction uses the classical unsolvable word problem and elementary group constructions. It does not claim priority for the algebraic decision problem.

[Lean](../../proofs/ShortWords.lean) verifies the binary solver, the symbolic positive-triples transformation in both directions and the algebraic reduction including the two-coordinate witness. The formal witness lives in the full function group and has finite support. The theorem `presented_reduction` assumes the presentation's factorization property. The external word-problem theorem, the geometric construction and the Python letter numbering remain separate.

### One fixed housing and three distinct letters per equation

**Corollary.** Undecidability persists in one fixed nine-reading housing even if every identity uses exactly three distinct positive letters and each letter occurs at most three times among the identities. The unknowns are choices of based loops for the letters. The target must still have order two.

First force a padding symbol $p$ to be the identity by requiring $zzp=1$, where $z$ is the designated involution. Pad each shorter positive word on the right by copies of $p$ to length three. Next replace every occurrence in every equation, including the padding equation itself, by a private letter. For each original letter join consecutive copies $x,y$ in a chain by requiring
$$
xab=1,\qquad yab=1
$$
with two fresh letters per link. These force equality by cancellation. Conversely equal values extend by taking $a=1$ and $b=x^{-1}$. Each copy appears in its own triple and at most two links. Each auxiliary letter appears twice. Choose one of the copies of $z$ as the target. Every equation now contains three different names. This transformation preserves existence of a solution in **each** group.

Use the [fixed universal group housing](../universal/universal_panel.md#a-universal-projection-diagram) at a single setting. Every feasible system already has a witness in the finite presentation obtained by imposing its identities and the target's square. This follows from the general criterion. Its embedding in the fixed group preserves the exact order. Conversely an assignment in this one housing is a witness in a group. Thus the decision boundary survives fixing all the geometry. The alphabet size and the possible lengths of the chosen loop representatives are unbounded. The occurrence reduction and the use of a universal ambient group are mathematical arguments beyond the short-word Lean file.

## Reproduction

The [compiler](../../lab/loop_panel.py) takes zero-based vertices. The signed word interface uses one-based generator numbers. The exact coloring search is exponential. The function for short identities implements the decidable case. The converter for triples preserves equations without deciding them.

~~~python
from lab.loop_panel import panel
from itertools import combinations

for edges in [[(0, 1, 2)], list(combinations(range(3), 2))]:
    labels, kit = panel(3, edges)
    print(labels, kit.model.n, len(kit.radius))
~~~

The single edge gives 1,442 stages and 13 readings. All three pairs give 2,380 stages and 14 readings. **python -B lab/test_loop_panel.py** checks the binary minimum for all 16 hypergraphs on three vertices independently by enumerating smaller panels. It checks cap changes, marked paths and first homology over the binary field for both physical constructions. It also evaluates the short-word conversion on examples in a noncommutative permutation group. These are mathematical arguments and digital model checks. Use **python -B lab/check_station.py** to audit the formal conclusions. The hypergraph panel theorem has a written proof. No physical trials are claimed.
