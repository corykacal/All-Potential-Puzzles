# One Necklace

A necklace has six matching pairs of clasps. Exchange the partners at seams 5 and 6. **After every exchange the necklace must still be one closed loop.** Either exchange alone separates it. Both together would fit perfectly.

The shortest solution takes ten exchanges. Make the necklace longer and the two requested changes can require every spare seam twice. One rearrangement of the clasps makes the same final fit unreachable at any cost.

There is an exact rule for what to borrow. Check that the requested finish forms one loop. Then choose extra seams to connect the requested seams to places where a first exchange is possible. Once those connections exist, there is always a legal ordering that uses each requested seam once and each extra seam twice. This works for several targets at once, including ones that can share the same extra seams.

**Prior result and correction.** [Tong et al., Sections 3 and 6](https://arxiv.org/pdf/2302.03797#page=11) already use a closely related rule for symmetric reversals, including the once-or-twice schedule and a Steiner tree reduction. Their circle-graph hardness theorem also resolves a question left open in the first version of this note. Even on the necklaces themselves, deciding whether a prescribed exchange budget suffices is NP-complete. We give the clasp construction and the exact cost conversion below.

## Lace it by hand

Use twelve pieces of flexible cord with detachable hook and eye ends. Lay them end to end in a circle. Where the ends meet, place the following numbered seam tags clockwise. Two occurrences of a number form a pair of clasps.

~~~text
1  2  1  3  2  4  3  5  4  6  5  6
~~~

Give each seam's four cord ends small matching number tags that stay with the cords. Looking clockwise around the starting circle, call the ends before and after its first appearance $a,b$ and those before and after its second appearance $c,d$. They retain these identities if the necklace turns inside out.

| Seam | Hooks on | Eyes on | Initial pairs | Exchanged pairs |
|---|---|---|---|---|
| 1, marked red | $a,d$ | $b,c$ | $ab,cd$ | $ac,bd$ |
| 2 through 6 | $a,c$ | $b,d$ | $ab,cd$ | $ad,bc$ |

Hook and eye polarity gives exactly the two permitted pairings for each number. A low-tech substitute is to tie short contrasting ties through cord-end loops, enforcing the same table by hand.

**Cord inventory for this challenge.** Count the twelve tag positions clockwise from the first 1. The piece between positions 2 and 3 has eyes at both ends. The piece between positions 3 and 4 has hooks at both ends. The other ten pieces each have one eye and one hook, in that order clockwise. To set up a different circle, remove and reassign the tags and match the end types again before starting. Keep the tags fixed during play.

1. Start with all twelve clasps fastened around the circle. Mark seams 5 and 6 as the goal.
2. Open both clasps of one number. Swap partners and fasten them again. Finish that exchange before touching another seam.
3. Trace the cord. If you made two necklaces, undo that attempt. A legal move costs one exchange. Free rearrangement of slack cord is allowed.
4. Finish with only 5 and 6 exchanged. Try to use ten legal moves. Reverse the moves to reset.

The rule is checked after both fastenings. While the ends are open the cord may come apart. Keep track of continuity by tracing along the joins, even if two loops tangle together. The score concerns a legal solution sequence. A failed experiment restored to its old state has no role in a shortest sequence.

**Solution.** Exchange $1,2,3,4,5,6,4,3,2,1$. All ten completed states are one necklace. Each of the first four exchanges allows the next one. Undoing them in reverse order after changing the two target seams keeps both target changes in place.

## Read the seams around the cord

Two numbers **interlace** if they alternate around the starting circle. Ignore geometric overlaps of loose cord. Connect the interlacing pairs on a scratch drawing. In the six-seam challenge this gives the path $1,2,3,4,5,6$. A red seam can be exchanged by itself while keeping a single loop. The other kind splits the original loop when exchanged alone.

Make a symmetric matrix $M$ over the two-element field. Its off-diagonal ones indicate interlacing. Its diagonal ones mark the red seams. If $X$ is the set of exchanged seams, the number of closed cord components is

$$
1+\operatorname{nullity} M[X],
$$

where brackets restrict to the indicated rows and columns. The empty restriction is nonsingular by convention.

This is [Traldi's extended Cohn–Lempel equality, Theorem 4](https://arxiv.org/pdf/0903.4405#page=4). Identify both occurrences of each seam as one four-ended site. The original cord is one circuit through all the pieces. Use its direction to mark incoming and outgoing ends. Unchanged seams retain the original transition. Ordinary exchanged seams join incoming to outgoing in the other way, and red exchanged seams join the two incoming ends and the two outgoing ends. These are exactly the three cases in the theorem, including the diagonal change. The site identification is just a way to count circuits. The actual clasps never make a four-way branch.

**Static fit can lie.** Relace the starting circle in order $1,2,1,3,2,4,3,4,5,6,5,6$, still with just 1 red. The same target $\{5,6\}$ makes one loop. Exchanges among the first four never enable either of the last two. The requested final necklace can be built loose but cannot be reached by the rules.

## An exact price for borrowing seams

The following statement applies to **any** symmetric binary matrix $M$. A legal state is a nonsingular principal set. Start empty. Each move toggles one index and must leave a legal state. Let $X$ be the goal. Make the graph of off-diagonal ones, and call a vertex lit if its diagonal is one. Use the initial matrix for this test.

**Theorem.** If $M[X]$ is singular there is no legal finish. Otherwise choose a helper set $A$ disjoint from $X$. There is a legal solution touching exactly $X\cup A$ if and only if **every connected component induced by $X\cup A$ contains a lit vertex**. Moreover the solution can use each target exactly once and each helper exactly twice.

For nonnegative prices $w_i$ per exchange, write $w(U)=\sum_{i\in U}w_i$. The minimum cost is therefore

$$
w(X)+2\min_A w(A),
$$

with the component condition above and an empty minimum interpreted as infinity. Equivalently add an artificial root connected to the lit vertices and find a minimum-weight set of helpers connecting every requested vertex to that root. This is a node-weighted Steiner tree question. A tree itself need not be supplied to the move constructor.

The same supported sets give the whole tradeoff for several additive meters. Evaluate the displayed cost vector on each admissible set, **then** discard dominated vectors. Minimizing the meters separately could choose different helpers.

**Necessity.** Look at the first exchange in a touched component without any initially lit vertex. Its diagonal is zero. It has no neighbour among the previously changed seams, so the proposed principal submatrix has a zero row. The exchange is illegal. Also each target has to change an odd number of times and each touched helper an even positive number. This proves the cost lower bound.

## Construct the moves

**Change the reference after each exchange.** A lit vertex $v$ is legal now. When its row and column come first, the following update changes coordinates to differences from the new state,

$$
\begin{pmatrix}1&b^\top\\ b&D\end{pmatrix}
\longmapsto
\begin{pmatrix}1&b^\top\\ b&D+bb^\top\end{pmatrix}.
$$

In the graph flip every edge between two distinct neighbours of $v$ and invert the light on each neighbour. Keep all incidences at $v$ and its light. These lights now track legal moves. Only the initial lights refer to physical red tags.

For any subset of the other vertices, eliminating the upper-left one shows that its new determinant equals the old determinant with $v$ added. Applying the update twice returns the original matrix, giving the reverse case as well. Thus a candidate difference set is feasible after the update exactly if toggling $v$ in that set was feasible before. This is the one-index case of Tucker's determinant identity, credited to him in [Brijder and Hoogeboom, Proposition 2](https://arxiv.org/pdf/0912.0878#page=5). They prove the more general nullity relation.

Keep a set $D_0$ of vertices still owed one exchange and $H$ of helpers still owed two. Initialize these to $X,A$. Work on the current matrix restricted to $U=D_0\cup H$. Maintain that $D_0$ is feasible and every component of $U$ has a light.

1. **If a helper is lit**, exchange it. Update the matrix and move it from $H$ into $D_0$. The new difference set is feasible by the reference change. No component splits, since any deleted edge between neighbours can be replaced by two steps through the pivot. No component loses its last light since the pivot stays lit.
2. **Otherwise**, among the lit vertices choose one that leaves the greatest number of lights after exchange and deletion. It belongs to $D_0$. Exchange it, update, remove it from $D_0$ and discard its row and column. The new difference set is feasible. The argument below proves the component condition.
3. Repeat until $U$ is empty. Each step reduces $|D_0|+2|H|$ by one. Only a helper can be used twice.

**Why the second choice is safe.** Write $v$ for the chosen vertex. Suppose a component $C$ is left entirely dark. It must contain a neighbour $w$ of $v$. Otherwise its columns have not changed at all and it was already a dark component. Since $w$ was toggled, it was lit before the move and could itself have been chosen.

If $C$ has more than one vertex, choose $w$ instead. Outside $C$ and the two candidate vertices, the two choices produce identical light statuses. Indeed, the new edges from $w$ to the outside after choosing $v$ all vanish, so the old adjacencies there of $w$ and $v$ agree. Each choice also leaves the other candidate dark. Inside $C$ apart from $w$, the light statuses of the two choices differ exactly on the neighbours of $w$ in the graph **after** choosing $v$. At least one such neighbour exists, and all were dark there. This strictly improves the number of lights, a contradiction.

If $C=\{w\}$ then $w$ was a lit vertex before the move. No helper was lit, so $w$ is still owed one exchange. It would be an isolated dark vertex in the new feasible difference set, impossible. This completes the proof.

**Comparison with the reversal algorithm.** [Tong et al., Theorems 3.2 and 3.3](https://arxiv.org/pdf/2302.03797#page=11) treat intersection graphs of signed sequences with duplication number two. Their black vertices play the role of our lit vertices. Their proof uses each weight-one vertex once, and each weight-two vertex either zero times or twice. It explicitly handles an available weight-two vertex by keeping it available after its first use. The component test and the idea of reusing a helper have this direct precedent. Here we prescribe the entire touched set, allow general symmetric binary matrices and produce a simultaneous certificate for any list of nonnegative exchange prices.

The elimination choice also relates to [Cooper and Davis, Proposition 1](https://people.math.sc.edu/cooper/pressing.pdf#page=4), which allows isolated unlit vertices. Here nonsingularity of the remaining difference set rules those out. The choice of order matters even for three seams. On $1,2,1,3,2,3$ with 1 and 2 red and all three requested, exchanging 1 first is legal but then neither 2 nor 3 is legal. The sequence $2,3,1$ finishes in three moves.

## Consequences for playing and designing

**Reachability without optimizing.** Once the target passes the static test, check whether every target vertex is connected in the full interlacement graph to some lit vertex. This is necessary by the theorem. It suffices by including all vertices of every component meeting the target. A reachable goal on $n$ seams has a solution in at most $2n-|X|$ moves.

**All connected families.** Different components of the original graph contribute independent principal blocks. In a component with no light the matrix is alternating, so every nonsingular principal set has even size. Indeed, in the determinant expansion the permutations with cycles longer than two cancel in pairs by reversing the first such cycle. The zero diagonal leaves only disjoint transpositions. No single exchange can change the chosen set there. In a component with a light every feasible choice can be joined to the empty choice by reversing a solution. Consequently two feasible states communicate exactly when they agree on all components without lights. For an exact price from a different one-loop start, walk that strand to read its new cyclic word. Classify a seam as red in the new calculation if its other pairing connects the two incoming ends. Request only the seams on which the two states differ.

**Two ordinary target seams.** They give a one-loop finish precisely when they interlace. If they do, let $d$ be the shortest graph distance from either target to a lit vertex, with no finite distance meaning failure. The unit optimum is $2+2d$. A shortest connection has $d$ helper vertices and every admissible set contains such a connection or a longer one. For the six-clasp case $d=4$, proving ten. Extend the interlacing path to $n$ seams, mark only the first red and request the final pair. This attains the general upper bound $2n-2$.

**The path solution is forced.** The first uses must advance in order along the path. Skipping an index would give the next newly touched vertex a zero row. In an optimum a helper's second use removes it permanently. Its removal leaves the suffix beyond it entirely dark and separated from the red end for all remaining moves. By the even-size argument above no seam in that suffix could then change. So every first use must precede the first removal, and removals must proceed back toward the red end. This proves uniqueness of the shortest script.

**Sharing work.** With only seam 1 red, use $1,4,3,4,2,3,1,6,5,6,2,5$. The two requests $\{3,4\}$ and $\{5,6\}$ each cost six from home. Requesting both together costs eight. Try $1,2,3,4,5,6,2,1$. A single pair of helper seams supplies both branches.

**Many distinct best budgets in a short cord.** Begin with an interlacing path with one red end, $k$ internal helpers and the final target pair. Its cyclic word starts with 1, appends $j,j-1$ for $j=2,\ldots,k+3$, and ends with $k+3$. For each internal helper, replace its first occurrence by a pair of fresh labels and its second by the same pair in reverse order. Members of a pair now have identical neighbours and do not interlace with each other. Each member interlaces with both members in each neighbouring pair.

Every admissible helper set contains the red end and at least one member per pair. Any choice of one per pair works. Charge $(1,1)$ per exchange, adding $(2^i,0)$ on the first option or $(0,2^i)$ on the second at layer $i=0,\ldots,k-1$. The minimal simultaneous budgets are exactly

$$
(2k+4,2k+4)+2(z,\ 2^k-1-z),\qquad z=0,\ldots,2^k-1.
$$

Every one of these $2^k$ vectors occurs, and all have the same sum. Any extra exchanges or helpers are dominated by the corresponding reduced choice. On each minimal choice the induced graph is a path, so there are exactly $2^k$ shortest seam scripts. Each gets its own budget vector. The cord uses $2k+3$ seams, with exponentially growing integer prices. A positive linear weighting that favours one meter selects an extreme. Equal weights tie everything. This gives a tactile example of why the [choice of observations](../background/universal.md) matters even for exact minima.

## How difficult is finding the helpers?

The move construction after choosing helpers uses at most $2n$ updates. Finding the cheapest helpers for **general symmetric binary matrices** already contains vertex cover. To see it take an ordinary graph with at least one edge.

* Put one lit vertex $r$ next to every original vertex, with no original edges retained.
* For each original edge $uv$ introduce a vertex $p$ adjacent to $u,v$ and a new leaf $q$ adjacent only to $p$. Request all these pairs $p,q$. All vertices except $r$ are dark.

The target submatrix is a union of invertible two-by-two blocks. Any supported solution must include $r$ and at least one endpoint of each original edge. Conversely those choices connect all targets to $r$. With $m$ original edges and minimum cover size $\tau$ the unit optimum is exactly $2m+2+2\tau$. Hence deciding a length bound is NP-complete in the abstract model by [Karp's node cover result](https://doi.org/10.1007/978-1-4684-2001-2_9) and the linear certificate length. To prove hardness for actual necklace words we need a reduction that preserves a chord diagram.

### NP-completeness with one red seam

The input is a starting word with two occurrences per seam, one red label, a target set and an exchange bound. **It is NP-complete to decide whether the bound suffices**, even with unit prices, the red seam requested, and a guarantee that the final pairing is one necklace and is reachable with some budget.

[Tong et al., Definition 6.3 and Theorem 6.2](https://arxiv.org/pdf/2302.03797#page=25) give a hard family of connected circle graphs with nonempty terminal sets $T$. Their construction supplies explicit intervals, so sorting endpoints gives the required cyclic word in polynomial time. The two occurrences of a label are the endpoints of its interval. Alternation is exactly overlap without containment. Write $s$ for the minimum number of additional vertices needed to connect all the terminals in the induced graph.

1. Make one terminal red, leaving every other seam ordinary.
2. For each terminal $t$, replace one occurrence by $p_t,t,p_t$ using a fresh label $p_t$. This little chord crosses only $t$. The old interlacements stay unchanged.
3. Request every terminal and every new seam. With terminals first the target matrix has the form

$$
\begin{pmatrix}B&I\\I&0\end{pmatrix}.
$$

The lower block of equations in a kernel vector forces its first half to zero. The upper block then forces the rest to zero. Thus the target makes one loop regardless of $B$. The new leaves cannot connect two old vertices. Because there is just one lit vertex and it is requested, the helper criterion is exactly connectivity of $T$ with the chosen additional old vertices. Connectivity of the original graph guarantees eventual success. The unit minimum is

$$
2|T|+2s.
$$

In particular a bound of $b$ on extra vertices becomes a bound of $2|T|+2b$ exchanges. Membership in NP follows by tracing the cord after each step of a certificate of length at most twice the enlarged seam count.

**How close is the prior reduction?** [Tong et al., Theorem 6.3](https://arxiv.org/pdf/2302.03797#page=30) already replace a terminal by two intersecting objects, add one distinguished reversing object, and obtain the cost correspondence $2|T|+2s+1$ for symmetric reversals. Here a terminal itself can carry the red mark. The inserted labels and the invertible block certify a valid necklace directly. The Steiner reduction and the paired-terminal idea have clear precedents.

**Try the conversion.** For $1,2,1,3,2,3$ with terminals 1 and 3, insert labels 4 and 5. This gives $4,1,4,2,1,5,3,5,2,3$. Request 1, 3, 4 and 5. With 1 red, the sole helper is 2. Exchange $1,2,3,5,2,4$ for a six-move win.

### Checking the source of hardness

Two details of [the interval proof of Theorem 6.2](https://arxiv.org/pdf/2302.03797#page=26) are worth making explicit. It needs the decision problem of satisfying **all** clauses. [Döcker's Monotone 3-Sat-(2,2) theorem](https://arxiv.org/abs/1912.08032) suffices, with three distinct variables per clause and two occurrences per sign of each variable. And the short ladder intervals have no direct edges to the fixed connected terminals. A short interval inside a larger interval is contained, so their chords do not cross. The following count uses only the actual overlaps.

For each variable the four ladders in the cited construction are paths with six positions each. Positions 2 and 5 are terminals. Each needs a different adjacent ladder vertex, forcing eight choices. Four additional literal terminals each require their own choice between a local connector $D$ and a connector $G$ to a clause. These twelve choices are disjoint. The long connectors, including $P,N$, do reach the fixed connected terminals.

In ladders 1 and 2, position 2 needs an exit through $P$ or $N$ on position 3 or 1 respectively. In ladders 3 and 4, position 5 needs an exit through $P$ or $N$ on position 6 or 4 respectively. Without either exit, that ladder needs at least three selected ladder vertices to reach the $D$ exit at the far end. Thus the four specified terminals need at least two more choices. To attain fourteen, both must be connectors serving two ladders each. Their possible pairs are $(1,3),(2,4)$ for $P$ and $(1,2),(3,4)$ for $N$. The only complete pairings use both $P$ or both $N$.

With both $P$ connectors, ladders 3 and 4 need their $D$ exits, forcing the two negative occurrences to use $D$. The other ladders can connect internally through positions 3 and 4, leaving both positive occurrences free to choose $G$. With both $N$ connectors the roles reverse. Each clause terminal needs a $G$ for one of its occurrences. Thus fourteen choices per variable are possible precisely for a satisfying assignment. This explains why the threshold works even though the short ladder pieces need intermediate connections.

### Finding an optimum

Components of the target already touching a light are connected to the extra root for free. Take one representative from each of the $t$ other target components. Give all target vertices and the extra root zero cost. One path to the root suffices for $t=1$. For multiple representatives the [solver](../../lab/weave_puzzle.py) chooses between enumerating helper sets and a node-weighted version of the [Dreyfus–Wagner subset algorithm](https://doi.org/10.1002/net.3230010302). It accepts nonnegative integer prices. A zero-price helper must still appear in the path and in the relacing, even though it adds no cost.

For each nonempty subset $S$ of representatives, store the minimum cost of a tree containing $S$ and an endpoint $v$, for each $v$. A singleton starts at its representative at zero cost. For larger sets, at each $v$ combine the costs for nonempty proper parts $L,S\setminus L$, both ending at $v$, subtracting the fee at $v$ once. Propagate those values by shortest paths, charging a vertex on entry. Read the answer for all representatives at the root. Store the union of the helper masks with every winning update.

A union and a connecting path realize a connected set costing at most the update. Conversely trim a minimum tree to its needed vertices, follow the stem from the endpoint until a first branching point or representative, and split the remaining terminals into two nonempty parts there. A representative at the split may be one part on its own. This gives a decomposition with no duplicated fees except at the split. The recurrence is exact. It uses $O(2^t n)$ records and $O(3^t n)$ split comparisons, plus one shortest path propagation per nonempty subset. The implementation uses enumeration when few helpers are available or the subset table would be large. Either search can be expensive on large disconnected requests.

## Boundaries and checks

The [rope station model](../words/rope_station.md) observes how a cord passes fixed pegs. Here the observable is the pairing of tagged ends and the number of closed strands. The [braid family](../words/braid_family.md) retains encounter order under different motion rules. The necklace deliberately allows slack cord to move freely, with enough length to bring ends together and no constraint on knot or link type. It includes no friction, cord-thickness bound, self-avoidance proof, or mechanism to enforce the one-loop check. A person enforces that rule after each exchange. An assembled necklace need not lie flat. No build or player trial has been run.

The circuit count, pivot identity, reversal strategy and Steiner connection have the precedents linked above. The contribution examined here is the prescribed-set statement for general symmetric binary matrices together with its necklace implementation, cost tradeoffs and verification. No priority claim is made.

```text
python -B lab/weave_puzzle.py --kit
python -B lab/weave_puzzle.py --word 1 2 1 3 2 3 --terminals 1 3
python -B lab/weave_puzzle.py --weights 0 0 0 0 2 1
python -B lab/weave_puzzle.py --layers 5 --twins
python -B lab/weave_puzzle.py --word 1 2 1 3 2 4 3 4 5 6 5 6
python -B lab/weave_puzzle.py --word 1 4 3 4 2 3 1 6 5 6 2 5 --goal 3 4 5 6
python -B lab/test_weave_puzzle.py
```

The [tests](../../lab/test_weave_puzzle.py) trace the specified end pairings in 26,880 four-seam configurations. For all 1,024 symmetric four-index matrices they compare weighted prices to direct state search with independent kernel tests, including zero prices, and check every admissible combination of target and helper sets. They also verify the vertex-cover reduction on every nonempty edge set on four vertices.

For the necklace reduction they check all 405 combinations of a connected pairing of eight marked positions and a nonempty terminal set. Each optimum is compared with both direct enumeration of connecting sets and a shortest-path search tracing the cord itself. A separate local test checks all 256 choices of long ladder exits in the source construction, finding the eight patterns at the fourteen-vertex threshold. These finite checks complement the mathematical proofs.
