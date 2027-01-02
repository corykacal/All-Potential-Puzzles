# Algebra of reversible puzzles

**What can change when the visible mechanism comes home?** A tray can recover every footprint while some pieces turn over. A shaft can return to its index while a second dial advances. A pin can revisit the same slot with a different crossing history. In each case, measure the effect of *closed walks* before trying to optimize a solution.

This note gives reachability tests and their limits. [Three badges](#three-badges-on-the-same-board) is a new rule-level experiment on the left Two Cells board. It has a 12-element action, 12 impossible combinations that pass the separate tests, and an exact cost formula. All physical proposals here are unbuilt.

## Choosing the algebra

| What the rule guarantees | Information to retain | What the test decides |
|---|---|---|
| A fixed set of always-legal reversible rearrangements | Permutations and their action on arrangements | Orbit membership |
| A move can be blocked | Domain, destination and inverse on that domain | Legal words, by tracking the state during play |
| A visible move transports every possible hidden arrangement bijectively | Base graph with a permutation on each directed edge | Orbit of the closed-walk permutations |
| Independent binary marks toggle on traversal | Vectors over $\mathbb F_2$ | Exact masks on closed walks of a reversible graph |
| Turns add fixed signed increments modulo tooth counts | Integer moves and the period of each dial | Exact phase classes when the increments can be composed freely |
| A move leaves a record that can cancel in reverse order | Reduced word, or a proven smaller equivalent observer | Whether a proposed escape clears its history |

All exact claims depend on the stated hypotheses. In particular a reachability test does not give the cheapest route, and it can lose validity when a part begins to guard access to a move.

## Permutations, Cayley graphs and Schreier graphs

A reversible rearrangement available from every state is a permutation. The legal generators and their inverses generate a group $G$. Draw one vertex per group element and connect $g$ to $sg$ for each permitted generator $s$. This is the left Cayley graph. If the puzzle starts at $x_0$, the physically relevant vertex can instead be the arrangement $gx_0$. Elements with the same effect there form a coset of the stabilizer $H=\{g:gx_0=x_0\}$. The resulting action graph on $G/H$ is a Schreier graph, with $|G|/|H|$ vertices for finite $G$. See [Kowalski, §2.3](https://people.math.ethz.ch/~kowalski/expander-graphs.pdf#page=34).

**Three slots.** Adjacent exchanges generate all six orders of ABC. If the two end tokens are physically indistinguishable and every rule ignores their identities, the order ABA has a stabilizer of size two. Only the three positions of B matter. If a hidden notch on one A blocks a turn, collapsing the two As loses legal information. Keeping full identities for the search and testing a partially specified goal is safe.

A related classical example is [Wilson's puzzle on graphs](https://dmf.unicatt.it/~paolini/lincei/2019/wilson.pdf). A distinguished blank exchanges places with a neighbor. On a bipartite board each exchange changes both permutation parity and the color of the blank. Their parity sum is invariant. A closed blank tour therefore induces an even permutation. This obstruction alone need not describe every orbit. On a simple cycle, for instance, the circular order of the nonblank tiles cannot change. Wilson's classification has hypotheses and exceptions. Polyomino trays with lifts require their own graph.

## When turns are partial

A reversible blocked turn is a bijection from its legal domain to its image. The composite of two turns $p$ then $q$ is defined only where $p$ is legal and $p(x)$ lies in the domain of $q$. The word $p$ followed by $p^{-1}$ acts as the identity on the domain of $p$. Its domain is still restricted. Inserting that pair into a legal route can make the route illegal.

Partial bijections closed under composition and inversion give an inverse semigroup. A partial action of a specified group also requires compatibility with that group's relations on overlaps. [Exel gives the distinction and correspondence](https://mtm.ufsc.br/~exel/papers/Partial-actions-of-groups-and-actions-of-inverse-semigroups.pdf). For puzzle calculations it often suffices to keep the actual states as objects and compose reversible paths only at matching endpoints. After canceling immediate reversals these paths form a groupoid. Respect guards while constructing it. A ratchet, breakable seal or irreversible record generally needs a directed graph.

**Test.** In [Crossfeed](rotations.md) switching twice is possible at a dock. At an ordinary shaft position both switches are forbidden. Treating the switch as a global sign change creates fictitious solutions.

## Graph coverings and voltage assignments

Let a connected reversible base graph record all variables that decide which moves are possible. Over vertex $v$ put a set $F_v$ of arrangements, called its fiber. Suppose each base edge $e:u\to v$ transports *every* element of $F_u$ by a bijection $T_e$ onto $F_v$, and the reverse uses $T_e^{-1}$. Each base move now lifts uniquely from any state above its source. Keep parallel edges distinct. This is the graph-covering condition. A voltage assignment records the transport as a group element. See [Coverings of Graphoids, on spanning trees and fundamental walks](https://www.mdpi.com/2073-8994/16/3/375).

Pick a root $o$ and spanning tree. Write $P_v$ for transport from $o$ to $v$ on that tree. Each edge contributes the root permutation

$$
L_e=P_v^{-1}\circ T_e\circ P_u.
$$

Tree edges give the identity. The remaining permutations generate exactly the possible effects of closed walks at $o$. Each is realized by going out on the tree, crossing the edge and returning on the tree. Conversely, multiplying the successive $L_e$ along a path cancels the intermediate tree transports. For start arrangement $a$ and desired arrangement $b$ at $v$, check whether $P_v^{-1}(b)$ lies in the orbit of $a$ under the loop generators. Changing the tree changes the coordinates but preserves this test.

For additive labels $w(e)$ and tree sums $p(v)$ the same calculation gives residuals $p(u)+w(e)-p(v)$. The reachable labels at $v$ form the initial label plus $p(v)$ plus the subgroup generated by the residuals. This also supplies a way to compare two sensors. If their difference is the change of a vertex potential, their path readings differ by a fixed endpoint correction. When intermediate readings affect move legality, that endpoint equality alone is insufficient.

**Cost caveat.** A tree-based loop witness may travel the same corridor repeatedly. Use the original weighted graph for shortest routes. Preserve parallel edges with distinct effects even if one costs more. A move enabled only for some hidden arrangements breaks the covering condition. Move that guard into the base state, or search the larger transition system directly.

## Binary marks and Two Cells

Over $\mathbb F_2$ (also written GF(2)), adding a bit twice cancels it. Put the closed-walk residuals into a matrix $M$ as columns. A desired return mask $b$ is possible exactly when $Mz=b$. If the rank is $r$, exactly $2^r$ masks occur. For an impossibility certificate exhibit a row $h$ with $hM=0$ and $hb=1$. For possibility, a solution vector chooses realizable root loops. [Anderson and Feil](https://people.sc.fsu.edu/~jburkardt/classes/imps_2017/11_28/2690705.pdf) illustrate the related nullspace method for binary switches. Here the columns must first be derived from legal loops.

On [Two Cells](../puzzles/two_cells.md), use bit order D, A, O. The left board has five full layouts in a chain. The two pairs of parallel lift choices give residual columns $(1,0,1)^T$ and $(1,1,0)^T$. They have rank two and $h=(1,1,1)$ annihilates both. The possible return masks are exactly none, DO, DA and AO. D by itself fails. The right board has explicit singleton return walks, hence rank three and all eight masks. An extra rule allowing same-footprint returns immediately adds singleton columns even on the left. This is a useful regression test.

## Three badges on the same board

Keep every rule, lift and dot from the left [Two Cells](../puzzles/two_cells.md) board. Put three distinct badges in order 123 beside it. Whenever a lift-and-return of O completes, exchange badge slots 1 and 2. Whenever A returns, exchange slots 2 and 3. All other pieces leave the badges still. Updating badges is free bookkeeping. They never block play. Restore the board while meeting both a badge order and a dot mask. A physical selector enforcing the exchanges is a separate design question.

The full-board graph from the source note is the input to this experiment. Each link is reversible. Each letter in the table stands for one complete lift, legal slide sequence and return.

| Layouts | Lift choices and minimum costs |
|---|---|
| 0 ↔ 1 | P costs 11 |
| 1 ↔ 2 | D costs 3 or O costs 4 |
| 2 ↔ 3 | P costs 4 |
| 3 ↔ 4 | D costs 4 or A costs 5 |

### Why only twelve home targets survive

Every closed walk uses each link an even number of times. Erase D and P from the lift word. In the remaining word each O contributes mask DO and swaps slots 1 and 2. Each A contributes DA and swaps 2 and 3. This accounts for the D lifts by parity at the two parallel links. Call the two combined effects $u$ and $v$ respectively. Both are involutions, and both can be produced by full trips from home. Read words in time order.

The product $uv$ cycles the badges with period three and changes AO with period two. Its order is six. The relation $u(uv)u=(uv)^{-1}$ gives the dihedral group of order twelve. Indeed its six powers have even badge permutations, and prefixing $u$ gives six distinct odd ones. These two sets exhaust all words after adjacent equal letters cancel.

The separately achievable four dot masks and six badge orders give 24 candidate pairs. Exactly 12 work. The missing condition is

$$
\text{inversion parity of the badges}=D\text{ bit}.
$$

Each O or A swaps one pair and contributes a D toggle. The parity condition leaves exactly twelve pairs, so the group count proves sufficiency. For example, CBA and AO are individually reachable but incompatible. Repeating OA three times restores the badge order while changing AO.

### Exact route costs

| Badge order | No dots | DO | DA | AO |
|---|---:|---:|---:|---:|
| 123 | 0 | — | — | 94 |
| 213 | — | 29 | 93 | — |
| 132 | — | 71 | 45 | — |
| 231 | 70 | — | — | 46 |
| 312 | 70 | — | — | 46 |
| 321 | — | 69 | 47 | — |

A dash means impossible. For a hand check, cancel neighboring identical O or A letters in the reduced lift alphabet. The surviving word alternates. Let $m$ count its letters and $r$ count its As. The empty word costs zero. A single O requires going out and back on 0–1 and 1–2, using O once and D once. It costs $22+7=29$. For $r\ge1$, the least cost for an alternating word is

$$
22+22r+m.
$$

To see the lower bound, each two consecutive surviving As have an O between them. An O traversal reaches layout 1 on at least one side of that step. Thus each surviving A needs a separate trip from layout 1 across all three deeper links and back. Each trip costs at least $2(3+4+4)=22$ at the D rates. The outer trip costs 22 once, and every surviving O or A adds one above its D rate. The argument applies also when the original walk contains extra letters erased during cancellation.

For equality take the outer trip once. For each A, travel 1–2–3–4–3–2–1, using A once and D once on 3–4. Use O on the first 1–2 traversal if the word begins with O, on one crossing between successive As and on the last return if the word ends with O. Fill other parallel choices with D. For example `P O P D A P O P` gives 321 and DA for 47. The alternative badge reversal AOA gives DO for 69. A word longer than six has at least three As and costs at least 95. Enumerating the two alternating words of each length through six gives the table, with both length-six words representing the same target.

**Independent finite check.** In-memory Dijkstra search started at layout 0, zero mask and 123. For each link in the table, toggle the actual lifted dot if marked and apply its badge exchange. The search visited 60 of $5\cdot8\cdot6=240$ full-layout states and reproduced all twelve home minima. These results assume the five-layout chain and link costs in the source note. They do not independently rederive the packing census.

## Integer lattice moves and geared selectors

For unrestricted additive moves, write the columns of $M$ for allowed displacement vectors. Include a period column $n_i e_i$ for each cyclic dial with $n_i$ teeth. An unrestricted reversible displacement $b$ is possible exactly when $b$ lies in the integer column lattice. In Smith normal form $UMV=S$, with invertible integer row and column operations, each nonzero diagonal entry must divide its corresponding coordinate of $Ub$. All remaining rows of $Ub$ must vanish. See [Stanley's survey of Smith normal form](https://math.mit.edu/~rstan/papers/snf_survey.pdf).

Period columns represent equivalent descriptions of a state and carry no physical motion cost. Signed move counts assume both directions and unrestricted composition. A slider limited to positions 0 through 4 with steps of size 3 or 4 has integer span one, yet 2 is isolated. For one-way jumps, nonnegative move counts and intermediate occupancy matter. A linear quantity that never increases along a legal move can rule out a target even when integer tests pass. [Avis and Deza](https://cgm.cs.mcgill.ca/~avis/doc/avis/AD00a.pdf) analyze such inequalities for peg solitaire.

**Crossfeed test.** An input click $e=\pm1$ changes $(x,y)$ to $(x+e,y+se)$ modulo $N$. Switch $s$ only at input 0 or $d$. The home condition is $x=0,s=-1$. Use $(x,s)$ as the base and output $y$ as the fiber. Every click preserves $y-sx$, and switching changes it by zero or $\pm2d$. A circuit between the docks and back realizes $2d$ or its negative. The return subgroup is therefore generated by $2d$ modulo $N$. Reachability at home is exactly divisibility by $\gcd(N,2d)$. For 24 teeth, target 12 and second dock 5, 4 or 6, the minimum costs are respectively 72, impossible and 14. The [selector proof](rotations.md) counts the necessary trips and switches. A free slip in neutral invalidates the transport law.

## Winding and noncommutative history

The [interaction search](../tracks/interaction_search.md) gives two bits $x,y$ changing on disjoint height bands. Every completed run returns them to zero, so their net signed changes always vanish. A stronger observable is

$$
W=\sum_{\text{steps}}(1-y_{\mathrm{before}})\Delta x.
$$

It records laps of the square of bit states. After adjacent inverse crossings cancel, a nonempty reduced loop on a square must keep circling in one direction. Thus $W=0$ decides cancellation for this particular recording rule. A graph with two independent cycles can admit a nontrivial commutator even when each cycle count vanishes. Use ordered words or the [tangle model](../words/tangles.md) in that case.

Lifting to residues modulo two gives a cheap lower bound. In the six-mark experiment it accepts four 57-beat escapes and all 512 shortest 91-beat checkpoint escapes with winding two. The exact minimum is 75 without the checkpoint and 135 with it. Because a lap takes at least four events, a modular witness of length $n<4m$ with $W=0\bmod m$ has true winding zero. That converts a verified short residue witness into an exact certificate. It gives no general bound for longer routes or a different observer.

## Orbit complexity and what to measure

* **Explicit graph.** Breadth-first search on unit edges takes time linear in the vertices and directed edges visited. For nonnegative unequal weights use Dijkstra. A covering by $k$ possible payloads per vertex multiplies the explicit search size by at most $k$. In Three badges only one of the four components needs exploration.
* **Compact permutation description.** With permutations explicitly given on $n$ slots, a group can have up to $n!$ elements. A stabilizer chain fixes selected slots in succession. The product of their successive orbit sizes gives the group order. Strong generators permit testing a specified permutation without listing every group element. See [Babai, Luks and Seress](https://ix.cs.uoregon.edu/~luks/fast.pdf) and the [GAP stabilizer-chain reference](https://docs.gap-system.org/doc/ref/chap43.html). A partially labeled target can ask whether *any* matching permutation lies in the group. Testing one arbitrary matching representative may reject a reachable arrangement.
* **Shortest word.** A membership witness may be long. [Lohrey and Thumm's 2026 preprint](https://arxiv.org/abs/2609.26307) treats explicit permutation generators and a binary length bound. Even with inverse-closed generators the general bounded-length problem is PSPACE-complete. This is a worst-case statement about growing inputs. The 60-state badge example needs no such machinery.
* **Physical discovery.** Search for pairs of boards that have the same separate orbits but different joint orbits. Retain a separating invariant or a particular reachable witness. Then compare shortest costs under the original move metric. In Three badges, 321 costs 47 or 69 depending on the required mask. Counting permutations alone would erase that choice.

A final falsification test is to remove a guard, merge parallel moves or hide a marker. If an alleged invariant survives after a legal counterexample has been added, the implementation is checking the wrong graph. The [model contract](model_contract.md) and [replacement tests](replacement.md) specify the extra work needed when changing a mechanism.
