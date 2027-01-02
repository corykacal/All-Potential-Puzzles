# Who controls a turn?

**A 57-beat escape can become impossible to guarantee without changing a single track.** The difference is who chooses the branch when a track turns. Here are five control rules applied to the same two examples. All results concern plain escape, with no light or winding requirement.

| Rule | One track | Three tracks | Meaning |
|---|---:|---:|---|
| Player chooses the branch | 5 | 57 | Shortest route |
| Adversary chooses the branch | Impossible | Impossible | Guaranteed escape |
| Uniform random branches, visible indices | 11 | 1039/3 | Minimum expected beats |
| Uniform random branches, hidden indices, continue until blocked | 15 | 103790989/12281 | Expected beats for this policy |
| Passive steering, every turning track continues | 5 | 303 | Deterministic trail |

## 1. State and commands

Each digit is the height at one local index, numbered from zero. Start at all first indices. Stop on first reaching all last indices.

~~~text
Single    012123

A         01234321234321234345
B         012323232345
C         01232123432123212345
~~~

At tuple v, a command raises or lowers the shared height by one. Every track must move one index either way to achieve that change. Let N(v,a) be the Cartesian product of the matching local neighbors for command a. Empty means blocked. Each successful step costs one beat. A blocked probe reveals the block, costs zero and leaves the state unchanged. Endless probing fails.

Enumerate tuples from the start using both commands. Preserve the incoming edges at the goal for graph counts. The single track gives 6 vertices and 5 undirected edges. The three tracks give 265 vertices and 303 edges. Breadth-first distances to the exit reproduce [the ordinary escape costs](search_design.md).

If the player chooses a command while an adversary chooses any member of N(v,a), a folded track cannot pass its first peak. On arrival the only legal height change is downward. The adversary can always send that track back to its predecessor, independently of the other tracks. Even perfect visibility cannot prevent this.

## 2. A passive rule that guarantees escape

At a straight vertex, continue in the same height direction. At a turn, reverse height direction. Among the tracks currently at a local extremum, a fixed nonempty subset continues in its incoming **index** direction. Every other track retraces its previous step. At the start take the unique edge.

For each turning set, use the same subset on every visit. A turn with k extrema has 2ᵏ incident edges. Each edge specifies which side of each extremum it uses. Switching sides on exactly the selected tracks pairs the edges. Applying the switch twice restores the original edge, and no edge is paired with itself. Straight vertices simply pair their two edges.

Split each interior vertex into its separate pairs. The resulting finite graph has only two unpaired ends, the start and the exit. Its start component must therefore be a path to the exit. Restoring the original vertices gives a trail with no repeated edge, though a vertex may recur. Length is at most the reachable edge count.

On the three-track graph, 52 vertices are straight. The numbers turning on A, B, C, AC and BC respectively are 8, 150, 14, 9 and 30. The two endpoints complete the count. At a single turn only one subset is possible. At a double turn the nine fixed rules give the following lengths.

| Continue at AC ↓ / at BC → | B | C | Both |
|---|---:|---:|---:|
| A | 175 | **151** | 175 |
| C | 299 | 179 | 299 |
| Both | 303 | 183 | 303 |

To verify, store the preceding and current tuples, apply the pairing, and reject any repeated unordered edge before the exit. The 151 result is best among these nine rules. Continuing every turning track uses all 303 edges.

## 3. Random branches and the value of seeing the tracks

Assume fresh uniform selection from N(v,a) on every successful beat. With full visibility the player chooses a legal command after observing v. The optimal expected remaining cost V satisfies the [stochastic shortest-path equations](https://web.mit.edu/dimitrib/www/Stochasticsp.pdf).

    V(exit) = 0
    V(v) = 1 + min over legal a of mean{V(w) for w in N(v,a)}

For these two examples choose the sole legal direction when forced. When both are legal, each has a single successor. Choose the one closer to the exit by breadth-first distance, breaking ties upward. Solve the resulting linear equations over the rationals and check every action against the minimum. This policy passed those checks on both examples. A finite nonnegative solution bounds the expected cost of any terminating policy from below. Equality for the chosen policy gives a unit expected decrease until absorption, hence finite expected time and attainment. The single-track values in index order are 11, 10, 9, 6, 1, 0.

**Hidden indices.** Start upward, continue until blocked, then reverse. Keep only vertices with a single legal command, including the endpoints. From each retained vertex v, follow each outgoing edge through straight vertices to the next retained vertex w. Record its length ℓ, keeping parallel routes separate. There are 4 retained vertices in the small case and 213 in the large one. Solve

    U(exit) = 0
    degree(v) U(v) = sum over outgoing routes of (ℓ + U(w)).

This is an absorbing random walk on a finite connected multigraph. Substitution verifies the fractions in the table. The hidden policy's mean is an upper bound on the best hidden mean.

There is also a strict information gap in the large case. On the first descent from (3,3,3), tuples (2,2,2) and (2,2,4) each have probability 1/4. Both allow both directions and give the same height history. The former needs up for optimal play, the latter down. Choosing the wrong direction adds respectively 2 or 28 beats in the visible Bellman equation. Even with perfect information revealed immediately after this choice, the expected excess is at least 1/2 beat.

## 4. What an embodiment must preserve

Record branch ownership, visible feedback, blocked-input cost and any probability law in the [model contract](model_contract.md). Passive steering additionally needs the incoming edge. A physical interlock must remember the approach side, detect simultaneous turns, route exactly the selected subset through each fold and prevent manual override or skipped beats. A free pin in a slot does not establish those properties. Uniform independent branching is a hypothetical experiment. Friction, backlash or a persistent hidden latch can produce different statistics. No interlock or probability law has been tested on a print.
