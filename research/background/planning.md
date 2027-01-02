# Solving a specified puzzle

In [Ferry](../puzzles/ferry.md), the player chooses one of 66 departure packings. In [Night Crossing](hidden_state.md), the mechanism chooses a hidden starting position. Both problems have several starts. **Starting one breadth-first search from all of them answers Ferry's question and can give a losing strategy for Night Crossing.** First decide who chooses the start, who controls each outcome and what the player can observe.

This note compares planning methods for a fixed [world and mission](model_contract.md). It gives proposed checks for future solvers. See [search design](search_design.md) for generating and ranking new worlds.

## Which result counts as a solution?

| Question | Evidence to keep | First method to try |
|---|---|---|
| Can any allowed start reach any goal? | Legal start and replayable route, or a closed set containing every start and excluding every goal | Breadth-first search on a finite graph |
| What is the cheapest route? | Witness plus a matching lower bound under the same costs | Reverse distances, Dijkstra or A* |
| Does every legal scramble have a reset? | Every reachable scramble lies in the backward reachable set of reset positions | Forward and reverse fixed points |
| Can a player always win with the available clues? | A command at every reachable information state and progress for every permitted outcome | Strong planning over sets of possible states |
| Can a continuous assembly motion execute the route? | Initial pose, allowed trajectories, swept clearance and final pose | Geometric path planning and independent motion checks |

Include in a state every distinction that affects future actions, observations, costs or acceptance. Examples include the part currently lifted, a switch, whether a checkpoint was visited and a record of uncancelled crossings. A finite position graph can have infinitely many histories. The [tangle model](../words/tangles.md) solves certain such cases by grammar closure. An arbitrary stack limit changes that question.

## Exact finite search and reversal

Write V and E for the numbers of states and directed transitions explored. The estimates below count graph operations. Add the cost of generating moves, comparing states, checking geometry and maintaining any auxiliary tables.

For unit costs, breadth-first search (BFS) discovers positions by depth. It takes O(V + E) time and O(V) extra storage with constant-time state lookup. Use all legal player-selected starts at depth zero. Store one predecessor per state for a witness. For counts of shortest move sequences, finish the entire predecessor layer and sum contributions from every optimal incoming move. Decide whether two commands leading to the same state count separately.

For nonnegative unequal costs use [Dijkstra's algorithm](https://www.cs.yale.edu/homes/lans/readings/routing/dijkstra-routing-1959.pdf) with distance relaxation. An indexed binary heap takes O((V + E) log V) time and O(V) extra storage. A vertex becomes final when its minimum current label is removed from the queue. For edges costing only zero or one, a deque can place improved zero-cost neighbors at the front and unit-cost neighbors at the back. Check for zero-cost cycles before counting optimal walks. A free reversible detour may give infinitely many tied walks.

**Reverse search.** Start at every goal and follow actual predecessor edges at their original costs. The resulting distance table solves every start that can reach those goals. A predecessor is a state from which a legal *forward* move reaches the current state. Reusing forward moves works only when the inverse moves exist with the right costs. A gravity slide to a stop can have several mid-channel predecessors. Reversing gravity usually recovers just one endpoint. A checkpoint bit set on entry can have two predecessor values.

For reset, compute the intersection of the reachable states with the complement of the states that can reach reset. A member is a reachable trap. An empty intersection proves that each state has some reset route given full knowledge and control. Hidden mechanisms still need a strategy.

**Bidirectional search.** For one long query, search forward from the starts and backward from the goals. With Dijkstra in both directions, keep the cheapest complete route found, updating it at shared positions and crossing edges. After full relaxation of each selected vertex, stop when the sum of the two minimum unsettled distances reaches that route cost. If a queue empties, use the best complete connection, or report no route if none exists. Handle an overlapping start and goal first. [Goldberg's stopping rule](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/goldberg-sofsem07.pdf#page=3) applies to the distance queues. Independently adding two heuristic scores needs a separate proof.

*Failure test.* A direct release costs 10. Two slides via a latch cost 3 each. The first connection seen can be the direct release. The two unfinished searches still permit a cost of 6. In a balanced tree with branching b and depth d, meeting near the middle can reduce work from roughly bᵈ to two searches of depth d/2. A huge goal family or asymmetric predecessors can remove this advantage.

## When the frontier outgrows memory

[A*](https://ai.stanford.edu/~nilsson/OnlinePubs-Nils/PublishedPapers/astar.pdf) prioritizes the known cost g plus a lower bound h on the remaining cost. Use nonnegative h, zero at goals, and stop on removing a goal at minimum priority. Consistency means h(u) ≤ cost(u,v) + h(v) for every edge. It allows each state to be expanded once. With an admissible but [inconsistent estimate](https://ijcai.org/proceedings/2009/111), reopen a state when its g improves.

*Failure test.* Edges S→A, S→B, B→A and A→G cost 3, 1, 1 and 3. Let h(B) = 4 and every other estimate be zero. A is expanded first at cost 3. B then improves A to cost 2. Permanently closing A returns 6 instead of 5.

[Korf's IDA*](https://cse.sc.edu/~mgv/csce580sp15/gradPres/korf_IDAStar_1985.pdf) trades repeated expansions for a depth-first path stack. Start with threshold h(start). Cut a branch when g + h exceeds the threshold, even at a goal. Raise the next threshold to the smallest exceeded score. With admissible estimates, finite branching and a positive lower bound on move cost, each contour is finite and the first solution is optimal. For a finite graph, excluding repeated full states on the current path also bounds depth with zero-cost edges. If a complete iteration has neither a solution nor a cutoff, no solution exists.

With successors generated one at a time, the search stack needs O(d) space for maximum explored depth d. The total work is the sum of nodes visited over all contours, potentially exponential even in the last contour alone. Reusing a global visited flag can erase a cheaper arrival with more budget remaining. Repeated positions may also represent different missions, as in [Reprise](../words/tangles.md).

## A small pattern database for Ferry

A [pattern database](https://onlinelibrary.wiley.com/doi/10.1111/0824-7935.00065) stores exact distances to goals in a smaller puzzle. Every concrete move must project to a legal relaxed move of no greater cost or a free stay, and every concrete goal must project to a relaxed goal. Reverse search from all the relaxed goals. A missing entry proves impossibility only after exhaustive construction over the relevant abstract states.

Take the winning Ferry packing just after lifting P. Number columns and rows from zero, left to right and top to bottom. Keep D and L in their starting orientations and remove the other four movable pieces. Ask only that D and L clear the five arrival cells. Before excluding overlaps, there are at most 20 placements of vertical D times 12 of L, or 240 entries.

- D occupies column 1 in rows 3 and 4. It can clear the berth alone in one step right.
- L occupies columns 0 and 1 in row 2 and column 0 in rows 3 and 4. Its only two-step clearance is two steps right.
- Those two cheapest destinations overlap in column 2. The pair therefore needs at least four unit slides. D right twice, then L right twice, attains four in the relaxation.

This yields a bound of **4** for a concrete optimum of **16**. The pair table captures a conflict that separate one-piece tables miss. It ignores, among other things, the T blocking D's first step in the full packing.

Take the maximum of valid estimates. To [add estimates](https://arxiv.org/abs/1107.0050), allocate each real edge's cost across the tables so the charges sum to at most that cost, then compute table distances under those charges. Disjoint groups of Ferry pieces can each charge for their own unit slides. A shared beat on three tracks costs one even though all indices change. Summing three full-price track bounds would overcharge. Three identical one-step tracks give the immediate counterexample.

## Symbolic checks and exact horizons

For finite systems with repeated local rules, encode states as bit vectors and legal moves as a relation T(s,a,s′). Include range restrictions, unchanged pieces, collision tests and mission updates. [Symbolic model checking](https://mcmil.net/pubs/IC92.pdf) can store entire sets as binary decision diagrams. Start with the initial set and repeatedly union in all successors until no new states appear. A fixed point excluding every goal proves impossibility. For unit moves, the first layer meeting a goal gives the distance. Diagram size can be exponential and sensitive to variable order.

[Bounded model checking](https://fmv.jku.at/papers/BiereCimattiClarkeZhu-TACAS99.pdf) instead asks a SAT solver for a legal trace. Unrolling k steps needs k copies of the transition constraints and k+1 state records. For an **at most k** query, allow an accepted state to pad the remainder by staying put, with all mission data frozen, or explicitly allow the trace to end early. An exact-length query can fail at 58 even when a 57-beat escape exists, since every beat changes height parity. For weighted moves bound cost separately.

A satisfying trace needs replay. Unsatisfiability excludes only the encoded horizon unless it covers every possible shortest route. A finite augmented graph with V vertices admits a simple reachability witness of at most V−1 edges whenever one exists. A checked [unsatisfiability certificate](https://research.utwente.nl/en/publications/fast-andverified-unsat-certificate-checking/) validates the Boolean claim. An omitted physical move can still invalidate the encoding.

## When one route is insufficient

With hidden state, maintain the set B of worlds consistent with the observations so far. Include state changes caused by probing. For each command legal throughout B, require at least one outcome per world and split all possible successors by the observation actually delivered. Treat a forbidden command as unavailable, or give it a specified failure outcome. Never discard a possible world just because a preferred command fails there.

For a bounded worst-case guarantee with unit commands use [strong planning under partial observability](https://www.sciencedirect.com/science/article/pii/S0004370206000075).

1. Mark nonempty beliefs consisting entirely of successes with rank zero. Encode success as absorbing if the mission stops on arrival.
2. In each round add a belief if **some** available command has a nonempty set of outcomes and **every** possible observation leads to a previously ranked belief. Save that command and the round number.
3. Continue to a fixed point. The first rank is the least worst-case number of commands. Following a recorded command strictly decreases rank on every branch. For an unranked belief, each command fails or leaves some possible unranked outcome.

There are at most 2ᵛ−1 nonempty beliefs for v concrete states. On an explicit belief graph, queue solved beliefs and maintain unresolved-outcome counts per command to process each incidence once. Constructing the graph can dominate the work. If a stuck latch can stay put or open on each press, repeated pressing has no finite guarantee. An assumption that retries eventually succeed belongs to [strong cyclic planning](https://www.sciencedirect.com/science/article/pii/S0004370202003740).

## Learning where to search

Two experiments have different failure modes. With known rules, a [learned search policy](https://ijcai.org/proceedings/2023/624) can rank promising commands. When transitions are unknown, [DeepCubeAI](https://rlj.org/papers/agostinelli2024learning) learns a discrete world model and a heuristic from experience. Two almost identical views of a mechanism can hide different latch states or crossing histories. A model that merges them may predict an impossible release.

For this project, start with the exact successor model. Use learned preferences to break A* ties or order IDA* successors while retaining every legal option. A proposed complete solution supplies an upper bound after replay. A learned score can serve as a lower bound if proved safe, for example by checking every transition inequality and every goal on a smaller certified abstraction. Average prediction accuracy cannot supply that guarantee.

Hold out whole mechanisms or families when evaluating transfer. Include illegal commands, reversals, near contacts and observations shared by different states. Compare replay success, optimum gap on solved references, false releases, expansions, peak memory and table construction cost. Keep a baseline with identical legal moves and no learned ordering.

For continuous motion, a [probabilistic roadmap](https://kavrakilab.org/publications/kavraki-svestka1996probabilistic-roadmaps-for.html) can propose candidate routes between sampled poses. Verify the full sweep of each edge. A blocked sample graph may have missed a narrow passage. The [wire projection](../puzzles/wire_projection.md) illustrates the separate lower-bound argument needed to certify an optimum over all allowed physical paths.
