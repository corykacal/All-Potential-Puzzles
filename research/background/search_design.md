# Discovering different puzzle behavior

**Ask what must change when one ingredient is removed.** A long solution can come from a single forced corridor. Two assemblies with different numbers of pieces can accept exactly the same sequences of movements. A useful search should be able to find both phenomena and explain them.

The small experiments below ran in memory. Sections 1–3 define a reproducible search and comparison protocol. Sections 4–7 specialize it to synchronized tracks. Section 8 gives checks to run against future engines. These are research notes, with finite results distinguished from proposed search policies.

## 1. Specify the question before searching

Record the states, initial conditions, controls, transition relation, costs, observations and success condition. Say which choices the player controls. Declare whether success means reaching one target, passing an intermediate checkpoint, or guaranteeing success under hidden initial conditions. Record whether reaching the target ends play.

For example, lifting a tile and putting it back after a slide can be one turn or three actions. If a spring changes the outcome at one orientation, include that orientation in the state. If the player only sees the outside of the mechanism, keep a separate observation map. If the goal remembers an earlier alignment, add a bit that records that event. Merging states before representing that bit loses information.

### A local search protocol

1. **Generate rules and structure.** Enumerate small integer profiles, tile sets, local guards or interaction graphs. For larger cases mutate one crest, one dependency or one goal at a time. Seed with forced, branching and impossible cases. Keep the rule changes visible.
2. **Apply only justified reductions.** Factor out permitted symmetries. Test cheap necessary conditions. Retain some rejected examples as negative controls. A sampling timeout means unknown.
3. **Find witnesses and bounds.** For unweighted finite graphs, use breadth-first search. For nonnegative edge costs, use Dijkstra's algorithm. Record one replayable witness and a potential giving the same lower bound. A closed set containing the start and disjoint from the goal certifies impossibility.
4. **Test interventions.** Delete one constraint, remove one signal, change one permitted move, or alter one cell. Re-solve. Keep the smallest edit that changes the answer and identify what it changes.
5. **Compare behaviors, then keep a varied archive.** See sections 2 and 3. A score-only archive can fill up with equivalent mechanisms.
6. **Choose physical forms afterward.** For each form, exhibit how intended transitions can be performed and why legal physical motion cannot skip paid events. Keep the theory instance even if this particular build fails.

For a finite cost certificate use a potential h with h(goal) = 0 at every acceptable goal and h(u) ≤ cost(u,v) + h(v) on every permitted transition. Summing along any solution proves its cost is at least h(start). One path suffices for an upper bound. A verifier must generate the legal transitions from the rules independently of the certificate. Omitting one shortcut can make an incorrect certificate look sound.

When selecting a pattern of marks or mechanical stops, a generator can propose a candidate, a solver can find a shorter escape, and the next candidate can be required to block that witness. Preserve the intended solution or check it again. This adapts [Solar-Lezama and collaborators’ counterexample-guided synthesis](https://people.csail.mit.edu/asolar/papers/Solar-LezamaTBSS06.pdf). A finite search of a declared space can establish a maximum in that space. Guided search alone supplies examples.

## 2. What counts as a duplicate?

Choose a comparison appropriate to the claim. Store enough information to report several answers for the same pair.

| Question | Comparison | What can still differ |
|---|---|---|
| Same drawing under allowed transformations? | Least serialized description over a declared symmetry group | Different drawings may produce identical play |
| Same reachable moves and costs? | Rooted, colored, directed multigraph isomorphism | The effort or dexterity required to realize a move |
| Same possible successful input sequences? | Equality of accepted languages over the same controls | Internal choices, observations, failure modes and path counts |
| Same response to actions at each stage? | Match state observations, goal flags and successor classes in both directions for each action | Internal duplicates and transition multiplicity under ordinary bisimulation |
| Same challenge with hidden information? | Compare observable outcomes and winning strategies on reachable sets of possible states | A single successful trace need not be a reliable strategy |

### Geometry and labeled graphs

Permute identical pieces only when their markings, rules and goals are interchangeable. Rotating or reflecting a board must transform its controls, clues and goals together. A one-sided mechanism may lose reflection symmetry. Fixed start and exit roles rule out blindly reversing a track. Apply a control relabeling consistently across the entire graph.

Start with the reachable graph. Color each vertex by start status, goal status and relevant observation. Refine by its current color and the multisets of incoming and outgoing triples of action, cost and neighbor color. Keep parallel edges. Distinct color histograms can reject isomorphism. A matching histogram is inconclusive. Resolve remaining ties by individualizing vertices, refining again and comparing full labeled adjacency descriptions, or by a verified isomorphism preserving every edge and vertex label. [McKay and Piperno](https://arxiv.org/abs/1301.1493) describe the refinement and individualization approach. Use coarse fingerprints as an index into an archive. Keep a final exact comparison.

### Successful sequences

For finite systems with observable actions, the set of successful words gives a different, useful notion of equality. Convert nondeterministic states to subsets. Start from the set of possible starts. Each control sends a subset to the union of its possible successors. Accept if the subset contains a goal. Include the empty rejecting subset, and record whether goals have outgoing transitions. If there are unobserved moves, close under them before and after each visible step. This convention forgets their cost unless that cost is separately encoded.

Search pairs of subsets from the two models in breadth-first order. If exactly one side accepts, the predecessor chain gives a shortest distinguishing word. If the finite search exhausts every reachable pair without disagreement, the languages coincide. For a reusable signature, minimize each complete deterministic automaton and number its states by breadth first from the root in fixed alphabet order. Compare the full transition table and accepting flags. For large cases see [Bonchi and Pous on language equivalence](https://arpi.unipi.it/handle/11568/900130) and [Nicol and Frohme, TACAS 2026, on reducing subsets during determinization](https://link.springer.com/chapter/10.1007/978-3-032-22749-2_20). The worst-case number of subsets is exponential.

If the player sees consequences that influence later choices, retain those labels. For ordinary strong bisimulation, split blocks until members agree on every observation and on the **set** of reachable blocks for each action and cost. [Paige and Tarjan](https://epubs.siam.org/doi/10.1137/0216062) give the partition refinement background. If probabilities or multiplicities affect the question, preserve those too. If an adversary resolves uncertain outcomes, a winning controller must cover every such outcome. Existence of an accepting path is a weaker test.

## 3. Search for contrasting mechanisms

A practical archive assigns a separate cell to each chosen range of behavior. In a track search, try the following axes.

| Descriptor | Suggested initial bands |
|---|---|
| Extra beats that require the full set of tracks, section 4 | 0, 2–4, 6–12, 14 or more |
| Search information, section 5 | 0, above 0 through 2 bits, above 2 through 6, above 6 |
| Cyclic regions separated by mandatory crossings, section 5 | 0, 1, 2 or more |

These bands are design choices. Within a cell, prefer the smallest total number of turns attaining a requested effect, then the shortest description and a deterministic tie break. Maintain separate collections for different goals and motion rules. Pick occupied cells uniformly for mutation so prolific families cannot monopolize the search. Track counts of candidates, fully solved cases, distinct behaviors and occupied cells at the same evaluation budget. Compare against exhaustive small cases and a random baseline with recorded seeds.

This follows [Mouret and Clune’s MAP-Elites](https://arxiv.org/abs/1504.04909). [Bento, Pereira and Lelis](https://ijcai.org/proceedings/2019/0646.pdf) combined novelty and interaction measures in a puzzle generator. [Shyne, Facey and Cooper](https://ojs.aaai.org/index.php/AIIDE/article/download/31873/34040/35942) tested algorithmic difficulty against players in a logic puzzle study. Neither study establishes a human difficulty scale for this kit. To test one, compare equal-length pairs differing in one descriptor, counterbalance order and collect unsolved attempts as well as time, wrong turns, hints and enjoyment.

### Physical precedents and open limits

[Chen and collaborators](https://sutd-cgl.github.io/supp/Publication/papers/2022-SIGGRAPH-High-LevelPuzzle.pdf) use a disassembly graph to design interlocking puzzles. [Xia’s 2026 thesis](https://elischolar.library.yale.edu/computer_science_theses/9/) describes topology-driven search beyond voxelized geometry with a particular motion discretization. [PhyRoGen](https://arxiv.org/abs/2606.06569) uses procedural kinematic dependencies and tests manipulation in simulation. These offer complementary ways to construct and test physical embodiments. For any new build, distinguish collision-free motion of a witness, completeness in a discretization, and a proof about continuous motion. Each requires its own evidence.

## 4. Exact interaction tests for synchronized tracks

Let track i have heights hᵢ(0), …, hᵢ(Lᵢ) with unit differences, from 0 to H. Here only the first and last positions attain the endpoints. Describe a track by listing its turning heights between 0 and H. Expand straight runs into unit steps.

A joint state has one index per track at a common height. A beat moves **every index** by +1 or −1 independently, with all height changes equal. Start at the all-first tuple and finish at the all-last tuple. The graph is undirected. Count one beat even when several indices reverse their direction. The up/down word records only common height changes. Walks below may revisit the endpoints unless a first-hit rule is explicitly imposed.

Orient every local edge from low to high. Form the direct product of the resulting directed paths, then ignore edge direction in the component of the start. This gives the joint graph. Related mathematics appears in [Naserasr and Pujol, definitions 20 and 27 and proposition 28](https://arxiv.org/pdf/2505.07463#page=8). Their family of selected paths and the entire product graph serve different purposes.

Write D(S) for the minimum beats to finish the tracks in S. For at least two tracks define

    I = D(all) − max over i of D(all except i).

Every path projects to a path of the same length on a nonempty subset. Thus I is nonnegative, and positive I means every deletion helps. All lengths have the parity of H, so I is even. Different deletions can save very different numbers of beats. Report them individually.

For a solution of length d, forward minus backward index steps on track i equal Lᵢ, and their sum equals d. Exactly (d − Lᵢ)/2 backward index steps are forced. This counts retreat along the track and does not measure the number of hand gestures.

### A cheap language test

Let Wᵢ be the word read by walking track i forward once. Let Aᵢ contain every height-change word of a walk from its first to its last index.

**Aⱼ is contained in Aᵢ exactly when Wⱼ belongs to Aᵢ.** Necessity follows by choosing Wⱼ. For sufficiency, a realizing walk in i assigns each index of j an index of i with the same height. It preserves adjacency and both endpoints. Composing any walk in j with that assignment yields the identical signed word on i.

Joint successful words are the intersection of the individual languages, since index choices are independent once the word is fixed. Thus if Aⱼ is contained in Aᵢ, deleting i preserves the joint language and its shortest length. Retain one representative for equal languages. If searching specifically for positive I, precompute this relation and enumerate only sets of pairwise incomparable tracks. This pruning can destroy alternative index routes, observed marks or mechanical choice points. Skip it for questions depending on those.

As a cross-check, let j be any longest track. D(all) equals Lⱼ exactly when every pair (j,i) achieves Lⱼ. A walk finishing j in Lⱼ beats must follow it straight forward, so every such pair accepts the same Wⱼ.

## 5. Mandatory crossings and choices

At an interior joint state let aᵢ and bᵢ count neighbors of track i one level above and below. The degree is the product of all aᵢ plus the product of all bᵢ. Since aᵢ + bᵢ = 2, these products have identical parity. Only the start and finish have odd degree, both one. The handshaking lemma puts them in the same component.

In that component, removing any bridge leaves an odd sum of original degrees on each side. It must separate the two endpoints. Delete all bridges and contract each remaining connected component to one vertex. The resulting tree is a chain because every edge lies between start and finish. Record the crossing levels in order and, for each region, its vertex count and cycle rank E − V + 1. A region with positive rank contains a cycle. This is a discrete way to study a question inspired by the narrow passages and open regions in [Zhang, Kry and Vouga’s wire puzzle study](https://archive.bridgesmathart.org/2023/bridges2023-353.pdf). It makes no claim about the volume of continuous free space.

### Search information

Follow [Rosvall et al., equations 1–3](https://arxiv.org/pdf/cond-mat/0407054). Suppose the player chooses uniformly among adjacent moves excluding an immediate undo. Let p be the probability of following **any** shortest route from start s to goal t. Use distances to t to evaluate a recurrence on the shortest-path directed acyclic graph, from the goal outward.

    p(t) = 1
    p(v) = sum of p(w) over neighbors one beat closer to t
           divided by deg(v) − 1, or by deg(s) at the start
    search information = −log₂ p(s)

Degrees come from the full reachable graph. On a shortest prefix, the excluded previous move would lead farther from the goal. The denominator therefore applies regardless of how v was reached. A forced corridor has zero search information even when it takes many beats. For a real device the available gestures and the player's beliefs may be quite different from this random policy.

For a required visit to one state v, the exact extra cost is d(s,v) + d(v,t) − d(s,t). Minimize over all qualifying states when a signal has several realizations. For this rule, t has degree one so a shortest walk from s to a distinct v cannot pass through t. In a more general puzzle, remove terminal states from the prefix search if reaching them ends play. An observer that persists or imposes order requires an augmented state graph.

## 6. Independent oracle for up/down words

At a fixed common height h after a given prefix, let Rᵢ be a bit mask of the possible indices of track i. Initially bit zero alone is set. Let Mᵢ(z) mark all indices of height z. For a beat δ equal to +1 or −1, update each mask by

    Rᵢ′ = ((Rᵢ << 1) OR (Rᵢ >> 1)) AND Mᵢ(h + δ).

If any mask is empty, enter the rejecting sink. Otherwise update h. A word succeeds if all final-index bits are present. The possible tuples are exactly the Cartesian product of the masks. Inductively any chosen predecessor in each factor can be paired with all the others because the common word already fixes the height history.

Breadth-first search of these deterministic mask tuples counts shortest **words** by summing shortest-prefix counts on equal-distance arrivals. Breadth-first search of index tuples counts shortest **routes**. The two distances must agree. A detector that requires several specific headings at once can correlate the indices, invalidating this factorization. Keep the correlations or an explicit joint state in that case.

## 7. Finite experiments

### How many of 220 proposals actually differ?

Take H = 4. Allow 0, 2 or 4 turns, strictly alternating peaks and valleys in {1,2,3}. Enumerate every legal list, retaining the empty one. There are 12 tracks. Form the 220 unordered triples of distinct tracks. Keep the alphabet fixed and compare all successful signed words, including walks that revisit the exit. Direction reversal and start–goal exchange are **not** symmetries in this count.

| Measurement | Result |
|---|---:|
| Distinct remaining track sets after dropping language supersets | 137 |
| Original triples already pairwise incomparable | 85 |
| Incomparable triples by I = 0, 2, 4 | 18, 63, 4 |
| Distinct successful languages among those 85 triples | 39 |
| Distinct successful languages among all 220 triples | **60** |

The first computation minimized the deterministic mask automaton for each triple, then compared the full canonical tables. A cross-check explicitly constructed each index graph, determinized **sets of joint vertices**, and refined all 220 automata together by acceptance and the two successor classes. The 7,121 reachable subset states, including one rejecting sink per model, reduced to 1,806 classes. Exactly 60 classes contained starts. This comparison ignores the hidden multiplicity of index routes.

For a concrete collision, at H = 4 the pair with turn lists (2,1) and (3,1) has the same successful language as one track with turns (2,1,3,1). Both cost 10. Their reachable graphs have 14 and 11 vertices respectively. The pair has one cycle and the single track has none.

### Benchmark with a hidden choice

At H = 5 take A (4,1,4,1,4,3), B (3,2,3,2,3,2), C (3,1,4,1,3,1). Plain escape has 265 reachable vertices, 303 edges and 26 bridges. Its two cyclic regions have (vertices, cycle rank) equal to (10,3) and (230,36). The rest are singletons.

The respective solo lengths are 19, 11 and 19. The three pairs AB, AC and BC need 49, 27 and 37 beats. All three together need 57, giving I = 8. Every optimum has 19, 23 and 19 backward index steps respectively. Six optimal index routes produce only **two** shortest up/down words. Four routes have random-walk probability 1/2,187 each and two have 1/729 each. Their sum is 10/2,187, or about 7.77 bits of search information.

## 8. Adversarial checks for future implementations

| Test | Required outcome |
|---|---|
| Duplicate the track 0,1,2,1,2,3. | Same full language and cost 5. Search information changes from 0 to log₂ 9 because two choice points on the unique shortest index route now each offer three non-undo moves. |
| Compare single tracks (2,1) and (3,2) at H = 5. | Both cost 7 and have zero information. The shortest forward word of either distinguishes the languages. |
| At H = 4 compare the triple (2,1,2,1), (2,1,3,1), (3,1,2,1) with its pairs. | Pairwise incomparable, yet D = 14 and one pair already costs 14. Incomparability is necessary for positive I but insufficient. |
| At H = 4 use (3,1) and (3,2). | The word `+++--++-++` succeeds. `+++-+--+++` fails because the second track needs five further steps after its last visit to level 1. |
| Compare two start-colored graphs formed by adjoining one new start and one new goal, each linked to all six vertices of a triangular prism or of the complete bipartite graph K₃,₃. | The same refinement histograms persist. Removing the distinguished vertices reveals triangles in just one graph. Reject isomorphism. |
| Keep the track geometry but change which station activates a required light. | Compare the observer-augmented games again. The plain language signature alone cannot certify equivalence. |
| Allow a lifted tile to return on its old footprint in [Two Cells](../puzzles/two_cells.md). | The original parity result must fail. An immediate return flips one marked tile in two actions. |

Archive both the successful example and a nearby rejected one. A short distinguishing word, an extra permitted transition or an invariant broken by one edit is often the most useful result for the next design.
