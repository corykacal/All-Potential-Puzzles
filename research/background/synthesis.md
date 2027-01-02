# Inverse design with evidence

**Can two mechanisms accept exactly the same successful up/down sequences, yet offer radically different choices to someone handling the pieces?** Yes. In a small track census we found two triples with no track in common. Both have the same unique 12-beat shortest solution. Under a specified random choice rule, the chance of following it differs by a factor of **567**.

This note describes a design method. Sections 1–2 report finite calculations carried out in memory. Sections 3–6 propose a research workflow informed by primary papers. No learned generator, training run, instrumented mechanism or human study is claimed.

## 1. An inverse problem solved by enumeration

Use the synchronized tracks in [Search design](search_design.md). Each track starts at height 0 and ends at 4. Its listed turning heights alternate strictly between peaks and valleys in {1, 2, 3}. Expand each run by unit steps. A player moves every local index one position forward or backward, choosing any combination that raises all heights by one or lowers all by one. Start at all first indices and finish at all last indices.

Allow 0, 2 or 4 turns per track. Choose three different tracks without regard to their order. There are 12 tracks and 220 triples. Call two triples equivalent for this experiment if they accept exactly the same finite up/down words. A word is accepted when at least one joint walk realizing it ends at the goal. Repeated visits are allowed. Treat up and down as distinct fixed symbols.

**Design request.** Among pairs with equal languages and no shared track, maximize the ratio of probabilities of finding a shortest route. Choose uniformly among distinct adjacent index tuples, excluding immediate reversal of the previous edge. The player here can pick individual branches. A controller that can only request up or down is a separate [control problem](control.md).

| Quantity | Triple X | Triple Y |
|---|---|---|
| Turn lists | empty, (2,1), (3,1,3,2) | (2,1,3,1), (2,1,3,2), (3,2) |
| Reachable vertices and undirected edges | 16, 16 | 33, 44 |
| Minimum beats | 12 | 12 |
| Number of shortest index routes | 1 | 1 |
| Success probability in exactly 12 beats | 1/3 | 1/1701 |

The common shortest word is `++-++--++-++`. The extra choices add about 9.15 bits of [search information](https://arxiv.org/pdf/cond-mat/0407054#page=2). This difference concerns random navigation of the index graph. A person can exploit clues or learn from mistakes. The ratio gives no prediction of human solve times.

### Reproduction and limits

1. Build the resting-state graph of each triple by exploring legal moves from the start. Count the goal's incident edges. To compare successful words, determinize reachable sets of tuples under the two directions, retaining the empty rejecting set.
2. Group states by goal acceptance. Repeatedly split groups by the groups reached on up and down until stable. Two start states in the same final group have identical behavior on every finite word. A second calculation factorized each prefix into three masks of possible local indices and compared minimized transition tables. Both methods gave the same answer on every pair of triples.
3. For each triple, compute distances to the goal. Set the goal probability to one. On the shortest-route graph, sum the probabilities of neighbors one step closer, then divide by the full degree minus one, using the full degree at the start. This counts all shortest paths because an immediate reversal cannot be on a shortest path.
4. There were 668 unordered pairs of distinct triples with equal languages. Only 28 had no track in common. Compare larger probability divided by smaller by cross-multiplying integer fractions. Two pairs attained 567. This maximum is specific to the declared 28 pairs and policy.

An easy way to invalidate the experiment is to count only outgoing edges on the shortest-route graph in the denominator. That hypothetical player already knows which moves are optimal.

## 2. Measure leakage before reporting discovery

The same census gives a quantitative warning about random train/test splits. The 220 triples fall into 60 classes under the language test.

| Triples in a class, s | 1 | 2 | 3 | 4 | 5 | 10 | 23 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Number of classes | 18 | 9 | 7 | 10 | 10 | 5 | 1 |

Take 176 training triples and 44 test triples uniformly without replacement. Conditional on a particular test triple in a class of size s, its chance of having **no** classmate in training is

    choose(220 − s, 176) / choose(219, 176).

Weight this expression by s times the number of classes of that size, divide the sum by 220, and subtract from one. The expected overlap is **89.69%**, or **39.46 of 44** test triples. Equivalently, a class avoids training exactly when all its members fall in the test set. Summing s times the probability of this event yields 4.54 test triples with unseen languages.

This is an exact expectation for a hypothetical split, not an observation about any model's training data. It matters for predicting accepted movement sequences. For predicting branching or physical forces, X and Y are deliberately different. Define equivalence for the claim being tested.

### Proposed evaluation protocol

- **New instances.** Assign whole behavioral classes to splits. Keep symmetry copies, regenerated variants and all descendants of a shared generator template together when testing transfer across templates. If several exclusions apply, group connected components of the combined overlap relation. If that leaves too few groups, disclose it and narrow the claim.
- **New rules.** Hold out entire coupling operators, observer types or proof families. A different seed from the same recurrence tests a different question. Check whether a lookup table, a size-only predictor or the nearest known example already solves the task.
- **New evidence.** Freeze generators, ranking criteria and verification conditions before drawing a final challenge set. Keep an audit of how often that set informs edits. Once used to select a candidate it belongs to development. A fresh draw is useful even when every test generated so far is public.

[LiveCodeBench](https://arxiv.org/abs/2403.07974) illustrates chronological collection and [BeyondBench](https://openreview.net/pdf?id=mIKqVWGjwI) illustrates on-demand generation. Either can still produce a familiar behavior. [Oren et al.](https://proceedings.iclr.cc/paper_files/paper/2024/hash/46e624c244cff669223d488defd4e835-Abstract-Conference.html) test memorization of example order under an exchangeability assumption. That is a separate question from the deterministic class overlap measured here.

## 3. Search for mechanisms that cause a chosen effect

Start with a **pair of claims**. Require a property under the intended rules and a measurable change under one specified intervention. For example, [Two Cells](../puzzles/two_cells.md) asks for a packing where only even sets of dots can change on return and a nearby one where every set can change. [Interaction search](../tracks/interaction_search.md) asks whether enforcing two goals together costs more than the sum of their separate penalties.

For two additional requirements A and B on a common world and cost, define the excess

    D(A and B) − D(A) − D(B) + D(neither).

Require all four costs to be finite and independently checked. The reported track example gives 135 − 75 − 91 + 57 = 26 beats. An impossible conjunction is a different result. Mixing action costs, start sets or admissible controls can produce a spurious excess.

| Stage | What a generator may change | What the checker must hold fixed |
|---|---|---|
| Rule synthesis | Local guards, coupling patterns, event markers | Permitted primitives, observation model, objectives and units |
| Instance generation | Track profiles, tile sets, start and goal within the declared domain | Complete successor rules and meaning of a win |
| Counterexample search | A shorter route, a bypass, a failure branch or a competing witness | Original claim and its quantifiers |
| Realization | Dimensions, material, tolerances and orientation | Required action and observation correspondence |

[Smith and Mateas](https://adamsmith.as/papers/tciaig-asp4pcg.pdf) describe declarative design spaces. [Sturtevant and Ota](https://www.cs.du.edu/~sturtevant/papers/sturtevant18epcg.pdf) treat exhaustive and semi-exhaustive generation. [Enigmata](https://papers.neurips.cc/paper_files/paper/2025/hash/058460c719f190500568b341bd06875f-Abstract-Conference.html) pairs procedural puzzle generators with rule-based verifiers. For a small domain, start with a census and test every proposed pruning rule against it.

### Counterexamples as design constraints

For an optical checkpoint, fix the intended alignment. Enumerate cheaper mechanically reachable states, including intermediate permitted orientations. A bad state that displays the target is a concrete counterexample. If the detector accepts whenever all designated points are visible, require at least one designated point to be occluded in that state while keeping all required points open in the intended state. If the detector also rejects extra points, encode that test too. A previously found bypass can be excluded only as long as its state and observation semantics remain valid.

This is an adaptation of [counterexample-guided synthesis](https://people.csail.mit.edu/asolar/papers/Solar-LezamaTBSS06.pdf). Proving uniqueness needs coverage of every competing state. A finite index count suffices only with an argument linking the permitted continuous orientations to those indices. See [Crescent masks](../tracks/crescent.md) and [dial transfer](../tracks/dial_transfer.md).

## 4. Search programs and preserve variety

[FunSearch](https://www.nature.com/articles/s41586-023-06924-6) and the [AlphaEvolve white paper](https://arxiv.org/abs/2506.13131) motivate searching for reusable construction procedures. A local application would evolve a short rule that builds a family of profiles or placements given a size. Score the rule across sizes, including held-out cases, and retain its failures. A single excellent output establishes only that instance.

Use a [MAP-Elites](https://arxiv.org/abs/1504.04909) archive with cells for independent properties such as coupling excess, number of forced crossings and reachability after deletion. [ACES](https://proceedings.neurips.cc/paper_files/paper/2024/hash/7d0c6ff18f16797b92e77d7cc95b3c53-Abstract-Conference.html) targets different kinds of programming puzzles through semantic descriptors. Here the descriptor can be computed from exact graphs. Within each cell prefer a compact witness or a small intervention. Keep counterexamples in a separate collection.

Compare uniform random generation, local mutation and program search under the same number of verifier calls and report elapsed time as well. Count certified behavior classes, unsolved cases, coverage of requested effects and failures on the held-out families. Test whether inserting a forced corridor, copying a redundant track or changing the unit of cost improves the score without achieving the intended effect. Repeated optimization can exploit defects in the evaluator, a concern explored in [Huang's 2026 preprint](https://arxiv.org/abs/2612.35195). The checker, cost function and test partition must remain outside the candidate's control.

## 5. Learn proofs without moving the goal

For each recurring claim, separate the mathematical statement, its hypotheses, the proof and a small counterexample to a tempting stronger version. A useful proof library would pair a path with a lower-bound potential, an impossibility result with a closed set, a symmetry reduction with the action-preserving map, and a hidden-control guarantee with a policy covering every observation.

1. Freeze a statement specifying starts, goals, legal actions, units and quantifiers. Exhibit an admissible instance so contradictory assumptions cannot prove everything.
2. Search for a proof using lemmas grouped by applicability. [LeanDojo](https://arxiv.org/abs/2306.15626) studies premise retrieval and transfer to unfamiliar premises. [Goedel-Prover-V2](https://arxiv.org/abs/2508.03613) combines scaffolded examples and feedback from Lean. A small project can begin with indexed lemmas and failed obligations before considering training.
3. Recheck the proof independently. Inspect the exact theorem and dependencies for admitted claims, extra axioms or a weakened goal. Remove a key assumption and look for a failing example. [Ammanamanchi, Bhat and Biderman, ICML 2026](https://proceedings.mlr.press/v306/ammanamanchi26a.html) document specification and evaluation failures in Lean benchmarks.
4. Verify the bridge to the object separately. A theorem about graph walks cannot establish that a peg stays engaged. A collision-free route cannot establish the absence of shortcuts.

These are proposed checks. The local [Lean file](../../Puzzle.lean) concerns abstract walks and certificates. It does not formalize the new census, a general inverse designer or the mechanics of a print.

## 6. Choose the next physical experiment

Only after selecting the theoretical behavior, compare possible embodiments. [Chen et al.](https://eth-cdl.github.io/publications/2022/CDHIP/) use disassembly graphs to guide interlocking geometry. [Dai et al.](https://arxiv.org/abs/2302.12219) describe certificates for collision-free regions. [Li and Dantam](https://journals.sagepub.com/doi/10.1177/02783649231154674) study separating barriers to certify infeasibility. Connected safe regions can certify a route. An obstacle barrier can rule one out. A gap between sampled safe regions proves neither.

**Proposed experiment.** Before printing a full controller, distinguish three hypotheses for the first double turn of [the control benchmark](control.md). One mechanism always advances both turning tracks. Another advances only C at a BC turn. The third chooses uniformly among the four local outcomes. Approach from indices (3,3,3) with all indices increasing. With the next downward beat, A must return to 2. The first two mechanisms predict (2,4,4) and (2,2,4) respectively. Seeing (2,4,2) rules out both deterministic hypotheses under exact measurement. Repeated identical outcomes cannot prove determinism.

Choose an experiment that separates plausible mechanisms whose differences change the next design decision. With a finite prior and deterministic predictions, sum the products of prior weights over pairs that predict different observations and require different decisions. Divide by test cost, including reset. This is a simple selection heuristic inspired by [equivalence-class determination](https://arxiv.org/abs/1010.3091) and [active exploration of joint dependencies](https://argmin.lis.tu-berlin.de/papers/15-kulick-ICRA.pdf). For noisy observations, record likelihoods and update beliefs. A fixed manufacturing offset can correlate trials, so repeated tests on one print may leave a competing explanation intact.

If evidence conflicts with every candidate, expand the model. Record which motion the experiment actually tested, whether the observer could distinguish the outcomes, and which conclusions remain conditional. The [model contract](model_contract.md) separates these records from the search result.
