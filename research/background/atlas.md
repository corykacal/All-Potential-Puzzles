# A research program for discovering physical puzzles

**Purpose.** Find a behavior worth playing, then look for several physical machines that can realize it. A successful result is a claim with a reproducible test. A plausible mechanism can still be valuable when a proof fails, if we record the exact escaping motion or hidden assumption.

## Which object should we model?

A twenty-piece packing is a set of fits. A player inserting the last piece needs a path through continuous space. A lock that remembers previous visits needs a history. A player with incomplete information needs a policy. These objects can describe the same toy.

| Object | Question | Concrete representation | Typical missing evidence |
|---|---|---|---|
| Admissible configurations Q | Can the pieces coexist? | Exact cover, inequalities, topology, orientation and contact modes | Fits between grid alignments, deformation |
| Feasible executions Γ | Can the player get there? | Curves in Q with permitted controls, velocities, fields or handling | Rotations between samples, simultaneous moves, reachability from the outside |
| Event records E | What must happen on the way? | Port crossings, contact transitions, signed winding, labelled graph | Skipped events, cheap shortcuts, unnoticed returns |
| Mission M | When does a route count? | Start, acceptance, reset, failures, history automaton, weights | Removal or restart silently allowed |
| Observation O and agency | What can the player guarantee? | Observations, command outcomes, belief sets, uncertainty | An existential route mistaken for a strategy |
| Manufacturing instance | Which of these behaviors survives? | Independent construction, measured allowances, coupons and controlled tests | Compliance, play, adhesion, print direction and handling |

The tuple is a menu of models. For stationary puzzles the relevant execution can be placement of whole pieces. For a knot use an embedding with thickness. For fluid, flexible or magnetically coupled mechanisms, even Q can be infinite-dimensional. No finite state abstraction is assumed to exist for every puzzle. [LaValle's planning framework](https://lavalle.pl/planning/) and [work on abstraction and control refinement](https://arxiv.org/abs/2410.06083) motivate the distinction between motion and control. See [motion](motion.md), [physics](physics.md) and [topology](topology.md) for limitations.

## A testable connection between models

For a proposed experiment specify a set of accepted observable records L, outcomes and a cost. Define a discovery question by giving a relation among several copies of this experiment. Examples include two assemblies of identical pieces, removal of one plate, selectively blocking a passage or changing which player controls an outcome.

Take a reference device A and a proposed hidden extension B whose every successful record also succeeds on A. Let

$$
D_X=\min_{w\in L_X} c(w), \quad
E_{A,B}=\min_{w\in L_A\setminus L_B}c(w)
$$

with infinity for an empty minimum. Assume the same record has the same cost in both devices, minima exist when nonempty, and B is solvable. The disjoint partition of L_A into L_B and the difference gives $D_A=\min(D_B,E_{A,B})$. This produces a practical four-way test.

| Experimental result | What the hidden part does |
|---|---|
| E < D_B | Raises the minimum |
| E = D_B | Removes at least one fastest record while leaving a fastest record |
| D_B < E < ∞ | Preserves **all** fastest records and changes a slower one |
| E = ∞ | Invisible at this interface for successful records |

The third case is a design objective. Maximize the delay E−D_B while controlling the actual cost D_B. Our [census](behavior.md) led to the [36-beat discriminator](../boards/discriminators.md) and [scale law](stretch.md). This transfers to fitting if a record describes a final assignment and to assembly if it describes a sequence of placements. In a hidden-control puzzle a word can denote multiple outcomes. If the player must **force** a distinction, use a policy and an explicit response channel. A failed attempt to execute one path does not establish that all paths fail.

## Independent proof obligations

1. **Projection.** Every allowed execution gives an admissible event trace with the claimed cost relationship. A lower bound survives projection in the right direction.
2. **Realization.** Exhibit a physical motion for a witness, including entry, reset and exit. For equivalence across all records prove lifts for every relevant transition, including the connectors between successive motions. See [the Lean result](lifting.md).
3. **Interaction.** For replacing mechanisms inside larger ones, specify the interface and who resolves each branch. Preserve more information if a housing, observer or scoring rule uses it. See [replacement](replacement.md).
4. **Robustness.** Specify ranges of tolerances and permitted forces. Try the cheapest counterexample first. Keep a clearance calculation, a tessellated mesh, a sliced job and a physical test as distinct levels of evidence.

These obligations can be run in reverse for discovery. A false projection gives an unexpected move. An unreachable fit motivates an assembly challenge. A loss of observability suggests a diagnosis puzzle. A broken clearance assumption can reveal two regimes of play.

## What can be automated

A finite graph with V explicitly listed states and E edges admits unit-cost breadth-first search in O(V+E) time. An n-bit implicit state can describe up to 2ⁿ configurations before adding mission memory. Finding *any* solution, counting solutions, obtaining a shortest witness, verifying an optimum, generating a hard instance and proving historical novelty are different tasks. [Hearn's thesis](https://erikdemaine.org/theses/bhearn.pdf) and [motion-planning gadgets](https://erikdemaine.org/papers/Gadgets_ITCS2020/) give reductions for specified families. They do not classify an individual print. See [complexity](complexity.md).

An agent may propose a rule, select a construction or write an evaluator. A bounded solver must then replay the evidence. Evolutionary searches such as [AlphaEvolve](https://arxiv.org/abs/2506.13131) are relevant when candidate generation is cheap to score. Preserve rejected counterexamples, exact input bounds and the definition of novelty. A large score under one evaluator is a reason to test a second evaluator.

## Research queue

| Try next | Falsifier | How it could become a puzzle |
|---|---|---|
| Find an extension changing shortest route *counts* while preserving all direction words | Bijection of lifts at every branch | Same visible task, different hidden detents |
| Find a new cheapest diagnostic by changing geometric scale | One witness and a matching lower bound over the entire parameter range | A family where swapping a spacer changes the best plan |
| Transfer an invariant from a wire to a sliding mechanism | An unrecorded joint motion crossing two barriers | Two visibly unrelated objects with the same compulsory sequence |
| Search for fits with the same silhouettes and different reachable components | A path through an unseen orientation | A packable object and a decoy fit |
| Replace a forced move by a partial observation | A strategy that ignores the observation with no extra cost | A tactile puzzle that rewards gathering information |

Keep the core mathematical instance independent of the manufacturing profile. An expensive search can supply a compact construction, a certificate or a small list of instances. A local generator can then regenerate one design from the user's parameters, check it and produce parts without contacting a model provider.
