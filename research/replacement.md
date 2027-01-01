# When can one mechanism replace another?

Suppose two latches accept exactly the same sequences of commands on the bench. Can either go into the same puzzle box? That depends on whether the box has to preserve a winning route, the choices after every move, or the number of distinct solutions. These tests extend the [model contract](model_contract.md).

## A latch that passes the bench test and jams in the box

Consider two proposed latches. Both start unlocked for a push. A release finishes the test.

| Latch | Outcome of one push | Available next commands |
|---|---|---|
| P | Normal seat | Left or right release |
| Q | Normal seat | Left or right release |
| Q | Pawl catches | Left release only |

The player chooses **push**. The mechanism determines which seat Q reaches. Assume an unavailable release cannot be issued. If trying it gives feedback or consumes a turn, model that attempt explicitly.

Both latches admit the same completed traces, `push left` and `push right`, and the same prefixes. Even two separate simulations succeed. P can be imitated by Q using the normal seat. Q can be imitated by P because P allows every continuation of either Q seat.

Now install a wall that prevents left release. P always permits completion after the push. Q can jam. Both still admit the winning trace `push right`. If the push is reversible, Q may require a retreat instead of jamming permanently. The question that changed is what can happen **after the same command**. This adapts [van Glabbeek's examples of trace equivalence and deadlock](https://homepages.inf.ed.ac.uk/rvangla/MCS/notes.html).

## A sufficient test for retaining choices

Use a labeled transition graph. Each edge records a command, the ordered interface events and the cost. Each state records the observations, goal and failure flags, and who chooses next. Include any port position, carried part or latch state on which the surrounding assembly can act. Include mission memory when comparing scored missions.

Find **one relation** between the mechanisms that pairs their starts and satisfies all three conditions at every related pair.

1. The state records visible to the player and the assembly agree, as do goal, failure and control ownership.
2. For every edge on the first side, there is an edge on the second with matching command, events and cost, ending in a related pair.
3. The reverse check holds using that very same relation.

This is strong bisimulation with an explicit interface. Q's caught seat would have to match P's normal seat, which permits a right release that the caught seat cannot match. Separate one-way simulations escaped this check by using different relations.

**Why it survives coupling.** Relate the paired components with the same housing state. A housing-only move is available on both sides. A component-only move matches by the relation. A joint move matches because the housing sees the same interface and may take the same transition. In each case the successors remain related. Induction matches finite walks at equal cost and preserves attainable goals, shortest cost and reachable deadlocks.

This argument assumes the housing interacts through the declared interface and combines costs by the same rule. A new gear tooth that hits a rib midway through a turn breaks that assumption even if both endpoint poses fit. Include the relevant swept motion or recheck the combined geometry. Hiding internal turns also needs justification, especially when a mechanism can cycle forever without returning control. See [branching bisimilarity with explicit divergence](https://arxiv.org/abs/0812.3068).

## A possible route and a guaranteed strategy

Giving Q two distinguishable, player-selectable push settings would change the result. The player could select the normal seat. Treating two outcomes of a single push as two controls grants that ability by mistake.

To transfer a guaranteed strategy from a reference puzzle to a replacement, check the following order of choices. For every reference command the strategy may choose, select one implementable command. **Every** possible outcome of that command must match **some** allowed reference outcome with the required observations, cost and related successor. Require at least one outcome for an enabled command. Match every permitted replacement start too. For hidden states the choice must work uniformly across every state consistent with the player's observation history. See [Alur and colleagues on alternating refinement](https://www.cs.huji.ac.il/~ornak/publications/concur98.pdf) and [hidden-state examples](hidden_state.md).

## Counting routes and preserving returns

Strong bisimulation can pair two identical parallel releases with one release. For a one-to-one correspondence of **edge walks from a fixed start**, use a graph map preserving starts, endpoints, observations, edge labels and costs, with a bijection on outgoing edges at each reachable state. Each next edge then has exactly one lift. Induction gives a bijection on walks. This uses the outgoing version of [Boldi and Vigna's graph fibration](https://vigna.di.unimi.it/fibrations/). Decide first whether two parallel passages represent different routes or one command sequence.

Unique lifting still permits two successive visits to the same abstract state to correspond to different physical states. A wheel with one click alternating two hidden faces maps to a single state with one self-loop. Every click sequence lifts uniquely, yet only even lengths restore the original face. Mark that face if reset matters. For a one-to-one match of **all** reachable states, edges and returns, demand a labeled graph isomorphism.
