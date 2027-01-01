# All Potential Puzzles

This project searches for physical puzzles and tests the rules that make them work. A shape can fit perfectly inside a box and still have no assembly sequence. A path can reach the exit and leave a tether wound around two posts. Both mistakes disappear if a solver keeps the right information.

## Where to start

- [Research index](puzzle_model/research/README.md) routes questions to short, topic-specific notes.
- [Model contract](puzzle_model/research/model_contract.md) distinguishes the physical world, the objective, the available information, the proposed build and the evidence for each claim.
- [Relay and Switchback](puzzle_model/README.md) are the original split-ring prototypes. Their design and search code lives in `puzzle_model/`.

## Research highlights

| Candidate | Question | Result under the stated rules |
|---|---|---|
| [False Twin](puzzle_model/research/false_twin.md) | Can the same four solids make two packings? | One separates in pairs. A contact certificate locks the other in the ideal rigid model. |
| [Ferry](puzzle_model/research/ferry.md) | Can a removable key change berths? | Just one of 66 starting packs works. It needs 16 unit slides. |
| [Breakwater](puzzle_model/research/barrier_census.md) | Can a small puck escape while a large one stays trapped after a post disappears? | Four of 196 center-vacant domino tilings pass on the 5×5 board. |
| [Crescent](puzzle_model/research/interaction_search.md) | How much do two extra goals interact on the same tracks? | The individual costs of 75 and 91 rise to 135 when both are required, 26 above the additive prediction. |

These are design studies with explicit assumptions. Search lengths are measured in the events defined by each puzzle. Human difficulty, worldwide originality and physical print performance remain open.

The [MIT license](LICENSE) applies to this project. Linked publications remain their authors' work.
