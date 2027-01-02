# Parts that turn, balls and tilting: results waiting to be filed

The library proves that a closed box of sliding blocks can be any finite puzzle whose moves can be undone. That proof left three gaps.

1. Real parts can also turn, tilt and wobble.
2. A one-way move needs a real cause.
3. The size should follow how complicated the rules are, and not how many positions there are.

This folder holds fourteen separate attempts at these gaps. Some are finished and some stopped half way. Nothing was thrown away. The files are laid out with the paths that they should get in the repository.

## The short answer

- **Turning does no harm** in the box of plates and rods, if the gaps are small enough. Its size follows the circuit of the rules. This is a written proof without a second reading ([free_motion_box.md](research/universal/free_motion_box.md)). It is the most important result here. The gap that the proof allows is far too small for a print.
- **Tilting gives one-way moves.** One ball in a sealed maze, tilted in six directions, plays every finite puzzle with one-way moves. This is accepted by Lean. This maze grows with the number of positions. A design with many balls that follows the rules passes all tests on small puzzles and has no proof yet.
- **Identical balls are enough** for every list of short rules, because a ball looks the same after every turn. The logic is accepted by Lean. The drawing in space is a draft.

## How far to trust each item

| Mark | Means |
| --- | --- |
| Lean | The named theorems are accepted by Lean 4.12.0, without `sorry` and without extra axioms. All twelve files were run again after the last edit |
| Written | A complete proof on paper. Nobody has read it a second time |
| Draft | An outline, or a proof with open steps |
| Computed | A program checked small cases. It says nothing beyond them |
| Plan | An idea and a list of steps. Treat it as a conjecture |
| Failed | The attempt did not work |

Searches on the web found no earlier result for the items marked with a star. They were short searches. Known sources are named in the notes.

## Finished results

| Result | Mark | Files | Next step |
| --- | --- | --- | --- |
| The box of plates and rods keeps exactly its plays when every part may slide, turn and tilt at once, for gaps up to 1/(400 (8M + 3N + 9)) of a cell with N plates and M rods * | Written. The last step is in Lean. Sampling of two small boxes found no fault at the proved gap | [free_motion_box.md](research/universal/free_motion_box.md), [SettledPlay.lean](proofs/SettledPlay.lean), [free_motion_box.py](lab/free_motion_box.py) | A second reading of Steps 1 to 3. Then longer crossbars, to allow a gap that can be printed |
| For small gaps the real puzzle moves like the tight one that may touch. A part held in two directions can't turn. A part with two free sliding directions always can * | Written. The limit theorem itself is known. A finite version and a version for connected pieces are in Lean | [small_clearance_limit.md](research/universal/small_clearance_limit.md), [SmallClearance.lean](proofs/SmallClearance.lean), [PerfectFit.lean](proofs/PerfectFit.lean), [small_clearance_limit.py](lab/small_clearance_limit.py) | A second reading. Then a rod guided around a square post, so that the theorem covers the whole box and its loops |
| One ball in a maze of cells plays every finite puzzle, with one-way moves and exact counts, whatever the order of full tilts | Lean. 590 small graphs agree | [OneBallTilt.lean](proofs/OneBallTilt.lean), [one_ball_tilt.py](lab/one_ball_tilt.py) | Slow tilts in all directions, see below |
| Every list of m short rules on n switches is a machine of n + 4m identical balls on private tracks. It shows the same plays in the same order, also when many balls move at once | Lean. 150 random lists agree | [MarbleLogic.lean](proofs/MarbleLogic.lean) part 1, [marble_logic.py](lab/marble_logic.py), [marble_logic.md](research/universal/marble_logic.md) | The drawing in space, see below |
| An object with motions that run both ways and a reading that changes finitely often is the same thing as a graph with two-way moves, with exact counts | Lean for the abstract statement. The step to real solids is an outline | [SolidsArePuzzles.lean](proofs/SolidsArePuzzles.lean), [solids_are_puzzles.md](research/universal/solids_are_puzzles.md) | Write the step to polyhedra, with the published theorems it uses |
| The right meaning of "this object is this puzzle". It is the weakest one that survives when the object is built into a larger one, and it gives exact counts for free * | Lean | [StatementCore.lean](proofs/StatementCore.lean), [right_statement.md](research/universal/right_statement.md) | Use `Implements` and `Exact` as the definitions of the main theorem. Write the long note |
| Solids without a latch lose only traps. Reachable positions and shortest solutions need a hidden counter and nothing more. A bound far below n squared hidden bits would improve Savitch's theorem * | Lean for the first two. Written for the link to Savitch | [one_way_cost.md](research/universal/one_way_cost.md), [OneWayCost.lean](proofs/OneWayCost.lean), [one_way_cost.py](lab/one_way_cost.py) | A second reading of Theorem E |
| Hinged bars with a few stops are every puzzle with short rules, and one looseness serves all puzzles. Without stops not even one move between two positions is possible * | Written, for bars without thickness | [linkage_puzzles.md](research/universal/linkage_puzzles.md) | A second reading. Compare with King's work on linkages with inequalities |

## Partial work

| Item | What stands | What is missing |
| --- | --- | --- |
| **Many balls, tilted, at a size that follows the rules.** One ball walks through a program and the others hold one bit each | Computed: in nine small puzzles, with one-way moves and up to 336,883 states, every order of tilts shows exactly the puzzle. Lean: one lemma, `stay`. [tilt_memory.md](research/universal/tilt_memory.md), [tilt_memory.py](lab/tilt_memory.py), [TiltMemory.lean](proofs/TiltMemory.lean), [raw output](partial/tilt_memory/long_run_output.txt) | In Lean, what happens at the exit of an instruction. Then the theorem for every circuit. Then tilts that stop half way. **This is the best next target**, because it joins one-way moves, small size and balls |
| **Whole puzzles with balls.** Two pictures, a flag and a circuit, 4n + 6g + 2 balls | Computed: 60 random circuits agree. Lean: the flag passes only if the circuit accepts, and the gates can always be cleared ([MarbleLogic.lean](proofs/MarbleLogic.lean) part 2) | In Lean, write a new picture and set the gates. Then the final theorem |
| **Balls in space.** A block with tunnels for the machines above | Draft with hand calculations. [marble_block.md](research/universal/marble_block.md) | The layout of long chains and a proof. The [program](partial/marble_block/marble_block.py) stops with an error in `compile_machine`. Two small helpers lie beside it |
| **A board of turning shafts.** 2n + 2s + 1 shafts for s gates | Lean: every motion is a legal play, and every accepted move has a motion from rest to rest. [TurningOnly.lean](proofs/TurningOnly.lean), [turning_only.md](research/universal/turning_only.md) | Join both halves in one theorem. Find plate shapes inside the allowed bounds. Add the play of the axles. No program exists |
| **Bars held by the housing alone** | Lean: a bar in a snug channel can only turn by a tiny angle (`capture`). Computed: the constants agree and three small crossbars show no fault. [held_by_housing.md](research/universal/held_by_housing.md), [HeldByHousing.lean](proofs/HeldByHousing.lean), [held_by_housing.py](lab/held_by_housing.py) | The full proof for the crossbar. Here the allowed gap does not shrink with the length of the bars, so it may print better than the box of plates and rods |
| **No extra loops at small size** | Lean: the combinatorial half (`classes_bijection`). Computed: small cases agree. [loops_compact.md](research/universal/loops_compact.md), [LoopsCompact.lean](proofs/LoopsCompact.lean), [loops_compact.py](lab/loops_compact.py) | The proof that the construction meets the assumptions H1 to H4 of the Lean file |
| **One ball with slow tilts in every direction** | Computed: a flat valve lets the ball through one way only, over all critical directions. [one_ball_tilt.md](research/universal/one_ball_tilt.md), [notes for the proof](partial/one_ball_tilt/valve_proof_notes.txt) | A proof for the round valve. Its test in space did not finish in 100 seconds, so there is no result |
| **Size equals memory.** A family of puzzles has small mechanisms exactly when its moves can be checked with little memory | Plan. [mechanism_memory.md](research/universal/mechanism_memory.md) | Everything. The hard step is a careful use of Canny's theorem on motion planning |
| **Parts are memory.** How many moving parts a puzzle needs | Plan. [parts_are_memory.md](research/universal/parts_are_memory.md) | Everything |
| **One kit of tiles and coins for all puzzles** | The plain tile has exact numbers. [tile_kit.md](research/universal/tile_kit.md) | A second tile that makes a three-way choice |

## Attempts that failed

- **The chamber of the second tile.** Two numeric searches looked for a chamber that lets one coin choose between three others. The best shape leaves 0.02 of a coin radius of spare room, which is too tight to print. Programs and output are in [partial/tile_kit](partial/tile_kit/).
- **A choice on a track with a fork.** If every track is a line or a fork and balls meet only at its ends, "at least one of three" can't be built, with any number of hidden balls. A track with a ring works. The reason is in [tile_kit.md](research/universal/tile_kit.md) and [marble_block.md](research/universal/marble_block.md), as a draft.
- **A tube filled with balls as a long wire.** The spare room adds up, and after enough tiles the far end doesn't move.
- **A counter without pruning.** A hidden clock that counts moves lets a puzzle without a latch reach wrong positions. Lean has the example (`layered_wrong`).
- **A fast hand.** If the block may be turned while the ball is still falling, no valve without moving parts is one-way.

## For filing

- None of these files exists on the main branch under its name.
- `SettledPlay.lean` repeats some definitions of `PlatesOnRods.lean` and runs alone. So do all other Lean files here.
- New rows are needed in `index/theorems.md`, `index/lean.csv` and `index/dead_ends.md`. The open steps of the table "Partial work" belong in `research/open_questions.md`.
- The short test programs are `lab/test_loops_compact.py` and `lab/test_one_way_cost.py`. Both pass. `held_by_housing.py` takes about 80 seconds and `free_motion_box.py` about 40. `one_ball_tilt.py maze plane` skips the part that did not finish.
