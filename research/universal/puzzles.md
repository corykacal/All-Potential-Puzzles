# Any puzzle as a box of sliding parts

What is proved about turning a puzzle into a physical object, and what is not.

## What a puzzle is here

A puzzle has finitely many positions, moves from one position to another, a start and a goal. The player knows the position and the rules. Chance, skill and time play no part.

**Example.** Three sliders A, B and C are each in or out, and at least one must be in. That leaves seven positions. A move pushes or pulls one slider. From "only A is in" to "only B is in" takes two moves: push B in, then pull A out. The other order breaks the rule.

A box may have hidden parts, and their moves are not counted. The box and the puzzle are **the same** when

- the box can show exactly the positions of the puzzle, and
- for every number k, the box can be played from one position to another with k visible moves exactly when the puzzle has a solution with k moves, wherever the hidden parts stand.

So hidden parts never block a solution and never give a shortcut. This covers every start and every goal.

## The main theorem

**Every finite puzzle whose moves can all be undone is the same as a closed box of loose solid parts that only slide. No other puzzle is.**

First write the puzzle with pieces that have two places each and rules that name at most three pieces. Helper pieces may be needed. The box has one plate for each two-place piece, helpers included, and one hidden rod for each rule. A table says which position the plates show, and a visible move is a change of that position. One puzzle move may change many things at once, like a turn of the Rubik's Cube. Solutions keep their lengths. One level cut opens the box, and all parts can be laid in from above. The cut also halves every plate, and the halves have to be joined.

The example needs three plates and one rod. The rod only fits where a slider that is in makes room for it. So the last slider that is in cannot be pulled out.

**One-way moves.** Suppose slider A may never come out once it is in. Solid parts that only block each other cannot do this, because every slide can be reversed. One latch is enough. It goes in at any time and comes out only while a button is in. For each N from 3 on, one box with a latch plays every puzzle with at most N positions, after its switches are set. Here the latch is a house rule, and so is leaving the switches alone. A separate proof shows that three small blocks are such a latch if one of them falls whenever it can. That this latch works inside the box is not proved. So the whole box with one falling part is not yet a theorem about solids.

## Variations

- **One box, one exchanged key** (`universal_box`). For each number of two-place sliders there is one box for every choice of allowed positions. Only a loose key is exchanged. A second loose part, the comb, stays. The box for three sliders serves the example and the 255 other choices.
- **One loose part is not enough** (`one_key`) when every push is one step long. Take seven sliders and allow one or two of them to be in. No box with a single loose part, of any shape, is this puzzle. The part would have to stay in one plane, where its routes would cross. With longer pushes one loose bar is enough if it stays level (`punched_card`).
- **Smooth motion and small gaps** (`glide_iff_whole`, `printed_iff_whole`). In the box of plates and rods, smooth sliding of many parts at once reaches no position that single steps miss. This also holds for parts printed slightly too small, if one gap for each moving part and one more add up to less than one cube. Cubes of 10 mm with gaps of 0.4 mm allow 23 moving parts. Moves are not counted here.
- **What it costs.** If g simple logic gates can check the rule for n sliders, 37n + 40g + 19 parts are enough. Some choices of allowed positions need more than 2^n / (3n) short rules, whatever helpers are used. The box with a latch has 3N² + 4N − 8 parts, which is 167 for seven positions. If each rule names only two two-place pieces, even the example is out of reach.

## What is not proved, or only in part

- **Turning.** A rod is thinner than its windows, so a real one can tilt. A written proof says that plates and rods still keep the rules if the box is put together as planned and its gaps are small enough for its size. A rod put in end for end can break a rule. Turning is not treated for the latch or for the exchanged key.
- **Larger gaps.** The allowed gap shrinks as parts are added.
- **The hand.** The box is closed. Nothing says how a player reaches the plates or moves the hidden parts.
- **Friction and force.** They are not in the model.
- **Round trips.** Sliding plates and rods can keep the different round trips of a reversible puzzle apart. Lean checks this for the plates, and the step to the puzzle is a written proof. The latch is not treated.
- **A real object.** No such box has been printed.

## Claims and sources

"Lean" means that a computer checked the proof.

| Claim | Theorem | State |
| --- | --- | --- |
| Short rules give exactly the puzzles whose moves can be undone | `machine_iff_undoable` in [UniversalPuzzle](../../proofs/UniversalPuzzle.lean) | Lean |
| So do boxes of plates and rods | `box_iff_undoable` in [PlatesOnRods](../../proofs/PlatesOnRods.lean) | Lean |
| The box can be put together | `box_opens`, same file | Lean |
| 37n + 40g + 19 parts are enough | `circuit_box`, same file | Lean |
| Smooth sliding and small gaps reach nothing new | `steps_route`, same file, with `glide_iff_whole` and `printed_iff_whole` in [GridMotion](../../proofs/GridMotion.lean) | Lean |
| A latch as a house rule gives one-way moves | `one_latch` in [OneLatch](../../proofs/OneLatch.lean) | Lean |
| Solids alone give none | `one_way_needed`, same file | Lean |
| Three blocks, one falling, are a latch | `falling_latch` in [FallingLatch](../../proofs/FallingLatch.lean) | Lean |
| That latch works inside the box | | open |
| One box, one exchanged key | `universal_box` in [UniversalBox](../../proofs/UniversalBox.lean) | Lean |
| The same box when groups of parts move | `walk_iff_play` in [PrintedBox](../../proofs/PrintedBox.lean) | Lean |
| The same box with printed gaps | | open |
| One loose part fails for pushes of one step | `one_key` in [OneKey](../../proofs/OneKey.lean) | Lean |
| One level bar works for longer pushes | `punched_card` in [its note](punched_card.md) | written proof |
| Rules on two pieces are too weak | `one_of_three_out_of_reach` in [PuzzleLimits](../../proofs/PuzzleLimits.lean) | Lean |
| Some puzzles need very many rules | `some_set_needs_many_rules` in [SwitchCount](../../proofs/SwitchCount.lean) | Lean |
| Round trips stay apart in logic | `every_puzzle_keeps_loops` in [LoopsKept](../../proofs/LoopsKept.lean) | Lean |
| Round trips of sliding plates stay apart | `path_classes` in [PlatePaths](../../proofs/PlatePaths.lean) | Lean |
| So do those of a reversible puzzle | `plate_graph` in [its note](plate_paths.md) | written proof |
| Plates and rods may turn if the gaps are small enough | `plate_turn_gaps` in [its note](plate_turns.md) | written proof |
| Larger gaps, hands, friction | | open |

`box_iff_undoable` and `circuit_box` use results of other Lean files as hypotheses. All these files were also checked together. [Missing pieces](subtheorems.md) gives the gaps in detail, and [earlier work](universal_puzzle_prior.md) names the published results behind these proofs.
