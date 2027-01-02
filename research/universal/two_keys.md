# Two loose parts are enough

One fixed box, n plates and a fixed comb make every puzzle with n two-place pieces. Only one loose key is exchanged. The theorem is `universal_box` in [UniversalBox.lean](../../proofs/UniversalBox.lean). Lean accepts it without open steps.

## The theorem

For every n there is a closed box with n flat plates and one comb. The plates are the pieces that the player sees. Each plate slides between two places. For every set R of allowed positions there is a key that makes the box into the puzzle R:

- The plates can show a position exactly when it is in R.
- For every k, a play with exactly k plate moves joins two arrangements exactly when R has a route with k moves between the positions that they show. Moves of the comb and the key are free and are not counted.

The box, the plates and the comb are the same for all puzzles. All parts are solids made of unit cubes. The walls of the box and every moving part are one connected piece. The only rule is that two solids never share a cell. Parts slide by whole cells and do not turn.

`one_box` in [UniversalPuzzle.lean](../../proofs/UniversalPuzzle.lean) already gives one fixed machine with N² switches for all undoable puzzles on N positions. That theorem is about logic only. Here the parts are solids, only two of them are hidden, and a single part is exchanged.

## The parts

A dock is a pair of positions that are equal or one move apart. Number the docks v = 0, 1, …, V - 1. In the coordinates of the Lean file the plates lie in the layers y = 0, 4, 8, … and slide one cell along x.

- **Plate.** It has one hole for the comb and one hole for the key at each dock that allows its place.
- **Comb.** A rod along y lies in a groove below the plates and carries one tooth for each plate. The comb slides along x. At dock v it can move one cell along y, and this pushes the teeth into the holes of the plates. An arm at the far end ends in a pin.
- **Key.** A sheet at the far end carries one pin for each plate. The key slides along z. At dock v it can move two cells along y, and this pushes its pins into the holes of the plates.
- **Slots.** The sheet has two slots for every dock that shows only positions in R. One lets the key pass a fixed stop on its way in. The other takes the pin of the comb. These slots are the only thing that depends on R.

## Why it works

1. The comb can only leave the plates while the key is pushed in, and the key can only come out while the comb is in. So one of them always holds the plates.
2. The part that holds the plates is in a dock that has slots. So the plates show a position in R.
3. While one part holds the plates, the other one can travel to every dock with slots that shows the same position. Then the two swap roles. So moves of the comb and the key join all arrangements that show the same position.
4. For a legal move of a plate, put both parts in the dock of that move. The plate is then free to slide, and no other plate is.

## Putting it together

Two flat cuts divide the walls into a base, a ring and a lid. Each of these layers is one connected piece. Lay the layers and the loose parts as far apart as you like. Then they can be put together by sliding one solid at a time, and the closed box can show any position in R. This is part of `universal_box`.

The order is easiest to see backwards, starting from the closed box with the comb in a dock and the key pulled back:

1. Lift the lid off. Only the stop of the key hangs down from it.
2. Lift the key out.
3. Slide the comb back by one cell, so that it lets go of the plates. Lift the plates out of their slots.
4. Slide the comb into its dock again. Lift the ring off, then the comb.

So only the lid has to come off when the key is exchanged.

Whether given parts can be put together at all is a hard question in general. Wilson, Latombe and Lozano-Pérez showed that it is NP-complete to decide whether an assembly can be split by sliding ([Two-handed assembly sequencing](https://people.csail.mit.edu/tlp/publications/two-handed-sequencing.pdf), only the summary was read). Here the order of the steps is known in advance.

## Size

The proof uses 2ⁿ(n + 1) docks. A list that names each move once has 2ⁿ + n 2ⁿ⁻¹ docks, which is 20 for three plates. The box for three plates then fills about 40 by 22 by 46 cells and makes all 256 puzzles with three two-place pieces.

No kit of this kind stays small. There are 2^(2ⁿ) sets of positions and each needs its own key, so the room needs at least 2ⁿ cells. A box that is built for one puzzle can be much smaller. [PlatesOnRods.lean](../../proofs/PlatesOnRods.lean) gives a size that follows the rules of the puzzle.

## How many loose parts are needed

- None: two solids only exclude pairs of places. Then every rule is about two pieces, and a rule about three pieces is out of reach.
- One: not enough when every push is one cell long. [OneKey.lean](../../proofs/OneKey.lean) proves it for the puzzle with seven pieces in which one or two are pushed in. Longer pushes change the answer, see [One loose key](../open_questions.md#universal-theorem) among the open questions.
- Two: always enough, by the theorem above.

## Checks

[check_universal_box.py](../../lab/check_universal_box.py) builds the solids for small n, plays all arrangements and compares them with the puzzle. It also checks that the walls of the box and the parts are one piece each, and it takes the box apart step by step.

## Not covered

Turning, friction and clearance are not covered. The box has to be opened to exchange the key. What holds the three layers together, such as screws or a frame, is not treated.

## Nearest published work

A web search found no theorem about one fixed set of solids that makes every puzzle when one part is exchanged. The closest results are of three kinds.

- Constraint logic turns formulas into sliding block puzzles of polynomial size ([Hearn and Demaine](https://arxiv.org/abs/cs/0205005)). Every formula gets its own board.
- Mechanical interlocking in old signal boxes blocks levers by notched bars. The rules are changed by exchanging the locks. Only descriptions of such machines were found, not a theorem about what they can express.
- Kinematic studies of puzzle boxes describe given boxes as mechanisms that change their freedom while they are played ([Mechanical Sciences 15, 2024](https://ms.copernicus.org/articles/15/645/2024/)). Only the summary was read.

## Companion claim: nothing is gained by continuous motion

For parts made of unit cubes that only translate, any continuous motion between two grid positions can be replaced by steps in which a group of parts slides one full cell along one axis. Sketch: round every coordinate down. Two cubes that do not overlap are at least one unit apart along some axis, and rounding keeps that. When the rounded position changes, move one axis at a time. Hooked parts need such group steps. [GridMotion.lean](../../proofs/GridMotion.lean) proves the claim, its converse, the hooked example and the case of rectangular blocks, where single parts are enough.

The rounding argument is not new. Abrahamsen and others use it for equal squares in the plane, inside the proof of Lemma 13 of [arXiv 2412.21017](https://arxiv.org/abs/2412.21017), and then order the squares so that one moves at a time. What is added here are parts of any shape and different sizes, three axes and the converse.
