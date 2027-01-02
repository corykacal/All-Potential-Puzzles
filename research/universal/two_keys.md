# Two loose parts are enough

One fixed box, n plates and a fixed comb make every puzzle with n two-place pieces. Only one loose key is exchanged. The theorem is `universal_box` in [UniversalBox.lean](../../proofs/UniversalBox.lean). Lean accepts it without open steps.

## The theorem

For every n there is a closed box with n flat plates and one comb. The plates are the pieces that the player sees. Each plate slides between two places. For every set R of allowed positions there is a key that makes the box into the puzzle R:

- The plates can show a position exactly when it is in R.
- For every k, a play with exactly k plate moves joins two arrangements exactly when R has a route with k moves between the positions that they show. Moves of the comb and the key are free and are not counted.

The box, the plates and the comb are the same for all puzzles. All parts are solids made of unit cubes, every moving part is one connected piece, and the only rule is that two solids never share a cell. Parts slide by whole cells and do not turn.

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

## Size

The proof uses 2ⁿ(n + 1) docks. A list that names each move once has 2ⁿ + n 2ⁿ⁻¹ docks, which is 20 for three plates. The box for three plates then fills about 40 by 22 by 46 cells and makes all 256 puzzles with three two-place pieces.

No kit of this kind stays small. There are 2^(2ⁿ) sets of positions and each needs its own key, so the room needs at least 2ⁿ cells. A box that is built for one puzzle can be much smaller. [PlatesOnRods.lean](../../proofs/PlatesOnRods.lean) gives a size that follows the rules of the puzzle.

## How many loose parts are needed

- None: two solids only exclude pairs of places. Then every rule is about two pieces, and a rule about three pieces is out of reach.
- One: [OneKey.lean](../../proofs/OneKey.lean) works on the claim that one loose part is not enough for a puzzle with seven plates. The step about the plane grid is proved. The theorem about the boxes is unconfirmed.
- Two: always enough, by the theorem above.

## Checks

[check_universal_box.py](../../lab/check_universal_box.py) builds the solids for small n, plays all arrangements and compares them with the puzzle. It also checks that the walls of the box are one piece. The Lean file does not prove that last point.

## Not covered

Turning, friction and clearance are not covered. The key is exchanged with the box open, and the order of assembly is not treated.

## Nearest published work

A web search found no theorem about one fixed set of solids that makes every puzzle when one part is exchanged. The closest results are of three kinds.

- Constraint logic turns formulas into sliding block puzzles of polynomial size ([Hearn and Demaine](https://arxiv.org/abs/cs/0205005)). Every formula gets its own board.
- Mechanical interlocking in old signal boxes blocks levers by notched bars. The rules are changed by exchanging the locks. Only descriptions of such machines were found, not a theorem about what they can express.
- Kinematic studies of puzzle boxes describe given boxes as mechanisms that change their freedom while they are played ([Mechanical Sciences 15, 2024](https://ms.copernicus.org/articles/15/645/2024/)). Only the summary was read.

## Companion claim: nothing is gained by continuous motion

For parts made of unit cubes that only translate, any continuous motion between two grid positions can be replaced by steps in which a group of parts slides one full cell along one axis. Sketch: round every coordinate down. Two cubes that do not overlap are at least one unit apart along some axis, and rounding keeps that. When the rounded position changes, move one axis at a time. Hooked parts need such group steps. [GridMotion.lean](../../proofs/GridMotion.lean) proves the claim, its converse, the hooked example and the case of rectangular blocks, where single parts are enough.

The rounding argument is not new. Abrahamsen and others use it for equal squares in the plane, inside the proof of Lemma 13 of [arXiv 2412.21017](https://arxiv.org/abs/2412.21017), and then order the squares so that one moves at a time. What is added here are parts of any shape and different sizes, three axes and the converse.
