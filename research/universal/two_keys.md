# Two loose parts are enough

Status: unconfirmed. This is a written construction with a proof sketch. A Lean proof is being written in `proofs/TwoKeys.lean`.

## Claim

Take n pieces that each have two positions, and any set R of legal positions. There is a closed box with n + 2 solid moving parts that is the same puzzle. All parts are made of unit cubes, each part is connected, and the only rule is that two solids cannot overlap. The n plates each have exactly two places. The other two parts are loose keys.

Same puzzle means two things. The plates can show a position exactly when it is in R. For every k, a play with exactly k plate moves joins two arrangements exactly when R has a solution with k moves between the positions that they show. Key moves are not counted.

## Construction

Use unit cells (x, y, z). Write a list of V docks. Each dock v stores a small block of positions: for every plate i it says which of the two places are allowed. Every dock only allows positions in R. Every legal position, and every pair of legal positions one move apart, is allowed by some dock. One dock for each such pair is enough.

- **Plates.** Plate i is one cell thick and fills the chamber x from -1-i to 3V, z from -2 to 4+n-i, y from 3i+1 to 3i+2. It can only slide one cell in y. All chambers have different proportions, so no plate fits in another chamber.
- **Fixed walls.** The layers y = 3i are solid, apart from the slots for the keys.
- **Slots.** Key 1 travels along x in row z = 2 and docks by moving up to row 3. Key 2 travels in row 0 and docks by moving down to row -1. In the fixed walls the dock rows are open only at x = 3v+1.
- **Keys.** A key is a straight rod along y. In chamber i it has a flag to the left at y = 3i+1 and a flag to the right at y = 3i+2.
- **Plate holes.** The travel rows are open for 0 <= x < 3V. In the dock rows, plate i is open at 3v+1. It is open at 3v if dock v allows place 0, and at 3v+2 if dock v allows place 1. So a key can sit in dock v exactly when every plate is in a place that dock v allows.
- **Never both out.** At y = -1 key 1 has a long shelf one cell below its rod and key 2 has one a cell above its rod. Both shelves are at z = 1 when both keys travel, so they would overlap. At least one key is always docked.

## Why it works

1. At least one key is docked, so the plates show a position that some dock allows. That position is in R.
2. If one key is docked, the other can travel to any dock that allows the current position. Then the keys swap roles. So all arrangements that show the same position are joined by key moves alone.
3. For a legal move of plate i, put both keys in a dock that allows both positions. Then the plate can slide.

## How many loose parts are needed

- None: two solids only exclude pairs of places. Then every rule involves two pieces, so a rule about three pieces is out of reach.
- One: a key can only move at right angles to the plates that it locks. Its free space is flat, so a puzzle whose moves cannot be drawn in the plane without crossings should be out of reach. Not proven.
- Two: always enough, by the construction above.

## Not covered

Assembly of the closed box, rotation of parts, friction and tolerance. The number of docks grows with the number of legal positions.

## Companion claim: nothing is gained by continuous motion

For parts made of unit cubes that only translate, any continuous motion between two grid positions can be replaced by steps in which a group of parts slides one full cell along one axis. Sketch: round every coordinate down. Two cubes that do not overlap are at least one unit apart along some axis, and rounding keeps that. When the rounded position changes, move one axis at a time. Hooked parts need such group steps. [GridMotion.lean](../../proofs/GridMotion.lean) covers the claim, its converse, the hooked example and the case of rectangular blocks, where single parts are enough.

The rounding argument is not new. Abrahamsen and others use it for equal squares in the plane, inside the proof of Lemma 13 of [arXiv 2412.21017](https://arxiv.org/abs/2412.21017), and then order the squares so that one moves at a time. What is added here are parts of any shape and different sizes, three axes and the converse.
