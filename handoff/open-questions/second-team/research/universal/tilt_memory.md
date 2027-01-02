# A block of loose balls that plays any small-rule puzzle by tilting (draft)

Status: draft. The program [tilt_memory.py](../../lab/tilt_memory.py) builds the blocks of small puzzles and tries every order of full tilts in six directions. In all finished cases the block shows exactly the puzzle, one-way moves included. In Lean there is one lemma (`stay` in [TiltMemory.lean](../../proofs/TiltMemory.lean)): a tilt away from the exit of an instruction changes nothing. There is no proof for all puzzles.

## Claim aimed at

Let a puzzle have positions in {0,1}^n. Let its moves be given by a circuit with s NAND gates that reads the position x and k free choice bits y, and gives a next position x' and a bit "allowed". Then there is a sealed block with at most 4s + 2n + 3 loose balls, all of the same size, such that:

1. Whatever way the block is tilted (six directions, any order, any length), the shown position stays or changes by exactly one move of the puzzle.
2. From every state that the block can reach, every move of the puzzle from the shown position can be made, and the shown position does not change before that move.

No latch is used. The cause of a one-way move is gravity: a ball that has dropped into the middle of a cross corridor and has rolled to its end passes under the hole on the way back.

## The parts

- One ball is the walker. Its place in its own maze is the place in the program.
- Every other ball holds one bit. It lives in its own small H-shaped track: two parallel corridors along x (upper = 0, lower = 1), joined by one shaft in z at the junction x = J. Without the walker a bit ball only runs from end to end of its corridor and passes the junction.
- All tracks are private. Two tubes may come so close that two balls block each other, but too far apart for a ball to change tube. In lattice units: ball diameter 5, tube axes at distance 4 or 3, contact at offsets (3,4) or (4,3), exact contact because 3^2 + 4^2 = 5^2.

## The three contacts

- WRITE 1. The walker starts in a corridor along x and runs to the left end, so all bit balls are at their left ends. It then goes +y next to the upper corridor, ahead of the bit ball. Tilt +x: the walker runs to x = J + 3 and the bit ball is held at the junction. Tilt -z: both fall, the bit ball into the lower corridor. Tilt x: the walker leaves, the bit ball leaves the junction.
- WRITE 0. The same with top and bottom exchanged.
- TEST. The walker runs to the right end of a corridor, so all bit balls are at right ends. It then goes +y and passes 4 below the right end of the lower corridor. If the bit ball is there, the walker stops early. Both stops have their own way out by -x.

The main idea for safety: the place of the walker proves where the bit balls are, because both felt the same tilt.

## Program

The machine has two registers A and B. In the first half of the program A is shown and B is computed from A. In the second half B is shown and A is computed from B. The single tilt with which the walker passes from one half to the other is the move. If the move is not allowed, or the player cancels, the walker goes back to the start of its half. Every use of a wire of the circuit gets its own ball, so each ball has one WRITE 0, one WRITE 1 and one TEST place.

## To do

Simulator, compiler, check of all tilt sequences, tilts that are broken off half way, slow turning through all directions, a formal proof, and a comparison with known results.
