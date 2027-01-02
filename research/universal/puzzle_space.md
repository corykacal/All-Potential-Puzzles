# The raw parts of all puzzles

A Rubik's Cube, a burr and a maze look different. Underneath, each of them is a map of positions and moves. This page says what such a map is, which few parts make every map, and which combinations of choices no known puzzle seems to use.

## One definition

A **puzzle** is a set of positions, moves between them, a view that says what the player sees of a position, a start and a goal that can be reached. A move may change many things at once. It may be one-way. The set may be infinite. A puzzle that can be built has finitely many positions that matter.

An **object** is the other side: parts with shapes, all the ways to place them without overlap, and whoever moves them. In software terms, the map is the interface and the object is one implementation of it. The same map can have many objects. The Tower of Hanoi has been made of oranges on plates and of [cups of coffee](https://pages.ucsd.edu/~scoulson/203/zhang.pdf).

**The goal needs no special treatment.** An arrangement, an exit and "take it apart" are all a set of positions to reach. One box does all three ([GoalDoor.lean](../../proofs/GoalDoor.lean)). Its door opens exactly when the puzzle is solved, and never earlier.

## When are two puzzles the same?

| They have the same | Meaning | State |
|---|---|---|
| solutions | the same positions can be reached, with the same number of moves | proved for the boxes below |
| ways around | two different ways to solve stay different | proved for parts that slide and reversible moves ([SolidLoops.lean](../../proofs/SolidLoops.lean)) |
| knowledge | the player learns the same from playing | partly proved, for guided parts |
| feel | hands and eyes find them equally hard | no theory |

Everything below is about the first line unless it says otherwise.

## The raw parts

Four kinds of parts make every finite puzzle ([BuildingBlocks.lean](../../proofs/BuildingBlocks.lean), `kit_of_four`). A puzzle with N positions takes at most 2N² + 13N − 16 parts.

| Part | What it does | Where it is found | Without it |
|---|---|---|---|
| **Plate** | is in one of two places | slider, button, pin, flipped tile | there is nothing to move |
| **Blocker** | two plates are never both in | two bolts that want the same space | a ring of five positions can't be made ([RodKinds.lean](../../proofs/RodKinds.lean), `two_kinds`) |
| **Three-way rod** | one of three plates is always in | a bar with three notches | the same ring can't be made |
| **Latch** | goes in freely, comes out only while a button is in | ratchet, pawl, trapdoor with a reset | no move is one-way (`one_way_needed` in [OneLatch.lean](../../proofs/OneLatch.lean)) |

How four parts can be enough: give every position one plate in a left row and one in a right row. The player sees the left row. To make a move, the next position is set in the right row, and the blockers allow only the moves of the puzzle. The latch then goes in, the right row is shown, and the left row catches up in secret. The latch is one part for all one-way moves together.

More is known about the parts:

- **The ring of five is the test.** A kit of rods makes every reversible puzzle exactly when it makes a ring of five positions in which the player has to go all the way round (`ring_decides`). Rules about two parts at a time never make it. This is why a rule that ties three parts together matters so much.
- **The smallest one-way part is a ratchet with three stops** ([SmallestRatchet.lean](../../proofs/SmallestRatchet.lean)).
- **Parts that drop once are weaker.** They are enough exactly when no one-way move lies on a round trip. Peg solitaire on the English board needs 31 of them ([OneTimeParts.lean](../../proofs/OneTimeParts.lean)).
- **Endless puzzles need endless rails.** One rail gives the puzzles along a road of bounded width. Two give every reversible puzzle whose positions can be numbered ([EndlessParts.lean](../../proofs/EndlessParts.lean)).

## What can be translated into what

| From | To | Cost | Where |
|---|---|---|---|
| a move that changes many parts | single slides | hidden slides in between | `UniversalPuzzle.lean` |
| a rule about many parts | rules about three parts | a few hidden parts | `CompactMachine.lean` |
| a short description of the moves | a box whose size follows the description | at most 163 M blocks, with M about N log N for a description of size N | [SmallLatch.lean](../../proofs/SmallLatch.lean) |
| a whole family of puzzles | one box with switches | one switch for every possible move | `OneLatch.lean`, `SwitchCount.lean` |
| a reversible puzzle | a box of loose solid blocks that can be put together | one plate for each piece, one rod for each rule | `PlatesOnRods.lean` |
| smooth sliding | whole steps | none | `GridMotion.lean` |
| rigid parts that turn freely | a finite map | the map can be huge | `finite_motion_map` in [known.md](../../index/known.md) |

The sizes are real but not small. One box of 62,713 blocks is both the Rubik's Cube and the cube whose faces turn clockwise only, depending on its latch (`clockwise_latch`). Nobody would print it. It shows that nothing about the cube is out of reach for sliding blocks.

## The choices of a designer

Each choice can be made on its own, and the theorems say what it costs.

1. **Rules between two parts or three.** Two are not enough for a ring of five or the cube.
2. **Reversible or one-way.** One latch turns one into the other.
3. **What moves:** one part, several linked parts, or the frame.
4. **What is hidden:** nothing, helpers that never matter, or the position itself. Hidden helpers never have to be seen (`BlindPlay.lean`).
5. **Fixed rules, switches, or a card that is exchanged.**
6. **Who moves:** a hand, weight or a spring.
7. **Joints:** slide, turn, loose, hinge or bend. The theorems cover sliding, and turning in part.
8. **The goal:** an arrangement, taking apart, a route or an answer.
9. **Ways around:** whether there are two really different ways between the same positions.
10. **Number of parts.** With 8N − 14 blocks the hardest task can take 2^N − 1 moves ([LongSolutions.lean](../../proofs/LongSolutions.lean)).

## Combinations that seem unused

Each was searched for. "Not found" is weak evidence, because many puzzles are known only from pictures. The tables with links are in [the first](../puzzles/unused_combinations_1.md), [the second](../puzzles/unused_combinations_2.md) and [the third list](../puzzles/unused_combinations_3.md). The first list is unfinished.

- **The river that says no.** Farmer, wolf, goat and cabbage in slots, and the wood itself blocks a wrong crossing. This needs a rule about three parts.
- **A release button on a one-way puzzle.** With the button free, moves are one-way. While it is held, everything can be taken back. It is a practice mode and a reset in one.
- **One object, two puzzles.** One side up it is one-way, turned over it is reversible.
- **The long way round.** A dial with five stops where the last gate opens only after one full round, so that the way counts and not the place.
- **Rewiring that has to be undone.** The player changes what is linked, and the goal asks for the old links.
- **Two people, half a view each.** Each sees one half and moves the other.
- **The sorting hourglass.** Mixed balls, and a few punched cards for the waist. Changing the card is the move.
- **Popper maze.** A ball between a lid and a sheet of rubber domes. A dome pushed through opens one side and blocks the other.

Combinations that looked unused and are not: exchangeable maze cards, buttons of which any two of three may stay down, and school boxes where the answer is what is inside.

## What this does not cover

Turning in large gaps, weight and springs as the mover, hinges and bending, friction, force, and skill. A tilted ball maze has a map, but the difficulty is in the hand. A knotted string has a shape that no finite list of positions describes. Hidden positions with loose parts are only partly understood. How far the theorem has come is in [subtheorems.md](subtheorems.md).
