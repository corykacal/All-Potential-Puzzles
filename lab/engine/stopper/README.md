# Stopper

Chunky blocks and a box with a ragged hole. Get every block inside so that the last one fills
the hole and the top is flat under your palm. **Nothing has been printed yet.** Everything below
was checked by computer only.

![start](start.png)
![win](win.png)

## How to play

1. Start with the box empty and the blocks on the table. Hold a block any way you like.
2. Lower it through the hole. Then slide it under the lid. Tip the box, or push with a finger or
   through a window.
3. You win when every block is inside, the hole is filled and nothing sticks out.
4. To reset, turn the box over and work the blocks out again.

## The theorem, and where it is in the plastic

`research/packing.md` keeps two questions apart: does it fit, and is there a way in?
`research/false_twin.md` shows that one set of pieces can have both kinds of fit. Here that is the
whole game. Seed 42 on level 2 has 13 finished boxes on paper. Exactly one can be built. The lid is
what rules out the others: take it away and all 13 can be built. So a block that plugs the hole
perfectly can still be the wrong one to keep for last.

## Print and assembly

| Part | How it prints |
|---|---|
| Box, 57 x 57 x 67 mm | Hole side down, as given |
| Floor | Flat |
| 3 or 4 blocks of 16 mm cubes | As given. Every cube stands on a cube or on the bed |

No supports, and one colour is enough. Longest ceiling 7.2 mm. Press the floor into the open side
of the box for good. Six ribs grip it with 0.12 mm. Add glue there if it comes out loose. That is
the only assembly. The gap between neighbours is 0.35 mm, and every cube edge is cut by 1.3 mm.

A new seed needs a new box and new blocks. The floor stays the same.

## Levels

| Level | Blocks | Fewest slides | Finished boxes that can be built | Boxes in the table |
|---|---|---|---|---|
| 0 | 3 | 4 or 5 | 2 to 8 | 14 |
| 1 | 3 | 5 | 1 | 5 |
| 2 | 4 | 6 or 7 | 1 | 28 |
| 3 | 4 | 8 or 9 | 1 | 9 |

One slide is one block moved any distance in one direction. Lowering a block into the hole counts.
The engine carries a table of searched boxes, found by a separate program. The seed picks one and
turns or mirrors it, which gives up to eight versions of each box. Level 1 has only five boxes so
far, and some of them have a single finished box on paper, so the lid is no trap there.

## What was checked

- **Two solvers.** `test.js` has a second solver that shares no code with the first. It lists every
  finished box, tries to build each one, and agrees on all three counts for 12 puzzles.
- **Real shapes.** Every legal slide is free and every blocked push is stopped by plastic, at the
  normal gap, 0.15 mm tighter and 0.2 mm looser. Blocked pushes include walls, lid, other blocks, two
  blocks at once, and lowering a block that is held the wrong way round.
- **Quarter turns inside the box.** Every box in the table was searched again with quarter turns
  allowed. Only boxes where that adds no new way in were kept.
- **Tilting, a first look only.** A random search moves the blocks freely, with any tilt, at the
  normal gap. It was run on six of the nine level 3 boxes and on four spare boxes that no level uses.
  It took the real solution apart every time, in 0.9 s at most. Their 142 finished boxes that should
  be impossible got half a second each and none came apart. That is less time
  than the slowest success needed, so it is weak evidence.

## What was not checked

- Tilting on levels 0, 1 and 2, and on the other three boxes of level 3.
- Printing, feel, and how well a finger moves the blocks.
- Play by people. The levels are ordered by slides, and that is a guess at how hard they feel.
- Tilting at looser gaps than 0.35 mm, and tilting that needs two blocks to move at once.
- A random search can find a shortcut. It cannot prove that there is none. A shortcut would add a
  second way to win. It would not break the puzzle.
- After settling, a stack of four blocks can end about 1 mm below the rim.

## Similar objects

Putting blocks into a box through a small hole is a busy kind of puzzle. Close relatives are
Pack 3, the packing puzzles of Osanori Yamamoto, and Wishing Well. BurrTools can solve this kind of
puzzle. Nothing here is claimed to be a new kind of object. The generator, which looks for boxes
with many paper solutions and few real ones, is this project's own.
