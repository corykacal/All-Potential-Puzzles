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

`research/background/packing.md` keeps two questions apart: does it fit, and is there a way in?
`research/puzzles/false_twin.md` shows that one set of pieces can have both kinds of fit. Here that is the
whole game. Seed 42 on level 2 has 8 finished boxes on paper. Exactly one can be built. The lid is
what rules out the others: take it away and all 8 can be built. So a block that plugs the
hole perfectly can still be the wrong one to keep for last.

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

| Level | Blocks | Fewest slides | Finished boxes on paper | Of those, can be built | Boxes in the table |
|---|---|---|---|---|---|
| 0 | 3 | 4 to 5 | 2 to 18 | 2 to 8 | 17 |
| 1 | 3 | 5 to 6 | 3 to 7 | 1 | 14 |
| 2 | 4 | 6 to 7 | 4 to 8 | 1 | 12 |
| 3 | 4 | 8 to 11 | 2 to 21 | 1 | 25 |

One slide is one block moved any distance in one direction. Lowering a block into the hole counts.
The engine carries a table of searched boxes, found by a separate program. The seed picks one and
turns or mirrors it, which gives up to eight versions of each box. On 7 of the 17 level 0 boxes every finished
box can be built, so there the lid is no trap. From level 1 up there is always a false one.

## What was checked

- **Two solvers.** `test.js` has a second solver that shares no code with the first. For every box in
  the table it lists all finished boxes, tries to build each one, and agrees on all three counts.
- **Real shapes.** On 20 puzzles, five per level, the solution and a sample of other legal slides are free,
  and every blocked push that was tried is stopped by plastic. Seed 42 on level 1 also passes 0.15 mm
  tighter and 0.2 mm looser. Blocked pushes include walls, lid, other blocks, two blocks at once, and
  lowering a block the wrong way round.
- **Free tilting, every box in the table.** A random search moves the blocks any way it likes: slides,
  turns, tilts, and two blocks pushed along together. It knows the windows and the hole in the floor.
  All 273 finished boxes that should be impossible were tried at a gap of 0.35 mm and again at 0.55 mm.
  None came apart. Two other boxes were left out because tilting opened an extra way in, one of them
  only at the wider gap and after 24,000 tries.
- **Is that search good enough?** Each try budget was at least 32,000 and up to 200,000. With a quarter
  of it, the search still took apart all 260 real solutions it was given, at both gaps. In two other
  boxes an exhaustive search shows that quarter turns open an extra way in. The tilt search found one in
  each, and the exhaustive search confirms both.

## What was not checked

- Printing, feel, and how well a finger moves the blocks.
- Play by people. The levels are ordered by slides, and that is a guess at how hard they feel.
- A random search can find a shortcut. It cannot prove that there is none. A shortcut would add a
  second way to win. It would not break the puzzle.
- Gaps wider than 0.55 mm, worn or rounded edges, and plastic that bends. A row of three cubes lying
  in an otherwise empty layer misses a full turn by only about half a millimetre.
- After settling, a stack of four blocks can end about 1 mm below the rim.

## Similar objects

Putting blocks into a box through a small hole is a busy kind of puzzle. [Pack 3](https://cubicdissection.com/collections/packing-puzzles/products/pack-3)
by Osanori Yamamoto has three pieces and a 3 x 3 x 2 box with an odd opening, and asks for the same
thing: no holes to be seen at the opening. In [Wishing Well](https://puzzlemaster.ca/browse/wood/13992-wishing-well/quicklook)
several arrangements fit and only one counts. BurrTools can solve this kind of puzzle. Nothing here
is claimed to be a new kind of object. The generator, which looks for boxes with many paper solutions
and few real ones, is this project's own.
