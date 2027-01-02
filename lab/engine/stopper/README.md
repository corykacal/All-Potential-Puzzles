# Stopper

Chunky blocks and a box with a ragged hole. Get every block inside so that the last ones fill
the hole, level with the white rim. **Nothing has been printed yet.** Everything below was checked by computer only.

**One box, 15 puzzles.** The box, the rim and the red, yellow and blue blocks are the same at every level. Each
puzzle has its own green block. So the first print has 7 parts, and every further puzzle is one block more.

![start](start.png)
![win](win.png)

## How to play

1. Start with the box empty and the blocks on the table. Hold a block any way you like.
2. Lower it through the hole. Then slide it under the lid: tip the box and tap it. A fingertip or a
   pencil through the hole or a window works too. Push near the middle of the block.
3. You win when every block is inside and the hole is filled, level with the white rim.
4. To reset, turn the box over and work the blocks out again.

## The theorem, and where it is in the plastic

[The packing note](../../../research/background/packing.md) keeps two questions apart: does it fit, and is there a way in?
[False twin](../../../research/puzzles/false_twin.md) shows that one set of pieces can have both kinds of fit. Here that is the
whole game. The level 2 puzzle of seed 7 has 13 finished boxes on paper. Exactly one can be built, because the
lid is in the way of the others. So a block that fills the hole perfectly can still be the wrong one to keep for last.

The packing note also warns that free turning cannot be reduced to a short list of angles. That is why the
false finishes were also attacked with free tilting, and not only with slides.

## Print and assembly

| Part | How it prints |
|---|---|
| Box, 59 x 59 x 65 mm | Hole side down, as given |
| Rim, a white ring round the hole | Top side down, as given |
| Floor | Flat |
| 3 or 4 blocks of 16 mm cubes | As given. Every cube stands on a cube or on the bed |

No supports, one plate. Print the rim in white or another bright colour: it shows the ragged hole from across
the room. In one colour it still reads, because it stands 1.5 mm above the box. Press the rim into
the top and the floor into the open side, both for good. They have 0.17 mm of air on every side, and thin ribs
that bite 0.1 mm. Add glue if one comes out loose. The gap between neighbours is 0.45 mm, and every cube edge is
cut by 1.3 mm.

The green blocks look alike on the bed. Mark each one with its level and seed. The setting "Box 2" leaves the shared box: there every seed is
a new box with its own rim and blocks.

## Friction

Printed plastic on printed plastic is taken as 0.5, and 0.6 at worst. A block jams when its two corners wedge in
their lane. That happens above L / (2 e), where L is how long the block is along the push and e is how far the push
is off the middle of the lane. So a block one cube long and pushed 16 mm off the middle locks at 0.5. More gap
does not cure that. Tipping does: the weight pulls at the middle of the block. Blocks start to
slide at about 30 degrees, and a tap helps.

In the 15 puzzles of the shared box, every slide of the answer can be done by tipping. The weakest one has a critical friction
of 1.5 that way, from the formula above. Nothing ever has to be held in the air: after every step each block rests on
the floor or on other blocks. A push with a finger at the far end of a block can still lock.

What was done: the gap went from 0.35 to 0.45 mm, the puzzles were chosen for the two points above, and the steps and
the page say "tip and tap" first.

## Levels

| Level | Fewest slides | Green blocks to choose from | Finished boxes on paper | Of those, can be built |
|---|---|---|---|---|
| 0 | 5 | 1 | 4 | 1 |
| 1 | 6 | 7 | 2 to 8 | 1 |
| 2 | 7 | 4 | 2 to 15 | 1 |
| 3 | 8 | 3 | 2 to 5 | 1 |

One slide is one block moved any distance in one direction. Lowering a block into the hole counts. The level sets
the number of slides and the seed picks the green block. All blocks are always needed: 4 of them, 6 to 9 cubes each.

"Box 2" uses a table of 68 other boxes, 34 of them with a ragged hole. It has puzzles with 3 blocks and puzzles of up to
10 slides. Both tables were found by separate search programs.

## What was checked

- **Two solvers.** `test.js` has a second solver that shares no code with the first. For every puzzle in
  both tables it lists all finished boxes, tries to build each one, and agrees on all counts. It also checks that
  the 15 puzzles of the shared box have the same hole and the same three blocks.
- **Real shapes.** On 20 puzzles, five per level, the solution and a sample of other legal slides are free,
  and every blocked push that was tried is stopped by plastic. Seed 42 on level 1 also passes at gaps of 0.3 and 0.6 mm.
  Blocked pushes include walls, lid, other blocks, two blocks at once, and lowering a block the wrong way round.
- **Free tilting.** A random search moves the blocks any way it likes: slides,
  turns, tilts, and two blocks pushed along together. It knows the windows and the hole in the floor.
  All 61 false finishes of the shared box were tried at a gap of 0.65 mm, looser than the 0.45 mm that is printed.
  None came apart. The 273 false finishes of the big table were tried at 0.35 and 0.55 mm, with the same result.
- **Is that search good enough?** On the big table each try budget was at least 32,000 and up to 200,000. With a quarter
  of it, the search still took apart all 260 real solutions it was given, at both gaps. In two other
  boxes an exhaustive search shows that quarter turns open an extra way in. The tilt search found one in
  each, and the exhaustive search confirms both.

## What was not checked

- Printing, feel, and how well a finger moves the blocks.
- Play by people. The levels are ordered by slides, and that is a guess at how hard they feel.
- A random search can find a shortcut. It cannot prove that there is none. A shortcut would add a
  second way to win. It would not break the puzzle.
- Gaps wider than 0.65 mm, worn or rounded edges, and plastic that bends. A row of three cubes lying
  in an otherwise empty layer misses a full turn by only about half a millimetre.
- After settling, a stack of four blocks can end about 1 mm below the rim.

## Similar objects

Putting blocks into a box through a small hole is a busy kind of puzzle. [Pack 3](https://cubicdissection.com/collections/packing-puzzles/products/pack-3)
by Osanori Yamamoto has three pieces and a 3 x 3 x 2 box with an odd opening, and asks for the same
thing: no holes to be seen at the opening. In [Wishing Well](https://puzzlemaster.ca/browse/wood/13992-wishing-well/quicklook)
several arrangements fit and only one counts. BurrTools can solve this kind of puzzle. Nothing here
is claimed to be a new kind of object. The generator, which looks for boxes with many paper solutions
and few real ones, is this project's own.
