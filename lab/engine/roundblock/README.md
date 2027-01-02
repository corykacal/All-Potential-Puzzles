# Flower Bed

Two raised blocks are the middles of two flowers. Their eight petals, four with rays and four
with rings, lie mixed up in the streets between four blocks. Bring every petal home.

## How to play

1. Push a petal along its street. Its flat side stays against its own block.
2. At a corner of that block it swings round like a door. It can turn no other way.
3. To change blocks, push it straight over a crossing. The next block then holds it.
4. Win when both raised blocks have four matching petals. Green hedges shut streets and make it harder.

One move is one petal, slid as far as you like. Level 0 needs 4 moves, level 1 needs 8, level 2 needs 13
and level 3 needs 20. All are the fewest possible. The longest start on any board tried needs 26.

## The theorem

A half-disc is the simplest answer to the moving sofa problem: it fills a street and still gets
round a corner, by turning about the corner it leans on. Nothing else turns. So going round keeps
a petal's block, and only going straight over a crossing changes it. That splits every route into turns
about one block and changes of block, the split of place and motion described in `research/rotations.md`.

## Rule for a solver

The town is 7 by 7 squares, each one street wide. Blocks cover 2 by 2 squares, streets 2 by 1, crossings 1.
A petal covers two squares in a line and leans on a block beside them. It slides one square if the next one is free
and it still touches a block on that side. When the middle of its flat side is at a corner of its block
it may swing round it if the square round the corner is free.

## Print and assembly

Board 1, blocks 4, petals 8, hedges up to 4. No supports, no glue, no plug. Hedges print upside down, the rest as they stand.

1. Lay the petals in the streets, flat side to a block, and slide them out under the rim.
2. Press the four blocks straight down on their posts. Their lips now hold every petal in.
3. Press the hedges into the holes in the floor.

A new puzzle needs no new plastic. Move the hedges and slide the petals to the new start.

## Checked by computer

`check.js` at levels 0 and 3, seed 42: goes together by straight pulls, every legal move tried is free, every blocked
move tried is stopped by 2.9 mm or more. `test.js` replays levels 0 to 3 in a second model. It proves the length shortest at
level 0 only. The lengths at levels 1 to 3 come from one full search.

Tipping was tried with a short random shake in all six directions at the middle crossing, on a formula copy of the shapes
and not on the printed meshes. With a 1.6 mm lip the petal came out. With the 3.3 mm lip used here it stayed in, at gaps of
0.35 and 0.55 mm. That is evidence and not a proof.

## Not checked

Nothing has been printed. The builds with fatter and thinner parts and the many-seed run are not done yet. Friction at the corners, the feel of the press fit and wear are unknown.

## Similar things

Sliding block puzzles and rotating mazes are old. No sliding puzzle with half-disc pieces that turn about the blocks they
lean on was found in a short search, which proves little.
