# Flower Bed

Two flowers have lost some of their petals. Four petals have rays and four have rings, and they lie
mixed up in the streets between two flower middles and two lawns. Slide every petal home.

![Start](start.png) ![Win](win.png)

An easy start, with one petal caught half way round a corner, and the finished bed. The empty loops show where
petals are missing. On harder levels other petals cover most of them.

## How to play

1. Push a petal along its street. Its flat side stays against its own block.
2. At a corner of that block it swings round like a door. It can turn no other way.
3. To change blocks, push it straight over a crossing. The next block then holds it.
4. Win when both flowers have four matching petals. Hedges shut streets and make it harder.

One move is one petal, slid as far as you like.

| Level | Hedges | Fewest moves | Petals away at the start | Lazy play: half are done within |
|---|---|---|---|---|
| 0 | 2 | 4 | 3 | 135 moves |
| 1 | 2 | 8 | 6 | 851 moves |
| 2 | 3 | 13 | 6 or 7 | over 2,000 |
| 3 | 4 | 20 | 6 or 7 | over 2,000 |

Lazy play takes any move that brings a petal home and wanders otherwise. A player who only moves at random
did not finish once in 2,000 moves at any level.

## The theorem

A half-disc is the simplest answer to the moving sofa problem: it fills a street and still gets round a corner,
by turning about the corner it leans on. Nothing else turns. So going round keeps a petal's block, and only going straight
over a crossing changes it. Every route splits into turns about one block and changes of block, the split of place
and motion described in `research/background/rotations.md`.

## The rule for a solver

The bed is 7 by 7 squares, each one street wide. Blocks cover 2 by 2 squares, streets 2 by 1, crossings 1.
A petal covers two squares in a line and leans on a block beside them. It slides one square if the next one is free
and it still touches a block on that side. When the middle of its flat side is at a corner of its block
it may swing round that corner if the square beyond is free. Stops half way over a crossing count.

## Print and assembly

One board 128 mm square (at the medium size), eight flat loops, two flower middles, two lawns, eight petals and up to four hedges.
No supports, no glue, no plug. Print the ray middle, its petals and four loops in one colour and the ring set in another.
Hedges print upside down, the rest as they stand. The small and medium sizes fit one 220 mm plate with all parts (217 by 211 mm at the medium size). The large size takes two.
The bed edges of the middles and lawns have a 0.4 mm chamfer, so a bulging first layer cannot rub the petals.

1. Press the loops into the hollows in the floor, straight side to the middle. They end up 0.1 mm below the floor.
2. Lay the petals in the streets, flat side to a block, and slide them out under the rim.
3. Press the two middles and the two lawns straight down on their posts. Their lips now hold every petal in.
4. Press the hedges into the holes in the floor. A pen from below pushes them out again.

A new puzzle needs no new plastic. Move the hedges and slide the petals to the new start.

## Checked by computer

- `check.js 42` at levels 1 and 3, medium size: prints without supports, goes together by straight pulls, legal moves run free and every
  blocked move tried is stopped by 2.7 mm of plastic or more, also with every gap 0.15 mm smaller and 0.2 mm larger.
  Level 1 in the small and large sizes passes too, without the gap changes. `check.js --many 2` passes at every level.
- `test.js`: a second model written from this page allows exactly the same moves along nine solutions. With the straight way
  over a crossing shut, a start cannot be solved.
- `prove.js`: the second model searches outward from the finished bed and proves every stored start shortest.
- Tipping: one petal was shaken at random in all six directions inside the real meshes, at 28 places round a corner, a side
  crossing and the middle crossing, in the medium size with gaps of 0.35 and 0.55 mm and in the small and large sizes with 0.55 mm.
  It never came out. It rose 2 mm at most, over the middle crossing. With a lip of 1.6 mm in place of 3.3 mm the same test does tip
  it out there. This is a search, not a proof. The loops came later. With their hollows left empty, the medium size with the loose gap
  held as well.
- Corner friction, by simple statics: pushed straight on at the middle of the petal it swings round by itself while friction is under 0.6.
  Pushed close to the block the limit is 0.35. A swing begun up to 1.9 mm too early slides itself into line at friction 0.4. Begun earlier, it can wedge
  until the petal is pushed on a little.

## Not checked

Nothing has been printed. The feel, the hold of the pressed parts, wear and play by real people are unknown.

## Similar things

Sliding block puzzles are old, and so are mazes that allow turns one way only. No sliding puzzle with half-disc pieces that turn about the blocks they
lean on turned up in a few short searches, which proves little.
