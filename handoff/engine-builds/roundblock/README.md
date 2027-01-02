# Flower Bed

**Partial.** Works: printing, assembly, free legal moves and every blocked move, at all levels. Does not work yet: a petal
pushed level on its knob can tip and lock at a friction below 0.6. Next step: a lower petal top and a lower knob.

Two flowers have lost some of their petals. Four petals have rays and four have rings, and they lie
mixed up in the streets between two flower middles and two plain lawns. Slide every petal home.

![Start](start.png) ![Win](win.png)

The start is level 1, seed 102. The empty loops show where petals are missing. Everything that moves has a knob,
and everything that only stands in the way has the colour of the tray.

## How to play

1. Push a petal by its knob along its street. Its flat side stays against its own block.
2. At a corner of that block it swings round like a door. It can turn no other way. The lanes in the floor show every way to go.
3. To change blocks, push it straight over a crossing. The next block then holds it.
4. Win when both flowers have four matching petals. Hedges shut streets and make it harder.

One move is one petal, slid as far as you like.

| Level | Hedges | Fewest moves | Petals away at the start |
|---|---|---|---|
| 0 | none | 4 | 4 |
| 1 | none | 8 | 6 |
| 2 | 3 | 13 | 6 or 7 |
| 3 | 4 | 20 | 6 or 7 |

## The theory in the plastic

- **The half-disc in a corridor.** A half-disc is the simplest answer to the moving sofa problem: it fills a street and still gets round a
  corner, by turning about the corner it leans on. Nothing else turns. So going round keeps a petal's block, and only going straight over a
  crossing changes it. Every route splits into turns about one block and changes of block. That is the split of place and motion in the
  [note on rotations](../../../research/background/rotations.md).
- **`finite_motion_map`**, in the [index of known results](../../../index/known.md): a puzzle of finitely many rigid parts has a finite map, also when
  parts turn. Here the map can be searched in full. A petal has 48 places, and without hedges there are 15.6 million ways to lay eight petals,
  times 70 ways to share out the colours. The fewest moves of every start come from such a search.

## The rule for a solver

The bed is 7 by 7 squares, each one street wide. Blocks cover 2 by 2 squares, streets 2 by 1, crossings 1.
A petal covers two squares in a line and leans on a block beside them. It slides one square if the next one is free
and it still touches a block on that side. When the middle of its flat side is at a corner of its block
it may swing round that corner if the square beyond is free. Stops half way over a crossing count.

## Print and assembly

One board 128 mm square (at the medium size), eight flat loops, two flower middles, two lawns, eight petals, and up to four
hedges at levels 2 and 3. No supports, no glue, no plug. Print the ray middle, its petals and four loops in one colour, the ring
set in another, and the rest in a quiet third one. Hedges print upside down, the rest as they stand. The small and medium sizes fit
one 220 mm plate with all parts (217 by 211 mm at the medium size). The large size takes two.

1. Press the loops into the hollows in the floor, straight side to the middle. They end up 0.1 mm below the floor.
2. Lay the petals in the streets, flat side to a block, and slide them out under the rim.
3. Press the two middles and the two lawns straight down on their posts. Their lips now hold every petal in.
4. Press the hedges, if there are any, into the holes in the floor. A paper clip from below pushes them out again.

A new puzzle needs no new plastic, apart from the hedges the first time you go to level 2 or 3.

Before the first game push each petal back and forth twenty times. Scrape off any lip left by the first layer, and rub candle wax on the
sides and undersides of the petals if they still drag.

## Checked by computer

- `check.js 42` at level 1, medium size: prints without supports, goes together by straight pulls, legal moves run free and every
  blocked move tried is stopped by 2.7 mm of plastic or more, also with every gap 0.15 mm smaller or larger.
  `check.js --many 2` passes at every level.
- `test.js`: a second model written from this page allows exactly the same moves along nine solutions. With the straight way
  over a crossing shut, a start cannot be solved.
- `prove.js`: the second model searches outward from the finished bed and proves every stored start with hedges shortest. The starts without
  hedges come from a full search by the first model, and the second has confirmed three of them.
- Tipping: one petal was shaken at random in all six directions inside the real meshes, at 28 places round a corner, a side crossing and
  the middle crossing. In the medium size with gaps of 0.45 and 0.65 mm, and in the small size with 0.65 mm, it never came out. It rose
  2.7 mm at most. The large size was only tested with an earlier shape that had sharp block corners. With a lip of 1.6 mm in place of 3.3 mm the same test does tip it out. This is a search, not a proof.
- Shortcuts: a full search of a petal's flat positions round the middle crossing, in steps of 0.4 mm and 2 degrees, finds the eight legal ways and
  no other way through. With a gap of 0.6 mm, in steps of 0.3 mm, the same.

## Friction

Dry printed plastic has a friction of about 0.5, and 0.6 at worst. A move jams for good when friction passes its critical value, however
hard you push.

**This is not solved yet.** `friction.js` lets a petal tip as well as slide. It pushes exactly level on top of the knob, 13 mm above the floor of the
street. Then the petal tips under the sloping lips, and all ten moves it tried lock below the wanted 0.6: nine of them at 0.27 to
0.46 and the worst at 0.05. Pressing down at least as hard as you push forward stops the tipping, by
hand calculation only. The next change should be a lower petal top and a lower knob.

The flat sums below leave tipping out. They hold for a finger that presses down. Medium size:

| Move | Push | Critical friction | Before the changes |
|---|---|---|---|
| Straight on | on the knob, or by the petal behind | 1.2 or more | the same |
| Round a corner | on the knob | 0.83 | 0.58, no knob, middle of the petal |
| Round a corner | 1.5 mm nearer to the block than the knob | 0.65 | |
| Caught after turning far too early | on the knob | 0.50 | 0.42 |

- The weakest move is the turn. The round side bears on the kerb ahead, 16 mm from the corner it turns about, so a finger close to the block
  could not turn it. The knob stands 10.7 mm out. Push there. At a friction of 0.5 the turn then takes 2.5 times the push of a free petal.
- A petal can wedge between the corner of its block and the far kerb only if the turn starts more than 2.6 mm too early or too late. It was
  1.6 mm with sharp corners. At an outer corner push on until the petal stops, then swing it. If it does wedge, push it straight on a little.
- To go straight over a crossing, press the knob lightly away from the block. Then the round side follows the far kerb and the petal does not swing.
- A petal behind cannot push one round a corner unless friction is under 0.1, because it pushes right beside the point it turns about. Turn
  each by its own knob. Three in a row can be pushed straight on with about 20 grams.
- Changed for friction: a knob far from the block, block corners of 2.5 mm radius, round petal ends, and a gap of 0.45 mm a side in
  place of 0.35.

## Not checked

Nothing has been printed. The feel, the hold of the pressed parts, wear and play by real people are unknown.

## Similar things

Sliding block puzzles are old, and so are mazes that allow turns one way only. No sliding puzzle with half-disc pieces that turn about the blocks they
lean on turned up in a few short searches, which proves little.
