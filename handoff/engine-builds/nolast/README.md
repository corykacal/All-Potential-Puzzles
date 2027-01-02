# Heartbreak

**Partial.** Works: one heart at each level passes every check at the normal gap. Does not work yet: 5 of 20 hearts fail, mostly
because the moving model pushes one piece through another. Next step: repair the moving model. Set aside for now.

A thick heart lies on the table in three to six shards. Any two neighbours may slide together
perfectly and still be a wrong start. Often there is no last piece: three groups have to close at once,
like a flower.

![Start](start.png) ![Win](win.png)

## How to play

1. Spread the pieces on a table, flat side down. Slide them, never lift them in.
2. A crack opens and closes only along its stitches, the grooves that run across it.
3. If a piece will not go in, two of its cracks want it to move two ways. Open up and try another order.
4. You win when the heart is whole. To start again, pull the cracks open along their stitches.

**The rule to find.** Where three pieces meet, two cracks with parallel stitches mean that the piece they
share goes in last. Three different directions mean that all three go in together.

## The theorem

`research/background/packing.md`: plain convex pieces always let some group slide out, so tabs must do the locking.
Here every crack has one tab from each side, under the other side's roof. `research/puzzles/false_twin.md`: fitting is
not the same as getting there. Here that is a perfect pair that can never become a heart.
`research/puzzles/cage_tolerance.md`: test a lock with loose parts, tilted ones too.

## Print

Every piece prints as it lies, flat side down, without supports. Tabs and sockets have pointed gables, so there
are no bridges. One colour is enough. 16.5 mm thick, 100 mm wide with three pieces, 156 mm with six. Nothing to assemble.

## Checked by computer

**State: close, not finished.** `check.js --many 5` passes 15 of 20 hearts. In three of the others the moving model
pushes one piece through another on a legal move, in one the listed solution names a step the model does not offer, and in one
a wrong push is stopped by only 0.2 mm.

Seed 42. Every level passes `check.js`: prints without supports, legal moves free, all blocked moves stopped. Levels 0
and 3 also pass with parts 0.15 mm fatter and 0.2 mm thinner. Levels 1 and 2 passed that only with an earlier, thinner tab layer.

| Level | Pieces | Joins | Dead ends | Pairs that are a right start | Blocked moves stopped | Weakest stop |
|---|---|---|---|---|---|---|
| 0 | 3 | 1 | 3 of 5 builds | 0 of 3 | 109 of 109 | 1.9 mm |
| 1 | 4 | 2 | 6 of 10 | 1 of 4 | 304 of 304 | 2 mm |
| 2 | 5 | 3 | 19 of 25 | 1 of 6 | 362 of 362 | 1.8 mm |
| 3 | 6 | 4 | 81 of 89 | 2 of 9 | 357 of 357 | 1.7 mm |

`test.js` counts partial builds and dead ends with a second solver (levels 0 to 2). `tilt.cpp` takes the real closed meshes and
tries to work one group out of the last three-way join by shifting, tilting and turning at random. On levels 0 to 2, at gaps of 0.35 and 0.55 mm,
every group stayed trapped within 2.2 mm. An earlier version with a thinner tab layer failed this: one piece tilted out.

## Not checked

Nothing has been printed. No click holds the closed heart: on a table it stays, in the air it can slide open.
The motion test is a random search, not a proof. A small pointed corner can still appear beside the cleft.
The star and the cat outline are built in but were not tested.

## Similar objects

Puzzles whose pieces must all move at once are old. Stewart Coffin made many, and a four-piece
Almost Impossible Heart exists. No claim is made that this is the first flat one ordered by tab direction.
