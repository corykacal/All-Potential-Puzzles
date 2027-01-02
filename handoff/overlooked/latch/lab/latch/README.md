# A latch that clicks in and comes out only while a button is pressed

**Unfinished. The plan, the meshes and the forces are checked by a program. Nobody has printed it.**

~~~sh
node lab/latch/latch.js coupon.stl    # all five parts on one plate, 105 x 114 mm
node lab/latch/test.js                # closed meshes, no overlap on allowed moves, a stop on the way back
~~~

A yellow bar slides into the box. Its ramp lifts a rocker, and a printed leaf spring drops the rocker behind the tooth. Pulling the bar now meets a steep face. The button lifts the rocker again. A piece of 1.75 mm filament through a small hole holds the rocker up, so the owner can undo every move. ![The four states, seen from above](latch_plan.png)

| Size | Value |
| --- | --- |
| Travel of the bar | 10 mm |
| Air on each side | 0.35 mm |
| Play before the steep face stops the bar | about 3 mm |
| Strain of the spring | 0.6 % |
| Push to click it in, for a friction number from 0.1 to 0.5 | 0.4 to 1.0 N in PLA, 0.3 to 0.6 N in PETG |
| Push on the button while somebody pulls the bar with 10 N | about 8 N |

`model.js` is the finite model of [PawlLatch.lean](../../proofs/PawlLatch.lean) as a search. It has no test yet.

## Next

1. Test `model.js` against the theorem: good sizes play the puzzle, and each broken size lets a move be taken back.
2. Read the sizes of the drawing off as the four conditions of `PawlLatch.lean`. The play of 3 mm has to be smaller than the free travel of the right row.
3. Test the meshes in three dimensions with parts 0.15 mm fatter and 0.2 mm thinner. So far only the plan was tested, and only at nominal size.
4. Print it, and count clicks until the spring tires.
