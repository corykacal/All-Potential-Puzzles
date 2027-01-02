# Latchkey

**Get the key out.** A yellow key is stuck in a slot that winds through a flat padlock. It has one arm in front
of the plate and one behind it, both pointing the same way. Low walls stand on both faces. The only way out is
the big raised keyhole.

**Partial.** Works, on the final shape at all three gaps: every part prints, the lock goes together, every legal
move is free and every blocked move is stopped. Held between finger and thumb it no longer jams in the simulation.
Does not work yet: a very loose key (gap 0.6 mm) that leans can skip a few steps on 7 of 8 plates tried, and on one of
them it reached two positions the rule forbids. Next step: trace that and keep only plates that pass `passed.js`.

## How to play

1. Hold the lock in one hand. Slide the key along the slot, turn it a quarter, push it in or pull it out.
2. Pushed in, the front arm must fit between the front walls and the back arm floats clear.
3. Pulled out, the back arm must fit between the back walls and the front arm floats clear.
4. Win: line the key up with the keyhole, both arms over its foot, and it lifts out into your hand.

So a wall on one face is passed by working on the other. Every move can be undone, and nothing can get lost or
stuck. To set it again, drop the key in and work it back between the two arrowheads.

## The exact rule

The plate is N x N squares of 14 mm, N odd. The slot joins all stops but one into a tree. A position is the
square of the shaft, one of four ways to point, and in or out. The arms cover the next square in the way they
point. A slide of one square needs the arm's new square free. A quarter turn needs the corner square and the
new square free. A push or pull needs the arm's square free on the other face. Free means no wall on the face
being worked on. The keyhole covers a stop K0, which is the end of a branch, and the next square K1, and points
down at the one stop without slot. The rim counts as front wall on every square round K0 and K1 but the one
where the slot comes in. The key leaves from K0 pointing at K1, or from K1 pointing at K0. One move is one slide
of any length, one quarter turn, one push or pull, or the final lift.

## Friction

Printed PLA on PLA is taken as 0.5, and 0.6 at worst. A push above the plate tips the key over its foot. It slides
only while friction is below (reach of the foot) / (height of the push over the face it slides on). Above that it
locks, however hard you push. The first design was bad: a 9 mm wide foot and a 30 mm ring gave 0.17 in the middle
of the ring, and 0.11 when the key was pulled out.



| Push | Critical friction, by hand |
|---|---|
| On the bow, key pushed in, low grip | 0.73 |
| The same, middle of the bow | 0.54 |
| On the tip, key pulled out, middle | 0.75 |
| The same, end of the tip | 0.55 |
| Push in or pull out, 5 mm off the shaft | 0.60 |

What changed: squares of 14 mm instead of 10, so the foot is 12 mm wide and reaches as far behind the shaft as to
its sides. The ring became a low oval bow that starts just above the walls. The key got a tip behind the back arm.

- **Where to push:** low on the bow while the key is pushed in. When it is pulled out, turn the lock over and push
  the tip. Each side then works the same way, and you see the walls that matter.
- **Weakest habit:** dragging the bow while the key is pulled out. The face it slides on is then on the far side,
  and it locks at 0.26. A thumb on the bow and a finger on the tip together have no such limit.
- **After printing:** move the key back and forth twenty times, scrape off the lip of the first layer, and rub a
  candle on the faces if it still drags. It must not need the wax.

## Where it comes from

- **Gap rule for rigid parts** ([motion](../../../research/background/motion.md),
  [cage tolerance](../../../research/puzzles/cage_tolerance.md)): two walls on the same square make the plate 16 mm
  thick, and the gap between the arms is 11.8 mm. That square is shut, however the key is held. A wall on one side
  only leaves 11 mm, which fits. That one sum is the whole puzzle.
- **Trees and cuts** ([wire projection](../../../research/puzzles/wire_projection.md)): a slot may branch but never
  close a loop, or a piece of the plate would fall out. So the slot is always a tree and the plate stays in one piece.
  The stop below the keyhole is left solid, or a thin strip there could snap.
- **How it is made hard** ([search design](../../../research/background/search_design.md)): plates come from a local search
  on the graph of positions, as in published work on logic mazes. For people, a longer solution and more junctions each
  make a maze slower to solve ([track census](../../../research/tracks/track_census.md)), so the levels are graded by the
  fewest moves, and every plate keeps about 100 reachable positions.

## Print and build

Eight parts, PLA, no supports. Print the key and the keyhole rim in one colour and the plates in another.

1. Two plates, flat side down, walls up. One key, lying down. One rim, face down with its three pegs up. Four
   hexagonal pegs, standing. At 3 x 3 stops a plate is 101 x 128 mm. At 4 x 4 stops it is 129 x 161 mm, so **level 3
   takes two or three print beds**.
2. Press the four pegs into the corner posts of the back plate, then press the front plate on, flat sides together.
3. Press the rim into its three holes from the front. Its pegs go through both plates.
4. Drop the key in through the keyhole, tip first. Turn or slide it and it is captive.

Holes are 6 mm across the flats and peg bodies 5.66 mm, so 0.17 mm loose on each side. Three thin ribs overlap the
hole by 0.1 mm and crush to fit. The shaft prints as a 12 mm bridge, 8.4 mm thick. A new puzzle needs two new
plates. The key, the rim and the pegs fit every puzzle of the same gap.

**Start mark.** Two arrowheads are cut 0.6 mm into the front. At the start the key is pushed in, its front arm lies
between them and points their way.

## Levels



The last column lets 41 players move at random. An easier level also uses nearer starts on the harder 3 x 3 plates.

## Can a loose key lean its way past a wall?

`lean.js` lets a key with the loosest gap, 0.6 mm, shift, lift, roll, pitch and turn all at once over a whole plate, from
the keyhole to everywhere it can go. A plate passes when the key reaches every position the rule allows, none that it
forbids, and none in fewer single steps than the rule needs.

**Not passed yet.** Two level 2 plates were searched to the end at the new size. The key reached no position that the
rule forbids on either, but it saved 4 of 24 steps on one, and on the other it reached 3 positions sooner than the rule
says. So a loose key can wriggle past a few moves, and where it does so has not been traced. None of the plates in the
list has passed. `passed.js` runs the test on fresh plates, about a minute each.

## Checked by computer

- **Printing:** all five shapes print without supports on a 220 mm bed (longest ceiling 12 mm).
- **Not run yet on the final shape:** `check.js`, `test.js` and the pictures. The first run of `check.js` found both plates
  placed 13.5 mm off, which spoiled its other answers. That is fixed but not run again. `start.png` and `win.png` still show the
  earlier shape.

## Not checked

- Nothing has been printed. The feel, the bridge under the shaft and the grip of the ribs are unknown.
- Which plates a loose key cannot shorten. See above.
- Friction is worked out from flat contact on the real shapes, not measured on a print.
- The key has no click between in and out.

## Relatives

Oskar van Deventer's Hysteresis Key, Keymaze and Free the Key, and Hanayama's Cast Laby and Cast Keyhole.
Cast Laby also has a maze on both sides. Here either side will do, and the player picks which one to use.
