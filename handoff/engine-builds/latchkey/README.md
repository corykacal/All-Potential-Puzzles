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

Printed PLA on PLA is taken as 0.5, and 0.6 at worst. A push above the plate tips the key until the front edge of one
arm and the back edge of the other wedge on the two faces. It slides only while friction is below (width of the
foot) / (2 x height of the push over the middle of the plate). Above that it locks, however hard you push. The weakest
move is a slide across the arms. A rigid body simulation at gap 0.35 mm, with walls on both sides, gave:

| Slide across the arms, pushed at | One finger | Finger and thumb |
|---|---|---|
| the round head, key pushed in | 0.50 | 1.00 |
| the back arm, key pulled out | 0.54 | 0.93 |
| the round head, key pulled out (the wrong side) | 0.32 | 0.54 |

The numbers are the friction at which it locks. "Finger and thumb" is a light hold: 1 N towards the plate and a
moment of 20 N mm that keeps the key upright. Slides along the arms lock at 0.89 or more everywhere.

- **Hold it between finger and thumb.** The head when it is pushed in, the back arm when it is pulled out. Turn the
  lock over for that. You then also see the walls that matter. One finger alone is at the limit in dry PLA.
- **What changed:** the first key had a 9 mm wide foot and a ring standing 30 mm high, and one finger locked it at 0.15.
  Squares of 14 mm now give a foot 13 mm wide. The ring became a flat round head 5.6 mm thick, 0.4 mm above the front
  walls, so it is a low grip and also rests on the walls when the key leans. The back arm stands out 5 mm past the back
  walls and has flat sides. A skirt there is not possible, because it would not fit through the keyhole.
- **A weak spot that stays:** `friction.js` finds places where the end of a back wall lies under the middle of the back
  arm. Pushed there with no hand to keep the key upright it locks at 0.14 to 0.43. It does not model a hand that holds the key level.
- **After printing:** move the key back and forth twenty times and scrape off the lip of the first layer. Candle wax
  helps, but the lock must not need it.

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

Nine parts, PLA, no supports. Print the key, its head and the keyhole rim in one colour and the plates in another.

1. Two plates, flat side down, walls up. One key, lying down. Its round head, top face down. One rim, face down with its three pegs up. Four
   hexagonal pegs, standing. At 3 x 3 stops a plate is 101 x 128 mm. At 4 x 4 stops it is 129 x 161 mm, so **level 3
   takes two or three print beds**.
2. Press the four pegs into the corner posts of the back plate, then press the front plate on, flat sides together.
3. Press the rim into its three holes from the front. Its pegs go through both plates.
4. Press the head onto the stub of the key. Put a drop of glue there if it is loose. Drop the key in through the keyhole,
   teeth first. Turn or slide it and it is captive.

Holes are 6 mm across the flats and peg bodies 5.66 mm, so 0.17 mm loose on each side. Three thin ribs overlap the
hole by 0.1 mm and crush to fit. The shaft prints as a 12 mm bridge, 8.4 mm thick. The
pocket in the head grips its stub with six ribs of the same kind. A new puzzle needs two new
plates. The key, the rim and the pegs fit every puzzle of the same gap.

**Keyhole.** The bright rim has the outline of the key seen from above: a round end and a straight bar. The opening in it goes
right through the lock.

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
