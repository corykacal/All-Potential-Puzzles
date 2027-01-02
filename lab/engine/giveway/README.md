# Give Way

*A round knob and a cross stand on each other's homes. Swap them.*

A blue slab lies loose in a bright tray, one step too small for it, so a wide strip of bare floor shows
along two sides. The slab has four arms that reach out through the frame. Push an arm in and the one
across from it comes out: the whole slab has moved one step into the gap. Dark bars stand on the
floor. You see them cross the channel of the slab, and through a window where the slab can cover them.

Each home is a socket in the outline of its own knob. The round yellow knob stands on the red cross
home, and the red cross stands on the round yellow home. Shape and colour both say what is wrong.

## How to play

1. Push a knob one step along its channel, or push an arm to move the whole slab one step.
2. The dark bars stop the feet of the knobs.
3. When the slab moves, a knob rides along, or you hold it and the slab slides past it.
4. A knob sinks only into the home of its own shape. Lift it to take it out again. Get both down.

Every push can be undone, so any muddle is a fair start, and the solved puzzle is the next one.

## The theorem in the plastic

**Handoff** (`research/departure/handoff.md`): two easy mechanisms that keep resetting each other make one
deep one. Here they are the bars and the pair of knobs. On the board in the pictures
one knob alone gets home in 15 pushes, and two knobs on a floor without bars swap in 8. Put together
they need 28. Take away any one bar and it drops to between 8 and 27.
**Passing bay** (`research/background/rotations.md`): two knobs in one channel can trade places only where a
side channel is open. A bar closes it until the slab moves, and a knob against a bar holds the slab.
So one of them has to give way.

**Why sliding two things at once is no shortcut.** Measure both knobs and the slab in steps, add the
same number between 0 and 1 to all of them, and round down. Every bar and channel still fits after
rounding, because each one only keeps the difference of two of those numbers between two whole
numbers. So any smooth motion gives a legal list of single pushes. That is for parts without play. Real
parts have some, so a computer also searched free motion with room to spare (below).

## Print and assembly

Ten flat parts, PLA, 0.2 mm layers, no supports. **It takes two plates of 220 x 220 mm**: bars, frame
and rim on one, all the rest on the other. `GiveWayMesh.plates(parts)` lays out both. One colour is enough.

| Stations | Step, three sizes | Frame |
|---|---|---|
| 3 x 3 | 16, 18, 20 mm | 86 to 102 mm square |
| 4 x 4 | 14, 15.5, 16.5 mm | 92 to 104 mm square |
| 5 x 5 | 12.5, 13, 13.5 mm | 97 to 103 mm square |

It stands 25 mm high with the knobs, and arms stick out one step on two sides. The rim prints top face
down, everything else as it stands.

1. Press the frame down onto the plate with the bars, until the bars poke through its floor.
2. Press the two homes into the slab, each with its opening toward the channel.
3. Stand the two feet on the floor, where the start picture shows the knobs.
4. Lower the slab over the feet, with its arms in the slots of the frame.
5. Press the knobs onto the feet: the round one over the cross home, the cross over the round home.
6. Press the rim on. Its four pegs close the slots, and nothing can be lifted out any more.

Press fits leave 0.17 mm on every side, and three or four thin ribs bite 0.1 mm. Edges that slide past
another part are set back 0.4 mm on the bed. Each arm rides on one
small bump in its slot and drops into a dimple at every stop, 0.5 mm deep. Pressing on a knob also
presses the slab onto its bumps, which should keep a pushed knob from dragging the slab along.

## Checked by computer

- `check.js` with seed 42 says yes on every line. All ten parts print without supports and go together
  with straight pushes. 94 legal moves run free, 306 of 306 blocked moves are stopped, and the weakest
  stop is 1.4 mm. The same holds with every gap 0.15 mm smaller and 0.2 mm larger.
- `check.js --many 5` (five seeds at each level): 20 of 20 boards good. `fast.js` in this folder makes
  these checks several times as fast. With seed 42 the answers were the same with and without it.
- At the small and the large size, one board each of levels 1 and 3 also passes: legal moves are free and
  every blocked move is stopped, by 1.1 mm or more. Looser and tighter prints were not tried there.
- Slopes, measured on the parts of all four levels at all three sizes: no face leans more than 45 degrees
  from upright, apart from specks of less than half a square millimetre on the two homes.
- `test.js`: no two parts overlap in any of 3,886 places on seven builds, over all three sizes. That is
  every place that can be reached. Both plates fit 220 mm, the widest is 213 mm.
- Two separate solvers agree on all 28 boards and replay every solution. With the channel to a home
  closed, both say that the swap is impossible.
- Seen from straight above, every bar beside a channel shows in a channel or under a window.
- Free motion: slab and knobs were also moved any way they can go, on a grid of a ninth of a step, with
  more room than the plastic gives: feet 0.5 mm slimmer on every side, and knobs that may overlap by
  0.4 mm. On all 28 boards, at all three sizes, that is no shorter than the shortest list of pushes,
  also when the slab may twist by up to 9 degrees. A board that fails this is not put in the table.

| Level | Stations | Fewest pushes | Channels | Bars | Random play, median |
|---|---|---|---|---|---|
| 0 | 3 x 3 | 11 to 16 | 4 to 5 | 2 to 4 | 50 to 130 |
| 1 | 4 x 4 | 27 to 32 | 8 to 9 | 5 to 7 | 440 to 630 |
| 2 | 5 x 5 | 41 to 51 | 11 to 15 | 7 to 11 | 1,100 to 3,100 |
| 3 | 5 x 5 | 60 to 62 | 16 to 19 | 12 to 13 | 2,200 to 3,900 |

Random play never goes straight back to its last 12 places. No board can be won by a player
who never moves a knob away from its home.
On a shortest way each place has about three other moves. Channels and bars that change nothing were
taken out, which leaves one clear winding channel with a few side arms.

A seed picks one of 28 boards, turns or mirrors it, and may trade the two homes.

## Not checked

**Nothing has been printed.** How strong the click is, and whether a hard push on a knob still drags the
slab, is a calculation and not a measurement. The slab has tongues between its channels, so pulling hard
on a knob in the middle can bend it. On a tilted table the knobs slide by themselves.

**Bars are not in sight from every side.** From a low angle the edge of a window can hide the bar below
it, and an arm can cover a bar until the slab moves.

## Similar objects

Minotaurus has two pegs and a maze layer that slides left and right. Crossroad Maze has two pegs and
two sliding layers. A pin through moving maze plates goes back to US patent 766118 of 1904. One short
search, reading titles only, showed nothing closer.
