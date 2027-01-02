# Give Way

*A ring and a cross stand on each other's homes. Swap them.*

A blue slab lies loose in a square frame, one step too small for it, so bare floor shows along two
sides. The slab has four arms that reach out through the frame. Push an arm in and the one across
from it comes out: the whole slab has moved one step. White bars stand on the floor below. You see
them cross the channels and under the windows of the slab.

A yellow ring knob stands on a red home with a cross in it, and a red cross knob stands on a yellow
round home. Shape and colour both say what is wrong.

## How to play

1. Push a knob one step along its channel, or push an arm to move the whole slab one step.
2. The white bars stop the feet of the knobs.
3. When the slab moves, a knob rides along, or you hold it and the slab slides past it.
4. A knob sinks only into the home of its own shape. Lift it to take it out again. Get both down.

Every push can be undone, so any muddle is a fair start, and the solved puzzle is the next one.

## The theorem in the plastic

**Handoff** (`research/departure/handoff.md`): two easy mechanisms that keep resetting each other make one
deep one. Here they are the bars and the pair of knobs. On the board in the pictures
one knob alone gets home in 15 pushes, and two knobs on a floor without bars swap in 8. Put together they
need 28. Take away any one bar and it drops to between 8 and 27.
**Passing bay** (`research/background/rotations.md`): two knobs in one channel can trade places only where a
side channel is open. A bar closes it until the slab moves, and a knob against a bar holds the slab.
So one of them has to give way.

**Why sliding two things at once is no shortcut.** Measure both knobs and the slab in steps, add the
same number between 0 and 1 to all of them, and round down. Every bar and channel still fits after
rounding, because each one only keeps the difference of two of those numbers between two whole
numbers. So any smooth motion gives a legal list of single pushes. That is for parts without play. Real
parts have some, so a computer also searched free motion with room to spare (below).

## Print and assembly

Ten flat parts, PLA, 0.2 mm layers, no supports. At the middle size the frame is 100, 118 or 136 mm
square for 3, 4 or 5 stations a side, and 25 mm high with the knobs. Arms stick out 18 mm on two sides.
The rim prints top face down, everything else as it stands. One colour is enough.

1. Press the frame down onto the plate with the bars, until the bars poke through its floor.
2. Press the two homes into the slab, each with its opening toward the channel.
3. Stand the two feet on the floor, where the start picture shows the knobs.
4. Lower the slab over the feet, with its arms in the slots of the frame.
5. Press the knobs onto the feet: the ring over the home of the cross, the cross over the round home.
6. Press the rim on. Its four pegs close the slots, and nothing can be lifted out any more.

Each arm rides on one small bump in its slot and drops into a dimple at every stop, 0.5 mm deep.
Pressing on a knob also presses the slab onto its bumps, which should keep a pushed knob from
dragging the slab along.

## Checked by computer

- `check.js` with seed 42 says yes on every line. All ten parts print without supports and go together
  with straight pushes. 100 legal moves run free, 300 of 300 blocked moves are stopped, and the weakest
  stop is 1.9 mm. The same holds with every gap 0.15 mm smaller and 0.2 mm larger.
- `check.js --many 5` (five seeds at each level): levels 0, 1 and 2 are good on 5 of 5 boards each, with
  11 to 16, 28 to 31 and 41 to 51 pushes. On level 3 the first 4 boards were good (60 to 62 pushes). The
  run was stopped there, so one board was not checked this way. It takes more than ten minutes and prints
  only at the end.
- Two separate solvers agree on all 30 boards and replay every solution. With the channel to a home
  closed, both say that the swap is impossible.
- Seen from straight above, every bar that could stop a knob shows in a channel or under a window, and
  none stands under a home.
- Free motion: slab and knobs were also moved any way they can go, on a 2 mm grid, with more room than
  the plastic gives: feet 0.5 mm slimmer on every side, and knobs that may overlap by 0.4 mm. On 26 of
  30 boards that is no shorter than the shortest list of pushes. On the other four, stopping the slab
  half way saves one or two pushes. On the eight level 0 boards, twisting
  the slab by up to 9 degrees on the way saved nothing more. Twist is not checked on the larger boards.

| Level | Stations | Fewest pushes | Random play, median |
|---|---|---|---|
| 0 | 3 x 3 | 11 to 16 | 230 to 380 |
| 1 | 4 x 4 | 27 to 32 | 1,200 to 1,800 |
| 2 | 5 x 5 | 41 to 51 | 3,400 to 5,900 |
| 3 | 5 x 5 | 60 to 62 | 3,500 to 5,900 |

Random play never goes straight back to its last 12 places. No board can be won by a player who never
moves a knob away from its home. Nearly every place on a shortest way
offers a real choice, with about four other moves on average. No board has more than two forced places.

A seed picks one of 30 boards, turns or mirrors it, and may trade the two homes.

## Not checked

**Moves at the small and the large size.** There only printing and assembly were checked, on one board
each of levels 0 and 3. The widest part at the large size is 168 mm.

**Nothing has been printed.** How strong the click is, and whether a hard push on a knob still drags the
slab, is a calculation and not a measurement. The slab is a comb of tongues up to three steps long, so
pulling hard on a knob in the middle bends it. On a tilted table the knobs slide by themselves.

**Bars are not in sight from every side.** From a low angle the edge of a window can hide the bar below
it, and an arm can cover a bar until the slab moves. The win picture shows four of the six bars.

## Similar objects

Minotaurus has two pegs and a maze layer that slides left and right. Crossroad Maze has two pegs and
two sliding layers. A pin through moving maze plates goes back to US patent 766118 of 1904. One short
search, reading titles only, showed nothing closer.
