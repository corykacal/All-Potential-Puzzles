# Heartmend

**Partial.** Works: the rule, the shapes and the picture of the start and the win. Does not work yet: the full check has not
finished, because its play test is slow here, and there is no click to hold the ring in line. Next step: finish the check,
then add a spring.

A broken heart, cut like a pie into eight uneven slices round a yellow hub. Mend it. One side is red, the other white.

**State: first working shapes. Nothing has been printed.** `check.js` has not finished on it yet, because its play test is too slow here (see Checked).

## Play
1. Turn the ring of slices round the hub.
2. When a crack runs straight across, in line with the cut in the hub, turn one half over.
3. A slice lying over the cut locks the two halves together.
4. You win with one whole heart, red on one side.

Scramble it by playing. Every flip can be undone, so you cannot get stuck.

## The theorem in the plastic
Turns that exist only some of the time: [rotations](../../../research/background/rotations.md) and [weave puzzle](../../../research/puzzles/weave_puzzle.md). With uneven slices a half turn exists only where two cracks face each other. The slice across the cut is the missing turn, and you can see it.

## Depth
Widths in steps of 30 degrees: 1 1 1 2 1 1 2 3. There are 2,400 arrangements, not counting how the heart is held. The hardest needs 20 flips, and only one does. Levels 0 to 3 start 4, 8, 13 and 20 flips away. Level 3 has one start, so seeds differ there only in the turn of the ring.

## Parts and mechanism
32 parts, no supports: 2 hub halves, 1 axle, 2 plugs, 8 red and 8 white half slices, 11 pegs. The heart is 86 x 88 mm and 14 mm thick, the hub 26 mm thick in the middle.

- **Foot and groove.** Each slice has a foot, wide inside and narrow at the mouth, in a groove round the hub. Shoulders are 45 degrees so that the hub prints on its cut face. The collar of the hub lies over the neck of both half slices, so they cannot come apart.
- **Ball.** The middle of the hub is a flattened ball of radius 16 mm. When the halves stand crossed, it covers the open ends of the groove, so no slice can slide out. This is the job of the round flange in a Square-1.
- **Axle.** Two cone heads on a 6 mm neck. It drops into a slot in both halves, and two plugs shut the slot.

**Assembly.** Press each red half to its white half on the pegs. Slide slices 1, 2, 3, 4 and 5 into one hub half from the open end, and 6, 7 and 8 into the other. Put the halves together, drop in the axle from above, and press in both plugs.

## Friction
By hand, not yet measured with `friction.js`.

- **Ring turn.** Finger at 32 mm or more, hook of the foot at about 14 mm with 45 degree shoulders. It would lock only above friction 32 / (14 x 1.41) = 1.6. One slice alone would jam, but the gaps of 0.3 mm between slices stop it from twisting that far.
- **Flip.** Finger at 32 mm or more, faces rub at 16 mm or less. Locks above 2.

Run the ring round twenty times before first play. Wax the feet if it drags.

## Known weak points
- **No click yet.** The ring can stop a little off line. The gaps at the rim add up to about 3 degrees round the whole ring. A spring in the three wide white halves is the next step.
- The axle is small, and it takes every pull between the halves.

## Similar objects
Square-1, its one-layer relatives, and Brain Ball (13 equal slices). Uneven slices and an outline as the goal are what differ here.
