# Give Way

*Two knobs sit in each other's seats. Swap them.*

A square block of channels lies loose in a frame that is one step too wide for it, so a gap shows
along two sides. A round yellow knob stands on a square red seat and a square red knob stands on a
round yellow seat. Shape and colour both say what is wrong.

## How to play

1. Push a knob one step along its channel, or push the whole block one step.
2. Low walls stand on the floor under the block. They stop the feet of the knobs.
3. When the block moves, a knob rides along, or you hold it and the block slides under it.
4. A knob drops only into the seat of its own shape. Get both down.

Every push can be undone, so any muddle is a fair start and the solved puzzle is the next one.

## The theorem in the plastic

**Handoff** (`research/departure/handoff.md`): two easy mechanisms that keep resetting each other make one deep
one. Here they are the maze and the pair of knobs. On the first level 1 board a single knob gets home in 3
pushes, and two knobs on a floor without walls swap in 8. Put together they need 28.
**Passing bay** (`research/background/rotations.md`): two knobs in one channel can trade places only where a
side channel is open. A wall closes it until the block moves, and a knob against a wall holds the block.

**Why sliding two things at once is no shortcut.** Take the position of both knobs and of the block
in steps, add the same number between 0 and 1 to all of them, and round down. Every wall and channel
still fits after rounding, because each one only limits the difference of two of those numbers to a
range between whole numbers. So any smooth motion gives a legal list of single pushes. This is for
parts without play. Play of a third of a millimetre is small against a 16 mm step.

## Print and assembly

Nine parts, PLA, 0.2 mm layers, no supports. Base, block, two seats, two feet and two knobs print as
they stand, the rim prints top face down.

1. Press the two seats into the block, opening toward the channel.
2. Stand the two feet on the floor of the base, where the start picture shows the knobs.
3. Lower the block over the feet.
4. Press the knobs onto the feet. The round knob goes over the square seat.
5. Press the rim on. Its four pegs hold the block down for good.

The block rests on four small bumps that fit dimples under it. It must climb 0.5 mm to leave a
stop, and its own weight drops it into the next one. Pressing on a knob also presses the block onto
its bumps, which keeps the block from being dragged along.

## Checked by computer

- Two separate solvers agree on the length of every board in the table, and replay every solution.
- With the channel to a seat closed, both say that the swap is impossible.

## Not checked

**Nothing has been printed.** How strong the click feels, and whether a hard push on a knob still
drags the block, is a calculation and not a measurement. A table toy: tipped over, the knobs slide.

## Similar objects

Minotaurus has two pegs and a maze layer that slides left and right. Crossroad Maze has two pegs and
two sliding layers. A pin through moving maze plates goes back to US patent 766118 of 1904.
