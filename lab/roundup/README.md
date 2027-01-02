# Roundup

Get all the ducks onto the pond. A loose fence of 4 by 4 squares lies on a
board of 6 by 6 squares. Slide the fence one square at a time. A duck stands
still until a wall of the fence reaches it, then it is taken along, and a
pushed duck pushes the next one. The idea and its pictures are in
[the idea folder](../../handoff/object-ideas/roundup/idea.md).

| File | What it does |
| --- | --- |
| `rules.js` | The rules, an exact solver that visits every position, and a text picture |
| `boards.js` | Levels from a seed: `node boards.js`, `node boards.js 3`, `node boards.js 3 17` |
| `floor.js` | The hand calculation for the floor: `node floor.js` |
| `test_rules.js` | Checks the rules against a second version written another way, all 80 boards and the floor sums |

## Levels

Twenty different boards a level, turned and mirrored copies left out. Every
position of every board was visited, and none has a dead end. Random play is
the exact chance that a player who picks every step at random has won within
200 steps.

| Level | Ducks | Shortest solution: least, middle, most | Turns, middle | Places on the way where a step leads away, middle | Positions, middle | Random play wins: least, middle, most |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | 1 | 3, 3, 4 | 2 | 3 | 26 | 100%, 100%, 100% |
| 2 | 2 | 6, 8, 10 | 7 | 8 | 72 | 78%, 96%, 100% |
| 3 | 3 | 9, 16, 20 | 13 | 15 | 310 | 0.55%, 4.7%, 86% |
| 4 | 4 | 16, 22, 28 | 19 | 21 | 942 | 0.0086%, 0.46%, 7.4% |

One duck is always easy: 67,000 random boards with one duck never needed more
than 4 steps. So level 1 teaches the move and the puzzle starts with two
ducks. That level 1 takes under a minute is expected from its length. It has
not been timed with players.

## One print, many levels

Every inner wall is a straight bar that clips into the rim of the fence at one
end. The rim has three places on each side. Bars never touch each other, so no
bar hangs on another. The printed set is three bars of 1 square, two of 2 and
two of 3, and all 80 boards use only these, at most five at a time. A level is
a card with one picture: the bars in the fence, the fence on the board, and
the ducks. The fence lies upside down on the table to be changed, so nothing
on the board has to hold the bars.

## The floor: round dots between the squares

**Result.** A flat floor with a low round dot at every corner of a square,
and a round foot under each duck. This is a hand calculation. Nothing has
been printed or tried.

Known ways come close. A
[game board patent](https://patents.google.com/patent/US5427379) has crossing
grooves and a ball that centres each piece at a crossing (read in summary
only). Dots are the same grid of
lanes with the corners fully rounded, and they need no spring.

**Why not a hollow or a dome.** To slide down to the middle by its weight a
duck needs a slope steeper than the friction angle, 31 degrees at friction
0.6. Pushing it out of a slope of 40 degrees then takes 2.9 times its weight
in every step, against 0.6 on a flat floor, and it lifts the duck while
another one leans on it.

**How the dots work.** A foot fits between two dots with 0.3 mm to spare on
each side, so every step puts the duck back in line across its direction. The
wall that pushes it sets the other direction. If a duck stands out of line
when it has to turn a corner, its round foot meets a round dot and slips in.
The hand on the fence does this, not the weight.

| Part | Size in mm |
| --- | --- |
| Square | 22 |
| Dot | 4.6 across, 1.6 high, upright side |
| Foot of a duck | round, 16.8 across, 1.6 high or a little more, flat below |
| Body between the walls | square, 16.8 |
| Belly above the walls | square, 21.6, from 9 mm up, upright faces |
| Sides of the belly | flat in the middle, then falling back at 12 degrees to rounded corners |
| Walls | 4 thick, from 1.9 to 7.9 above the floor, free ends tapered at 12 degrees |

**How far a duck can be out of line.** The first pushed duck stops at most
0.9 mm too far on and the fourth in a row at most 0.9 mm too far back, when
the fence stops within 0.3 mm of its place. A duck or a wall that passes a
standing duck can move it aside and drag it along. With sides at 12 degrees it
drags it less far than it moves it aside, so the error does not build up.

| Friction | Largest error | Error the dots can take | Push in line, in duck weights | Push at the largest error |
| --- | --- | --- | --- | --- |
| 0.2 | 0.90 | 6.88 | 0.20 | 0.26 |
| 0.3 | 0.90 | 5.11 | 0.30 | 0.45 |
| 0.4 | 0.90 | 3.62 | 0.40 | 0.76 |
| 0.5 | 0.94 | 2.44 | 0.50 | 1.37 |
| 0.6 | 1.05 | 1.56 | 0.60 | 3.86 |

A foot slips past a dot only when it meets it at less than 90 degrees minus
twice the friction angle, because the pushing wall rubs as well. That is 28
degrees at friction 0.6 and gives the third column.

**Why no duck rides up.** The floor is flat and every face that pushes is
upright, so nothing pushes upward. A duck that started to tip forward would
have to slide its back up along the face that pushes it, and friction there
holds it down. At every friction from 0.2 to 0.6 a duck needs less push than
would tip it.

## Fingers

Recommended: accept that a finger can push a duck, as with a maze on paper.
The grips and the card say what to hold, and a player who pushes a duck by
hand only skips the puzzle. A clear cover would have to come off for every new
level, and ducks that no finger can reach could not be set up either.

## Unfinished

- **The fence needs its own click.** The calculation takes for granted that
  the fence stops within 0.3 mm. The plan is one round foot under each grip,
  running between the same dots just outside the rim, and a small spring in
  each grip. This makes the dotted floor 8 squares wide. Nothing is worked out
  for the spring.
- **A duck can also turn.** The sums leave turning out. A duck that is pushed
  off its middle by a passing one turns a little until the next flat push sets
  it straight. How far is not worked out.
- **The clips** that hold a bar to the rim have no sizes. A bar of 3 squares
  reaches 66 mm from one end.
- **No player has tried it,** and there are no printable parts.

**Next step:** print one corner of 3 by 3 squares with dots, two ducks and a
straight wall, and push the ducks round a corner from 1 mm out of line. If
they slip in, size the click of the fence. If they catch, make the foot
smaller before changing anything else.
