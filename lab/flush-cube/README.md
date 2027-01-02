# Flush Cube

**A finished study. Every judge understood the goal, but too few wanted to pick it up. Its pictures scored 5.9 and then 5.4 out of 10, and a puzzle goes on from 6.**

Three thick plates have slid off the corner of a cube, one along each direction. Push them until every side is flush again and the white heart on the corner is whole.

<img src="start.png" width="49%" alt="A yellow, a blue and a red plate stand out of a dark cube, and the white heart on their corner is broken in three"> <img src="win.png" width="49%" alt="The same cube closed, with the heart whole">

Each plate has one big round knob to push it by. The yellow and the red plate have a maze cut through them. A peg of another plate runs in it and has the colour of that plate, so what holds a plate is always in sight.

Rules, solver, seeded generator and the motion of the parts work on screen. The parts do not print without supports yet, and nothing has been printed.

## Why it stops here

The first form had small pegs behind dark covers and scored 5.9, the mean of two rounds. It was allowed one fix. The new form has the heart as a reward, big knobs, calmer mazes and no covers. Nine fresh judges gave it 5.4, and the old pictures 4.3 in the same round. So the redraw helped, but not enough.

All of them saw the heart and few wanted it. A picture that comes together tells people what to do. It does not make them want to do it.

The judges were language models who looked at pictures, not people with a print in hand ([how the judging works](../../guides/finding_good_puzzles.md#keep-the-judging-fair)).

## What works and can be used again

- **A picture that comes together across three sides.** `art` and `piece` in [flush-cube-mesh.js](flush-cube-mesh.js) take one outline, drawn as the eye sees it along the diagonal of the cube, and cut it into three inlays that run over the edges of three plates. Another outline can replace the heart if it ends blunt where it meets an edge.
- **Starts that pushing inwards never closes.** An inward push always makes less stick out. So one pass through the positions in that order settles every inward sequence exactly, and `scrambles` in [make.js](make.js) throws those starts away. This works for every puzzle whose goal is "everything in".
- **Plates on dovetails, without covers or screws.** Each plate hooks onto two long leaning teeth of the core. One steers and the other only holds the plate down. The whole face stays free for the maze.
- **A friction limit for every place where a hand may push.** `hold` in flush-cube-mesh.js gives it, and the table under [Solid model](#solid-model) shows that knobs are good handles and pegs are not.
- **Mazes of a few straight lanes** that allow no half moves and read at a glance ([The mazes](#the-mazes)).
- **A proof of what a third direction adds** ([What three directions can carry](#what-three-directions-can-carry)).
- **Parts that hold.** For one puzzle (seed 3, level 1) the [shared checker](../engine/check.js) finds that the nine parts go together one by one, that all 78 legal moves are free, and that the solution of 11 pushes wins. All 180 blocked moves are stopped by at least 0.96 mm of plastic, where 0.6 is asked. They include lifting each plate, pulling it sideways and turning it by 8 degrees every way, both flush and as far out as it gets. [test.js](test.js) passes for the rules of all four levels.

## What exists already

Searched in January 2027, most of it before anything was worked out. Each line says what the source gives us.

- **Two stops per bar are always too easy.** With two stops, pair rules are a 2-CNF formula. Lemma 4.3 of [Gopalan, Kolaitis, Maneva and Papadimitriou](https://arxiv.org/abs/cs/0609072) says that two solutions which can reach each other at all can do so by changing each differing variable once. So every bar needs at least three stops.
- **[Oskar's Cube](https://www.instructables.com/Oskars-Cube)** (Oskar van Deventer, 1984) has a maze on each face and one shuttle of three crossed sticks. Three bars that block each other in pairs have exactly the positions of such a cube. What differs here is the body: each coordinate is its own bar, and the goal is a shape.
- **[Maze Burr and Rune Cube](https://puzzleworld.org/runecube.pdf)** (Kagen Sound) carry visible mazes with pegs on the faces of a cube, and neighbouring plates block each other. About 7 cm, 6 to 115 moves. Plates move in two directions each and the goal is to take them off. Players liked seeing the pegs and disliked plates that slip out of place. A [review](https://allardspuzzlingtimes.blogspot.com/2011/06/cocobolo-maze-burr.html) adds that spare plates are stored inside and that cork pads keep the plates quiet. This is the closest relative.
- **[Slidebox](https://puzzles.schwandtner.info/compendium/printview.html)** (Stephan Baumegger, 2023, entry CR249) has pins on six panels that run in the grooves of the next panel. Neighbours are coupled as they are here. The goal is to open the box, which takes 353 moves.
- **[US 6,241,248](https://patents.google.com/patent/US6241248B1/en)** (Stephen Winter, 2001) describes studs on one block that run in channels of the block that touches it, with false paths too. The goal is to take the puzzle apart. What the patent claims was not checked.
- **Grooved board burrs** (Junichi Yananose, [notes on the series](https://www.puzzlemad.co.uk/2019/12/getting-into-groove.html), and Kouki Kusumi's [three piece version](https://www.cs.brandeis.edu/~storer/JimPuzzles/ZPAGES/zzz3PieceKnotGTPBB.html)) couple boards on all three axes with pins and grooves. They come apart, and putting them back is the hard half.
- **[Clive Cube](https://puzzleworld.org/PuzzleWorld/puz/clive_cube.htm)** (Simon Nightingale) has notched rods through a cube that turn and slide. The goal is again to take them out.
- **[Rod logic](https://www.nanomedicine.com/NMI/10.2.1.htm)** and [railway interlocking](https://www.scribd.com/document/588836735/4-Bar-VT-Locking-Assy-Guide) use crossed sliding rods where one blocks another. A lock that depends on two other levers at once needs an extra loose piece there, which fits the limit proved below.
- **[Japanese secret boxes](https://puzzleworld.org/PuzzleWorld/puz/japanese_trick_box.htm)** slide panels in a fixed order, from a handful of moves to over sixty. The order is hidden and mostly a single line.

Searched without a match: a picture that runs across three sides of a cube and is whole only when its plates are flush, a cube that is solved when all its bars are flush, sliders along x, y and z with a maze at each crossing, a theory of which rules three directions of rigid bars can carry, and generators for three-bar mazes.

No product called Flush Cube was found in a quick search, which is no trademark check.

## What three directions can carry

**Only rules between two bars.** Bars that slide without turning are free of each other exactly when every pair is, and whether two bars overlap depends on their two stops alone. So three rigid bars never make a rule that needs all three at once, even when they share a volume as in a burr. Such a rule needs an extra loose piece.

**Every pair has its own maze.** The three pairs of plates meet in three separate squares. Each square holds the maze of one plate and the peg of the next. Any table of forbidden pairs of stops can be made there ([crossbar](../../research/universal/crossbar.md)), and a maze cut right through works when all its walls reach the edge ([windows](../../research/universal/crossbar_windows.md), Theorem 3).

**What the third direction adds.** Two parallel bars feel only their relative position, which is one number. So with three bars in two directions one of the three rules is not free: it sees the difference of two stops, or their sum when the bars stick out on opposite sides. Along x, y and z all three tables are free. One rule that needs the third direction is "no two bars at their middle stop at once":

- In two directions two of the bars are parallel. Put the third bar at an end stop. The parallel bars may then be pushed right around the middle, one after the other, and their relative position takes every value between its extremes.
- The value for middle and middle lies in between, so these two cannot block each other there.
- The third bar cannot block them either, because it must let each of them stand in the middle alone.

**When blind pushing always works.** Suppose every wall is a box cut from a corner of its maze or a whole band of stops. Then pushing bars inwards in any order solves the puzzle. Such tables are closed under the median of three positions, taken bar by bar. Take any path p0, p1, ... home and replace it by r0 = p0, r(i) = median(r(i-1), p(i), home). Each r(i) is allowed and either equals the one before or is one stop closer to home, so no bar ever moves outwards. A puzzle therefore needs a wall that sticks in from the middle of an edge.

## The mazes

Each plate has three to five stops. Stop 0 is flat. A maze is a few straight lanes cut through a plate, and the peg in it belongs to another plate and has its colour. A plate moves as long as a lane leads on for every peg it touches.

**Thin walls, not whole cells.** The first version closed whole squares of a maze. Now every two neighbouring stops are either joined by a lane or parted by a wall. The same number of stops says much more that way: with whole squares closed, three stops never need more than 10 pushes (`limits.js` tries every design), with lanes the maker finds 19.

**No half moves.** While a plate is between two stops, every peg it touches is inside a straight lane that runs along its slide. The sides of that lane hold the other plate. So no plate that touches it can move until it stands at a stop, and a counted push is a real push.

**Few lanes, one tree.** A ring of lanes would cut a loose piece out of the plate, so the lanes of a maze form a tree. Few straight lanes make a maze that reads at a glance, and the maker pays for every lane too many.

**Two mazes are better than three.** With three mazes of five lanes and four stops the maker finds 12 pushes, but only a fifth of the steps offer a choice that leads at least three pushes astray. Two such mazes give 11 pushes and a choice at almost half of the steps. The third plate stays plain.

## Measured

Means of seeds 1 to 6, `node make.js table`. The last column is the first version: three mazes, whole squares, five or six stops.

| Level | Stops | Lanes per maze | Pushes | Positions | Simulated player, median pushes | Steps with a real choice | First version: pushes, real choice |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | 3 | 4.9 | 8 | 23 | 12 | 52% | 10, 78% |
| 1 | 4 | 5.3 | 11 | 38 | 27 | 43% | 17, 68% |
| 2 | 4 | 7.1 | 15 | 53 | 65 | 50% | 23, 66% |
| 3 | 5 | 9.0 | 19 | 103 | 370 | 54% | 26, 53% |

**What calm mazes cost:** a fifth of the pushes at the lowest level and a third above it, and some of the choices on levels 0 to 2. The simulated player needs about half as long on level 0 and 1 and a fifth on level 2. The top level stays hard.

**Pushing inwards only never closes a start that is handed out.** An inward push always makes less stick out, so one pass through the positions in that order settles every sequence exactly. Share of hand scrambles (60 random pushes) that inward pushes can close:

| Level | Any inward pushes, best order and lengths | Each plate as far in as it goes, best order | Random inward pushes | Handed out starts, all three ways |
| --- | --- | --- | --- | --- |
| 0 | 27% | 23% | 16% | 0% |
| 1 | 22% | 14% | 12% | 0% |
| 2 | 16% | 15% | 12% | 0% |
| 3 | 29% | 20% | 17% | 0% |

`scrambles` in make.js throws the easy ones away. `test.js` lets an independent player push inwards at random and as far as possible: it wins now and then on unfiltered scrambles and never on filtered ones. The same player floods every design from the cube and agrees with the solver on all distances.

**Scrambling by hand works but is mild.** After 60 random pushes the cube is typically 5 to 8 pushes from solved.

## Solid model

A cube of 80 mm from nine parts: a dark core, three plates, two pegs and the heart in three pieces. A plate travels 24 mm, which is 8 mm per stop with four stops and 12 mm with three. A new puzzle needs a new yellow and a new red plate. Gaps are 0.35 mm, and 0.5 mm where a jam would spoil the cube: round the pegs and beside the plates.

**Friction.** A plate is steered over 66 mm when it is flush and over 42 mm when it is all the way out. The table gives the largest friction number at which it still slides, by calculation. The aim was 0.6, a rough print. The rule behind it is [two_corner_friction](../../index/known.md#two_corner_friction), extended by the slant of the teeth and by pushes above the sliding plane.

| Where the hand pushes | Flush | 8 mm out | 16 mm out | 24 mm out |
| --- | --- | --- | --- | --- |
| Top of the knob | 1.31 | 1.15 | 0.99 | 0.83 |
| Foot of the knob | 1.63 | 1.44 | 1.24 | 1.04 |
| End of the plate, level with the knob | 2.33 | 2.04 | 1.76 | 1.48 |
| End of the plate, 17.5 mm beside the steering tooth | 0.95 | 0.84 | 0.72 | 0.61 |
| Head of its peg | 0.54 | 0.47 | 0.41 | 0.34 |

So the pegs are signs and not handles: pushed there, a plate can lock in any position.

**The first form** was a cube of 66.5 mm from ten parts, with covers over the mazes and pegs in windows. Its parts print without supports and go together one by one, and all 60 legal pushes are free. Only 240 of 270 forbidden moves were stopped well enough. The rest were tilts and twists, caught by 0.36 to 0.48 mm of plastic where 0.6 is asked. Its dark frame hid the mazes. Two forms before it were dropped as well: bars held by headed pins could be lifted by about 4 mm and the heads hid the maze, and a frame in one piece needs long bridges in every print direction.

## What only a print can show

Whether the plates slide as easily as calculated, whether the 4 mm necks of the pegs survive a hard push, whether the pieces of the heart line up, and whether a stranger with the cube in hand thinks "close it".

## Unfinished

**Next step:** answer what stopped it before touching the parts. Draw one picture in which closing the cube frees something worth having, such as a gem under a lid that opens only when all three plates are home, and have it judged. A gem under the lid lifted [Moonlock](../../guides/finding_good_puzzles.md) from 5.5 to 6.6.

If that picture wins, this is still open:

- **Printing without supports.** This is the one check that fails. Near the bed a tooth of the core juts out 1.8 mm with nothing under it, and at the top two teeth do so by a little over the 1.2 mm allowed. Each plate has a sliver 0.2 mm wide near the corner of the cube. Each piece of the heart has an edge of 12 mm that starts about half a millimetre above the bed.
- **Other gaps, other ways out.** The motion check ran with gaps of 0.35 mm. `node lab/engine/check.js lab/flush-cube 3 --level 1` adds a loose and a tight build. It pulls and turns a plate one way at a time, so a way out that mixes directions is not ruled out.
- **Clicks.** Nothing holds a plate at its stops yet, so it can rest between two of them. The first form had a spring bar that would have been stiff. Calculated, a slit that ends at 20 mm instead of 16 mm brings the push down from 8 to 13 N to about 6 N, and the strain from 0.89% to 0.52%. It then also holds about half as firmly.
- **The corner of the heart.** A narrow gap stays open where its three pieces meet. It shows in the picture of the closed cube.
- **Five stops.** Level 3 has rules and a solver but no parts. In 24 mm of travel its lanes would be parted by walls of 0.2 mm. It needs a larger cube.
- **A test of the parts.** [test.js](test.js) covers the rules only. It should also ask `hold` for every plate and position, with a push on the head of a peg as the case that must fail.
- **More than a maze.** A puzzle has 23 to 103 positions on average, and they are those of Oskar's Cube. Six plates were never tried.
- **Lighter pictures.** The two upright sides of the cube come out dark. Painting every flat side by the way it faces made them about a tenth lighter, but put stripes on the round knobs. Shading that follows the curve would avoid that.
- **Leftovers.** `plates.js` and `sample.json` belong to earlier forms and nothing loads them. Delete both.
