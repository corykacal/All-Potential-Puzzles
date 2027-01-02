# Flush Cube

A block with bars sticking out of it along all three directions. Push the bars until every face is flat and the block is a perfect cube.

<img src="start.png" width="49%" alt="A dark cube with a blue, a yellow and a red plate sticking out of three faces"> <img src="win.png" width="49%" alt="The same cube with every plate flat">

Three plates lie on the block, one along each direction. Each has a maze cut through it and a peg that runs in the maze of the next plate. Look through the windows to see what holds a plate.

**Status:** concept study. Rules, solver, seeded generator and a first solid model work on screen. One digital check still fails (see below) and nothing has been printed.

## What exists already

Searched before any of this was worked out, in January 2027. Each line says what the source gives us.

- **Two stops per bar are always too easy.** With two stops, pair rules are a 2-CNF formula. Lemma 4.3 of [Gopalan, Kolaitis, Maneva and Papadimitriou](https://arxiv.org/abs/cs/0609072) says that two solutions which can reach each other at all can do so by changing each differing variable once. So every bar needs at least three stops.
- **[Oskar's Cube](https://www.instructables.com/Oskars-Cube)** (Oskar van Deventer, 1984) has a maze on each face and one shuttle of three crossed sticks. Three bars that block each other in pairs have exactly the positions of such a cube. What differs here is the body: each coordinate is its own bar, and the goal is a shape.
- **[Maze Burr and Rune Cube](https://puzzleworld.org/runecube.pdf)** (Kagen Sound) carry visible mazes with pegs on the faces of a cube, and neighbouring plates block each other. About 7 cm, 6 to 115 moves. Plates move in two directions each and the goal is to take them off. Players liked seeing the pegs and disliked plates that slip out of place.
- **Grooved board burrs** (Junichi Yananose, [notes on the series](https://www.puzzlemad.co.uk/2019/12/getting-into-groove.html), and Kouki Kusumi's [three piece version](https://www.cs.brandeis.edu/~storer/JimPuzzles/ZPAGES/zzz3PieceKnotGTPBB.html)) couple boards on all three axes with pins and grooves. They come apart, and putting them back is the hard half.
- **[Clive Cube](https://puzzleworld.org/PuzzleWorld/puz/clive_cube.htm)** (Simon Nightingale) has notched rods through a cube that turn and slide. The goal is again to take them out.
- **[Rod logic](https://www.nanomedicine.com/NMI/10.2.1.htm)** and [railway interlocking](https://www.scribd.com/document/588836735/4-Bar-VT-Locking-Assy-Guide) use crossed sliding rods where one blocks another. A lock that depends on two other levers at once needs an extra loose piece there, which fits the limit proved below.
- **[Japanese secret boxes](https://puzzleworld.org/PuzzleWorld/puz/japanese_trick_box.htm)** slide panels in a fixed order, from a handful of moves to over sixty. The order is hidden and mostly a single line.

Searched without a match: a cube that is solved when all its bars are flush, sliders along x, y and z with a maze at each crossing, a theory of which rules three directions of rigid bars can carry, and generators for three-bar mazes.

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

A cube of 66.5 mm from ten parts in four shapes: an inner block, three covers, three plates and three pegs. The pegs go in last through the windows. They are meant to keep the plates from falling out, which still needs its own test. A new puzzle needs three new plates.

`node lab/engine/check.js lab/flush-cube 1 --level 1 --quick 1` says:

- Yes: every shape prints without supports, and the parts go together one by one.
- Yes: all 60 legal pushes are free and the solution wins.
- **No:** 240 of 270 forbidden moves are stopped well enough. The twelve failures it lists are tilts and twists, caught by 0.36 to 0.48 mm of plastic where 0.6 is asked. The test turns in small steps and that may be the reason, which is not confirmed. Other gaps than 0.3 mm are not checked yet.

Forms that were dropped: bars held by headed pins could be lifted by about 4 mm and the heads hid the maze. A frame in one piece needs long bridges in every print direction.

## What only a print can show

How the clicks feel, whether a plate jams when pushed at one end, how stiff the window frames are, whether the covers can be glued on straight, and whether a stranger reads it as "make it a cube" and not as three separate mazes.

## Verdict so far

Worth one prototype once the motion check is clean. The goal is clear at a glance, and the windows show all of each maze except a strip of about 4 mm at the edge. Two things speak against it. Its positions are those of Oskar's Cube, so the body and the goal are new and the maze is not. And the measured puzzles have only 49 to 102 positions, so it is a good maze in the hand and not a second Rubik's Cube. New plates give the variety, scrambling gives less.

Next: clear up the failed check, add a second solver as an independent test, try six plates, and show the pictures to people who know nothing about it.
