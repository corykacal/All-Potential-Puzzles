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

**Every pair has its own maze.** The three pairs of plates meet in three separate squares. Each square holds the maze of one plate and the peg of the next. With mazes cut right through, a table of allowed stops can be made exactly when all its walls reach the edge ([windows](../../research/universal/crossbar_windows.md), Theorem 3). Blind pockets carry every table ([crossbar](../../research/universal/crossbar.md)). Theorems 1 and 2 of the windows note, no half moves and exact push counts, only use that each rule involves two bars. They hold here unchanged.

**What the third direction adds.** Two parallel bars feel only their relative position, which is one number. So with three bars in two directions one of the three rules is not free: it sees the difference of two stops, or their sum when the bars stick out on opposite sides. Along x, y and z all three tables are free. One rule that needs the third direction is "no two bars at their middle stop at once":

- In two directions two of the bars are parallel. Put the third bar at an end stop. The parallel bars may then be pushed right around the middle, one after the other, and their relative position takes every value between its extremes.
- The value for middle and middle lies in between, so these two cannot block each other there.
- The third bar cannot block them either, because it must let each of them stand in the middle alone.

**When blind pushing always works.** Suppose every wall is a box cut from a corner of its maze or a whole band of stops. Then pushing bars inwards in any order solves the puzzle. Such tables are closed under the median of three positions, taken bar by bar. Take any path p0, p1, ... home and replace it by r0 = p0, r(i) = median(r(i-1), p(i), home). Each r(i) is allowed and either equals the one before or is one stop closer to home, so no bar ever moves outwards. A puzzle therefore needs a wall that sticks in from the middle of an edge.

## Measured

- **Three stops gain nothing.** `limits.js` tries every design with three bars and three stops. The longest solution is 10 pushes in two and in three directions.
- **More stops do.** With the same search effort `deep.js` finds 16 pushes in two directions and 20 in three for four stops, and 25 against 35 for five stops. These are the best finds and not proven limits.
- **Four levels**, seeds 1 to 3, `node make.js LEVEL SEED`:

| Level | Pushes | Positions | Simulated player, median pushes |
| --- | --- | --- | --- |
| 0 | 10 | 49 to 63 | 23 to 27 |
| 1 | 17 | 52 to 63 | 42 to 112 |
| 2 | 23 | 70 to 83 | 187 to 691 |
| 3 | 25 to 28 | 65 to 102 | 66 to 966 |

- **Pushing inwards only never closes a start that is handed out.** An inward push always makes less stick out, so one pass through the positions in that order settles every sequence exactly. Share of hand scrambles (60 random pushes, mean of seeds 1 to 6) that inward pushes can close:

| Level | Any inward pushes, best order and lengths | Each plate as far in as it goes, best order | Random inward pushes | Handed out starts, all three ways |
| --- | --- | --- | --- | --- |
| 0 | 6% | 6% | 5% | 0% |
| 1 | 12% | 11% | 10% | 0% |
| 2 | 16% | 15% | 12% | 0% |
| 3 | 17% | 17% | 14% | 0% |

  `scrambles` in make.js throws the easy ones away. `test.js` lets an independent player push inwards at random and as far as possible: it wins at the rates above on unfiltered scrambles and never on filtered ones.
- **Scrambling by hand works but is mild.** After 60 random pushes the cube is typically 6 to 14 pushes from solved, well short of the farthest start.

The pictures show level 1, seed 1: 17 pushes, 52 positions, and only the yellow plate can move first.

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
