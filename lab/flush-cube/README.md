# Flush Cube

A block with bars sticking out of it along all three directions. Push the bars until every face is flat and the block is a perfect cube.

**Status:** concept study in progress. Rules, solver and a first generator work. The theory write-up, tuned examples, solid parts, picture and verdict are still missing. Nothing has been printed.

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
