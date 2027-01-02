# Shy Turtle

**Goal:** get the turtle out of its shell.

**What you move.** An orange knob on each of four legs, and the head. A knob steps sideways in its slot and moves only its own leg. Pulling or pushing the head moves head and all four legs out or in by the same distance. So the turtle peeks out, takes fright and hides again until all four legs are ready, and then everything shoots out 40 mm at once.

**What stops a move.** The slots in the shell, all in plain sight. Everybody goes out together only if every knob has open slot ahead. One knob at the end of its slot stops the whole turtle. A knob can step sideways only where its slot runs sideways, so only at the right distance out.

**The theories, and where they sit**
- *Shared height law*, `research/travel/height_bounds.md`. Climbers on different mountains who must always be at the same height sometimes have to go back down. Here the height is the distance out and each leg's slots are its mountain. The file also shows that with few rows the number of turns back grows only slowly with longer paths, so depth must come from dependence between legs. That is why the slots are short and four legs share them.
- *Parts that move only all at once*, `many_hands` and `two_hands_fail` in `index/known.md`. No leg can go out alone or in a pair. This sits in the plate under the head: its slanted slots push both leg bars outward equally.
- Together: coordinate motion gives one wonderful sweep but usually nothing to think about. Mazes at equal height give thought but usually no event at the end. Each straight lane here starts at the tucked-in end, so the last move is always the full sweep from hidden to fully out.

**Computed** by `solve.py`, where a move is one slide of any length
- Board A, the one drawn: 434 positions, shortest solution 22 moves: 9 sweeps and 13 sidesteps. No position is a dead end.
- Each leg alone needs 3 or 4 sweeps. All four together need 9. Taking away any one leg saves 2, so all four matter.
- At 20 of the 22 steps at least two of the moves on offer bring you no closer.
- Random play needs 960 moves (middle value of 200 games). Always sending a leg into its lane when possible and wandering otherwise needs 153.
- Next challenges: the same shell has 54 tucked starts, 45 of them need 12 moves or more. Boards B and C need 25 and 26 moves. `search.cpp` makes more from a seed.

**Checked in geometry** by `sketch_it.py check` with parts at true size: the start stops after 1 mm, the first good breath of 8 mm is free and the same legs are stopped when pulled further, and the final 40 mm are free. A sidestep works up to 0.3 mm away from its row and is blocked at 0.6 mm. Head, bars, legs, shell and belly were tested for overlap every 2 to 4 mm of the stroke. Result: see the last line here.

**Guesses:** the feel of the pull, the wear of the pins, and that people enjoy it. Nothing has been printed.

**Route of board A** (out to 1 means 8 mm out; column 4 is the straight lane, column 0 is next to the middle of the body): front right to 2, back left to 0, back right to 1, out to 1, front left to 3, in, front left to 4, out to 1, back right to 2, out to 2, back left to 2, back right to 3, in to 1, back left to 3, in, back left to 4, out to 3, front right to 3, in, front right to 4, back right to 4, all out.

**Parts, 9 printed plus 4 knob caps.** Belly 152 x 128 mm with fixed tail. Slotted plate with the head glued on. Two bars 92 mm long. Four legs. Shell 154 x 130 x 14 mm. Slots 5.4 mm, knobs 4.7 mm, walls between slots at least 2.6 mm. With legs out it is about 200 mm wide. All parts print flat without supports: the shell has a flat underside, the legs stand their knob upright, and the head is printed separately on its flat tongue.

**Assembly.** Lay the head plate in the belly. Drop in both bars, pins through the slanted slots into the straight slots of the belly. Hang each leg pin in its bar. Lower the shell over the knobs onto six pegs and press on the caps.

**Reset.** Push the turtle in and walk back, or pull off caps and shell, place the legs at any start and close it. A catch that needs no cap removal would be better and is not designed.

**Biggest risk.** The head pulls two bars through slots at 45 degrees. Friction there and a hard pull against a blocked leg load thin upright knobs. By hand estimate 40 N on one knob gives about 12 MPa, which layers should hold, with little reserve after wear. Metal pins would cure it. Second risk: a stranger may see four small mazes, a known rule in a new animal.

**Nearest existing puzzles**
- [Simultaneous Maze](https://cubicdissection.com/products/simultaneous-maze), also in [Jim Storer's collection](https://www.cs.brandeis.edu/~storer/JimPuzzles/ZPAGES/zzzSimultaneousMaze.html): judging by its name and our earlier notes, several mazes worked at the same time. This is the closest rule.
- [Dual layer maze](https://www.printables.com/model/152168-dual-layer-maze-puzzle-box): two mazes solved together, printed.
- [Coordinate-motion puzzles](https://puzzleworld.org/PuzzlingWorld/chap12.htm) by Stewart Coffin and the [Expanding Box](https://puzzleworld.org/PuzzleWorld/puz/expanding_box.htm): everything opens at once, no slots to solve.
- [Retractable Sleepy Turtle](https://platform.stlflix.com/product/retractable-sleepy-turtle): a toy turtle by title, not a puzzle as far as the title tells.
- No example found of a creature whose limbs all come out together after each is steered through its own slots. Five short searches, so this proves little.
