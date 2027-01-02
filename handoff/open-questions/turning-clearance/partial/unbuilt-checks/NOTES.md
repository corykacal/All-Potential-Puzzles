# Unbuilt puzzles that turn: what was checked

**Question.** Which of the unbuilt puzzle ideas in `research/puzzles/puzzle_ideas_turning.md` survives the check its entry names, on real
geometry, and which small part should be printed first? No physical print was made. The results and limits are in
`research/puzzles/unbuilt_checks_turning.md`. This page adds what is not there.

## Statements

- computed: About Face, Clean Break and Overhand pass their named check with conditions. Gimbal Lock fails as drawn. Two-Step fails with one finger on an end, tested only on a 10-move route.
- written (elementary): in Clean Break let the ring be off by angle e, rim radius R, gap g per face. Before the flip the two cut faces stay 2g apart. After a half turn the overhanging ends meet at the same side, so the distance there is 2g - 2R sin e. It is free when sin e <= g/R, here 0.33 degrees for g = 0.25 and R = 44. At flip angle f the face distance at (X, Z) is 2g + sin e (X cos f - Z sin f - X). Two equal outlines cross at polar angles -f/2 and 90 - f/2. The first crossing has distance 2g, the second 2g - 2 r sin(f/2) sin e, with r the outline radius there. That predicts a first step of 0.11 mm at e = 1 degree near f = 95. The solids gave 0.12 at 96.
- idea: a bar pushed near its top tips instead of sliding when height/width exceeds about 1/(4 friction), so 0.83 at friction 0.3. Rough sum, not checked. The 14 x 6 mm bar is well inside.
- idea: the 5 mm necks of About Face are weak against prying. 10 N on a 38 mm arm gives about 31 MPa of bending, near what printed layers hold. Try a screw through each foot.
- idea: each corner multiplies cord pull by about 1.6 at friction 0.3, so Overhand's cord must be tightened section by section.

## Errors and doubts about the idea notes

- Clean Break: 0.65 degrees holds for one half off. For the whole ring off it is half that. The 2.7 degrees quoted with a 0.8 mm chamfer should be halved in the same way.
- Two-Step: 36 moves here against 35 and 34. Cause not found. With equal bar ends the goal is 10 moves away.
- About Face: the 156 mm plate is too small at the rim.

## What failed

- A static friction-cone test is wrong for About Face. It lets a foot press on both walls at once, or assumes a squeeze that clearance prevents, and reports jams that do not happen. The slow-motion simulation replaced it.
- Aiming 2 mm or more ahead along the path instead of 1 mm made two-finger pushes fail on three moves. So "two fingers always work" assumes careful hands.

## Known objects

- [Tandem Maze Too](https://i.materialise.com/forum/t/tandem-maze-too-by-oskar/3658), Oskar van Deventer: two bars with a thick and a thin end swap places in a maze. Close to About Face. Page summary read. It gives no size and does not say how a copy works.
- [Elastic Knot Puzzle](https://www.instructables.com/The-Elastic-Knot-Puzzle): springs into a 3D shape. Only the description was readable, so its closeness to Overhand is open.
- A few general searches found no close copy of Clean Break or Gimbal Lock. That is weak evidence.

## Files

Programs, in `lab/unbuilt_checks/` (need numpy, scipy, manifold3d, and node for the print check):

- `common.py`: solids, gaps, STL writer, call to `lab/engine/print.js`. Set `ENGINE` to that folder if it is elsewhere.
- `about_face_rule.py`: moves, route and push test. `BOARD=two_step` runs Two-Step.
- `about_face_solid.py`: route sweep, lip openings, attempts to lift the bar out.
- `clean_break_solid.py`: flips with the ring off, tongues, print check.
- `overhand_solid.py`, `overhand_part.py`: turning orders with real elbows; joint, sag and two STL files.
- `gimbal_lock_solid.py`: three rings as printed.

Output beside this page: `af_rule.txt`, `af_solid.txt`, `clean_break.txt`, `overhand_158.txt`, `overhand_162.txt`, `two_step.txt`.
No saved output for `gimbal_lock_solid.py` and `overhand_part.py`; both run in seconds. Programs have no tests. None is known to be broken.
Ten of the 15 ideas in the table were not checked, and the 12 sliding ideas were not touched.

## Best next step

Print three Overhand elbows on elastic and judge the click. Before more geometry, show start and solved pictures of Clean
Break, About Face and Overhand to fresh judges, since none has an appeal score.
