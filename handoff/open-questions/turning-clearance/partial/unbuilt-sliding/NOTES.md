# Unbuilt sliding puzzles: partial check

**Partial work. Only Locksmith was tested. Nothing was printed.** Names refer to `research/puzzles/puzzle_ideas_sliding.md`.

**Question.** Which of the 12 ideas that slide or lock would survive a real print? For each, run the check it names with gaps of 0.2 to 0.4 mm.

## All twelve ideas

A name search found no model, later build or ranking of any. "Not run" means no result either way. Verdicts marked idea are opinions.

| Idea | Biggest risk | Named check | State |
|---|---|---|---|
| Locksmith | Pegs jam | Slide the peg outline down every lane | **Passes after changes**, computed |
| Strongbox | Six fits bind | Sweep real meshes with rails | Not run. Idea: best next candidate |
| Maze Iris | A wall bends | Stress run on the ring | Not run. Idea: flat plate, so plane stress is enough |
| Snug | Rattle | Print one plate, key and pin | Left out, treated elsewhere. Flush Cube is a built relative |
| Lift | Binds like a drawer | Friction and tilt sweep | Not run. Same law as the built Key Bunch |
| All Rise | Wide bar jams | Lengthen the legs | Not run. Idea: drop, same law again |
| Bearings | Pin rides over a corner | 1.5 mm overlap at full play | Not run. Idea: weak, the maze is hidden |
| Talon | One insight; peg hops lanes | Sweep peg against track | Not run. Idea: drop, at most 3 reversals |
| Roundhouse | Catches at the table | Sweep with the table 1 degree off | Not run |
| Clover | Slack | Contact simulation in the plane | Not run. Idea: drop, the goal needs words |
| Crown | Tall posts tip | Print one post and 50 mm of groove | Not run. Idea: drop, 19 parts and 2 mm to spare |
| Pinwheels | A wheel creeps | 3D interference, springy tongue | Not run. Idea: second candidate |

## Locksmith (computed)

**Model.** One lane in the plane. The key may shift anywhere in its gap. There is no click: a peg stays where it was pushed.

**Jam rule.** A ramp leans by a from the slot. The peg tip stands e beyond its guide of length g, and m is the friction number. Ignoring weight, a push drives the peg across when

cos a - m sin a > m (sin a + m cos a)(1 + 2e/g).

It follows from balancing forces and moments on a peg held at two rubbing edges. The first sizes (30 degrees, e 4.2, g 7.6) jam from m = 0.38. Covers of 2 mm and a 22 degree ramp raise this to 0.48. Friction of printed PLA on PLA was not found in the sources opened, so the margin is unknown.

**Fault found.** Large chamfers let a wrong peg slip past the stop. With 1.5 mm on the peg and 1.3 mm at the mouth, stops at the lower mouth failed at nominal size in an early run. By arithmetic the two together must be at most 1.8 mm to leave a 0.6 mm stop.

**Sizes chosen.** Stroke 4, rail 4.3, groove 4.7, ramp 22 degrees, depth pitch 17, mouth lead-in 0.2, peg chamfer 0.8. Key 18.6 thick, peg 13.6 long, slot 19.2.

- All 27 rail patterns of depth 3 and all 81 of depth 4 obey the rule, from both mouths with both pegs. So do 108 runs that turn back.
- Of 81 cases with errors of 0.2 mm and gaps of 0.2, 0.3 and 0.4, one fails: gap 0.4, rail and peg both short, slot wide. A wrong peg is not stopped. Use a gap of 0.3.
- The known solutions of 6, 12 and 18 strokes carry over if every lane acts alone. The full lock and several pegs loading the key at once were not simulated.

## Test part to print first

`locksmith_coupon.py` makes one lane, pattern `.rl`: block 27.2 x 11.8 x 51.0 mm, two key halves (together 18.6 x 8.2 x 75.0), one peg 13.6 x 4.4 x 8.4, and a 4 x 4 x 8 dowel (print two). Add tape round the handle.

Checked as solids at a gap of 0.3: the key keeps 0.30 mm from the block and 0.12 mm from the peg, and nothing overlaps down and back up. A wrong peg from below is caught by at least 2.4 mm. A peg tipped up to 12 degrees stays in the key in 270 sampled poses. The repository's print check finds no fault except the dowel's small footprint; lay the dowel down. Friction, feel and wear need the print.

## Known objects

- [Super Cubi](https://puzzleworld.org/PuzzleWorld/puz/super_cubi.htm), Hiroshi Iwahara: six sliding panels, 324 moves (page read). Close to Strongbox.
- [Hysteresis mazes](https://clickmazes.com/hk/new-hk.htm), Oskar van Deventer and Andrea Gilbert, 2000 (page read): sloped walls push a part sideways as a key moves. Close to Locksmith.

## Files, in `lab/unbuilt_sliding/`

- `locksmith_lane.py`: plane model, jam rule and error sweep, about 1 minute.
- `locksmith_coupon.py [folder]`: builds and checks the test part and writes STL files.
- `parts.py`: shared solids and print-check helper.
- Beside this note: `lane.txt` is the printed result of the plane model, `stl/` the test part, `scan.py` a throwaway size scan with fixed paths, `drop.txt` empty.
- No automatic tests were written.

## Best next step

Print the Locksmith test part.
