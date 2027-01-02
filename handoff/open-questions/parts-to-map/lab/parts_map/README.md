# From the shapes of parts to the puzzle they make

These programs take the shapes of rigid parts and say which positions can be reached, whether the goal is one of them, and how. Every motion between two positions counts, with all parts moving at once. The answer comes with something that can be checked: a motion, or a proof that there is none.

Start here:

```
python3 -B lab/parts_map/slides.py lab/parts_map/examples/three_at_once.json --check
python3 -B lab/parts_map/boxes.py lab/parts_map/examples/ferry_gap.json --critical --map 20000
python3 -B lab/parts_map/turns.py lab/parts_map/examples/turn_spindle.json
python3 -B lab/parts_map/flat_turns.py lab/parts_map/examples/flat_rod_corner.json
```

The programs need Python 3 and g++. `flat_turns.py` and `to_lean.py` also need numpy.

| File | Parts | Motion | State |
|---|---|---|---|
| `boxes.py`, `boxes.cpp` | made of boxes of any whole sizes | sliding | Works. Also finds the smallest gap at which the goal opens, and the fewest slides |
| `slides.py`, `slides.cpp` | any flat faces | sliding, each part in its own direction | Works, with an exact checker |
| `turns.py`, `turns.cpp` | any flat faces | sliding and turning in space | Works for one loose part, with an exact checker. May stop undecided |
| `flat_turns.py`, `flat_turns.cpp` | flat, polygons | sliding and full turns in the plane | Works on small cases, with a separate check of motions |
| `grid_check.py`, `grid_check.cpp` | made of equal cubes | sliding | Reference that shares no code with the others |
| `to_lean.py` | made of boxes | sliding | Writes a Lean proof for one small puzzle |
| `from_engine.js` | any puzzle of `lab/engine` | | Converts finished meshes to a parts file. Tried on Stopper |
| `attack.py` | | | Random puzzles against the reference, and a replay of claimed motions |

**Theory:** [the map](../../research/universal/parts_to_map.md), [its limits](../../research/universal/parts_to_map_limits.md), [earlier work](../../research/background/parts_to_map_prior.md). The search for sliding parts is known since Schweikard and Schwarzer, 1998.

**Lean (4.12.0), accepted, with the usual three axioms only:**

- [PartsMap.lean](../../proofs/PartsMap.lean): a motion exists exactly when a chain of convex rooms exists, the search finds exactly what can be reached, outer maps prove "impossible", and the smallest gap of a box puzzle comes from a cycle of constraints.
- [BoxPuzzleCheck.lean](../../proofs/BoxPuzzleCheck.lean): a checker for one puzzle made of boxes. It imports `GridMotion`, so compile that first: in `proofs/`, run `lean -o GridMotion.olean GridMotion.lean`, `lean -o BoxPuzzleCheck.olean BoxPuzzleCheck.lean`, and then `LEAN_PATH=. lean FILE.lean`.

## The parts file

```
{"name": "...", "unit": "um",
 "parts": [{"name": "Tray", "fixed": true, "boxes": [[x0,y0,z0,x1,y1,z1], ...]},
           {"name": "Bar", "pieces": [[[x,y,z], ...corners of a convex piece], ...]}],
 "start": {"Bar": [0,0,0]},
 "goal": {"in": {"Bar": [[lo,lo,lo],[hi,hi,hi]]}}   or   {"out": ["Bar"]},
 "expect": {"solvable": true, "source": "..."}}
```

Numbers are whole. `null` means no limit. `turns.py` and `flat_turns.py` have extra fields, described at their top.

## What was tested

- `test_examples.py`: 36 sliding puzzles with known answers. `boxes.py` gave the right answer on all 25 it can read, `slides.py` on all 36 with its checker, and the grid reference on 24 of 25. It gave no answer in 40 s for `false_twin_a`. Some of the known answers were worked out by hand. Each file names its source under `expect`.
- `boxes.py --map` found the same fewest slides as the grid reference on every example where both counted them.
- `attack.py fuzz`: 60 of 60 random box puzzles agree for `boxes.py`, and 5 of 5 for `slides.py`.
- `test_turns.py` and `test_flat_turns.py`: answers known on paper, see [certified turns](../../research/universal/certified_turns.md) and [flat turns](../../research/universal/flat_turns_map.md).
- Lean accepted the generated proofs of 11 puzzles, each in 35 s or less. The largest was `universal_box_1`.
- `from_engine.js` on Stopper, seed 42: the volume agrees to 0.01 mm³ and none of 1,500 test points for each part is wrong.

## Partial work

| Item | Where it stands | Next step |
|---|---|---|
| Puzzles of this library as a whole | No printed puzzle of `lab/engine` has been mapped from its meshes | Convert Stopper with `from_engine.js`, run `slides.py`, and compare with its solver: 92 positions, 438 links, 6 slides |
| `boxes.py --certificate` | Crashes on `universal_box_1_stuck`, after writing much of the file. Works on `bolt_slot_closed` and `ferry_gap` | Run it under a debugger. Then write the small separate checker that [CERTIFICATE.md](CERTIFICATE.md) describes |
| `to_lean.py --certificate` | Stops with an error, because the function `engine_text` was never written. Without this option it uses its own small search and works | Write the function, so that larger puzzles reach Lean |
| Hard burrs | `boxes.py` gave no answer in 25 s on Derek's Dozen, Burr-Glar, Pelikan Burr and Al Packino from BurrTools. `slides.py` and the grid reference gave none in 60 s on any of the six BurrTools files. `boxes.py` solved the other two. `slides.py` solved 7 of 9 cubes by Chen and others | Merge redundant cells during the search, as Schwarzer and Schweikard did in 2001. Make the files again with `examples/burrs.py` and `lit_shared/puz2json.py`. Do not commit them, because of their licenses |
| `slides.py --gap`, `--all`, `--hands` | Written, not tested here | Compare the smallest gap with `boxes.py --critical` |
| Stops and links | `boxes.py --map` lists them with its own merging. It has not been compared with the definition in the theory note | Compare with `partial/theory/classes.py`, which lists them by brute force for small puzzles |
| `attack.py search` | Needs `attack.cpp`, which was never written. `replay` is untested on a saved map | Write a random search in the space of all shifts and turns |
| `turns.py` | See "Open" in [certified turns](../../research/universal/certified_turns.md). Two or more loose parts are untested | Run the punched card's bar at one stop and find the height at which it slips |
| Flower bed, gear maze, moons | Scripts, inputs and raw output in `partial/flat_turns`. For the flower bed with one petal parked, six cases were run. In each the main part of the map agreed with the puzzle's own rule, four fully settled and two undecided. Four or five extra closed pockets near the rim appear in each and have not been looked at. The gear maze run stopped after printing its rule. The moons script has no result | Read the six lines of `park.log` again, explain the pockets, then finish the gear maze |
| `flat_turns_axles.cpp` | Draft, untested, theorem not written | Use it for the moons |
| Gap ladder | `partial/theory/ladder_check.py` checks the theorems on random small puzzles. No saved result | Run it and record the numbers |
| Notes | All proofs in the two theory notes are written and have had no second reading. `certified_turns.md` and `flat_turns_map.md` are drafts | Second reading. Prove in Lean that convex polyhedra are apart only if one of the listed planes separates them, and the tilt bound |

Everything in `partial/` is raw. Paths inside the scripts may need a change. `partial/lean_generated/klotski_small_gap.lean` has not been run through Lean. `partial/logs` holds the output behind this page.
