# One command for all tests

**Partial work.** The runner works. Two older tests still fail, and one repair waits for the website.

| Piece | Status |
|---|---|
| `lab/run_tests.py`, `lab/test_run_tests.py` | Finds and runs every test in the repository, several at a time. Works, 6 tests pass. |
| `lab/engine/test_ready.js` | Runs the shared print and motion check on every finished puzzle. Works. 17 of 18 puzzles pass. |
| Repairs in `../merged.patch` | The Pockets installer, the play test of the Trapdoor and a switch in the Key Bunch test. Each test passes with its repair. |
| `website/docs_fixes.patch`, `website/lab/engine/keybunch/test_site.js` | The Key Bunch on the website is older than the one in `lab/engine/keybunch`. It builds nothing for Expert seed 2749, and it cuts keys that were never tried as a loose print. The patch brings it up to date. With the patch the test passes, without it the test fails. File both together. |
| `unfinished/test_site_prints.js` | Draft. It slices every puzzle of the website as its print sheet says. It expects to lie at the top of the repository. Never run to the end. |
| `unfinished/kits-drawers-three.json` | Out of date. Kits for Drawers with three side bars, which `drawers-parts.js` no longer builds. |

## Tests that fail on main

- `lab/flush-drawers/test_drawers_parts.js`: 9 of its tests describe the form with three side bars. `drawers-parts.js` says so itself. They have to be written again for the chest with two bars.
- `lab/flush-drawers/test_kit_drawers.js`: two of its tests fail, "the stored kits keep every promise" and "a spoiled kit is refused". The cause is not known.
- `lab/engine/test_ready.js` reports `lab/flush-cube`: the core has overhangs without support, and plate X has a strip 0.2 mm wide. Look at the two parts before any print.
- `handoff/open-questions/turning-theorem/lab/test_crossed_shafts.py`, `handoff/flush-drawers/web/test_crossed.js` and `handoff/bars-and-loops/o_powers/scratch/test_two_quaternions_old.py` failed in a run on January 2, 2027. The last one only misses a file beside it.

`lab/trapdoor-lantern/trapdoor/cad/verify.js` was not run, because it needs the package manifold-3d. Results are in `../raw/tests/`. `new.txt` is the latest run and `js.txt` the first one.
