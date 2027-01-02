# Trapdoor CAD, version 2

Parametric parts for any n=4 layout. `node export.js [layout.json]` (default `../logic/samples/medium.json`) writes `out/` (STLs in print pose, manifest)
and `asm/` (assembled STLs, motion.json for `shared/check.py`, scenes for `shared/render.mjs`). `./check_all.sh` runs every check (slow: several minutes).

| File | What it is |
|---|---|
| `trapdoor_cad.js` | sizes (`DEFAULTS`, `measure`) and the four sliding plates |
| `trapdoor_fixed.js` | deck, lid, stand, keys |
| `build.js`, `export.js`, `rules.js` | `buildParts`, STL and scene writing, layout solver |
| `verify.js`, `visible.js`, `marble_check.py`, `marble_friction.py`, `walls/` | checks; results in `results/` |
| `layouts/` | the exact four samples that were checked |

## How it reads
Red round knob, arm, plate and two round-capped pins are one printed piece. Yellow plates carry the mazes. Pins start in square holes and belong in round
pockets of their own size. The four bites close to a round hole under the marble, which is open on all sides.

## Measured on the final shapes (computer)
* Size 142 x 141 x 48 mm including the dish; 157 cm3 of plastic (version 1: 385). Eight printed shapes, 11 pieces, no supports, no metal. Layouts differ by about 5 cm3.
* `verify.js` passes on easy, medium, hard and expert: every reachable state and move is clear, every closed maze edge stops the pin, straight-down assembly works,
  a plate in its twin's place or upside down does not seat, keys and plates click.
* `shared/check.py` (medium): 213 passed, 0 failed, including 86 moves that must be blocked. Springs are left off in this file because they flex.
* `shared/printability.py`: 8 of 8 parts pass for medium; the plates of the other three layouts pass too.
* Walls, force at the weakest contact to reach 45 MPa (attack scripts, adapted: held only where the guide rib runs). Every blocked push in 2-D, the 8 weakest contacts in 3-D.

| | easy | medium | hard | expert |
|---|---|---|---|---|
| 2-D slice (pessimistic) | 42 N | 42 N | 34 N | 26 N |
| 3-D plate (0.7 mm voxels) | 64 N | 51 N | 47 N | 31 N |

  No bridges were needed. Worst give at 20 N: 1.4 mm (expert).
* Marble (medium): held at all 255 other stop combinations; let go 0.83 to 0.87 mm from home; still falls with all four plates 0.2 mm off at once.
* Seen from 45 to 60 degrees, up to 45 degrees round either side, in every reachable state of medium: at least 75 % of every pin cap and 97 % of every empty home pocket is visible.
* Found and fixed on the way: knobs v0 and v1 rubbed the lid edge with no clearance (caught by `check.py`, missed by `verify.js`, which now tests it).
* The wall and marble runs were made just before the last housing changes (key position, window edge, rib 1 mm shorter); mazes, jaws and posts did not change.

## Not proven, needs a print
* Springs and keys: click force is a hand estimate (about 1 N to leave a stop). Real clearances, warping and wear are unknown.
* Pins (4 mm, printed upright): hand estimate 11 to 21 MPa at 25 N against roughly 25 to 30 MPa between layers. With the stronger walls they are probably the next weak link. Print the red plates solid.
* Wall figures assume PLA at 45 MPa with no flaws; real prints are often weaker.

## Known limits
* **A narrow jam zone remains.** If the last plate is stopped 0.9 mm from home or a little more and then pulled BACK, the jaws can grip the marble: up to 1.6 mm from home
  at friction 0.3, 2.0 mm at 0.4, 2.6 mm at 0.5. Pushing on to home always frees it. A hand derivation says no rigid jaw can avoid this; the spring click pulls the plate home from about 1.8 mm.
* One colour works by shape, but more quietly than two: knob, arm and plate still read as one piece, the round pockets are clear close up and only modest at arm's length,
  and the start squares show only as corners round the pins until a pin has moved. Not tried on a person.
* Near the end the bites close under the marble itself, so the last step is seen mainly by the pins dropping into their pockets.
* The marble can be lifted out by hand or tipped out upside down. It cannot pass the jaws that way.
* Knobs and grips stand 4.9 mm above the lid: enough to push with a fingertip, not to pinch.
* Drop-in marble: 16 mm steel or glass only.
