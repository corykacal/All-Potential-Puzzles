# Trapdoor and Lantern

Two printable puzzles built on the crossbar theorem (`research/universal/crossbar.md`, `research/universal/crossbar_retract.md`). Nothing here has been printed or played by a person. State at 2027-01-02, 01:45 UTC.

| Piece | Where | State |
|---|---|---|
| Trapdoor generator, solver, Python re-check | `trapdoor/logic` | Works. Needs one change, home v0 + v1 = n-1, so swapped plates cannot spoil the puzzle |
| Trapdoor printable parts, version 1 | `trapdoor/cad` | Passes the digital fit and motion checks, but some maze walls are too thin for a hard push. Version 2 is next |
| Attempts to cheat or break Trapdoor | `trapdoor/attack` | Done. Scripts expect a copy of the version 1 `cad` folder named `attack/cad_v1` |
| Lantern, three versions compared | `lantern/variant_a`, `variant_b`, `variant_c` | Done. C (a marble drops floor by floor) was chosen |
| Lantern final generator | `lantern/final/logic` | **Unfinished.** New prototype code is in `wip`, see `STATUS.md` there. The plain `lantern_c.js` is still the old one |
| Lantern final body | `lantern/final/cad` | **Unfinished.** The solids build, motion checks are not written yet |
| Fit, motion and print checker, renderer | `shared` | Works, 29 planted-fault tests pass |

## Run
`npm install` here (gets manifold-3d and three). Python needs numpy scipy trimesh shapely manifold3d matplotlib pillow. Where a file says `/home/user/work`, read this folder.

- `node trapdoor/logic/trapdoor.js` exports `generate(seed, level)` and `analyze(layout)`; `python3 trapdoor/logic/check.py` re-checks it.
- `node trapdoor/cad/export.js [layout.json]` writes the STL files, `node trapdoor/cad/verify.js [layout.json]` checks them.
- `node lantern/final/cad/build.js layout.json outdir` builds the unfinished lantern body.

Meshes are not kept here, because the scripts rebuild them.
