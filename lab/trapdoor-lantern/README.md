# Trapdoor and Lantern

Two printable puzzles built on the crossbar theorem. Design and file format are in [BRIEF.md](BRIEF.md). Everything below was checked by program. Nothing has been printed, and no person has played either one.

| Piece | Where | State |
|---|---|---|
| Lantern generator, solver, separate Python checker | [lantern/final/logic](lantern/final/logic/README.md) | Works at four levels. Easy has little variety |
| Lantern parts | [lantern/final/cad](lantern/final/cad/README.md) | 11 parts. Fit, motion and marble checks pass on one puzzle. `lantern/final/cad/print_seed1_medium` holds its STL files |
| Lantern on screen | `lantern/play/index.html` | 16 puzzles, one file |
| Lantern, three early versions | `lantern/variant_a`, `variant_b`, `variant_c` | Kept for comparison. C was chosen |
| Trapdoor generator, solver, separate Python checker | [trapdoor/logic](trapdoor/logic/README.md) | Works at four levels |
| Trapdoor parts, version 2 | [trapdoor/cad](trapdoor/cad/README.md) | Fit, motion and wall strength checks pass at all four levels |
| Trapdoor on screen | `trapdoor/play/index.html` | Endless puzzles, one file |
| Attempts to cheat or break Trapdoor version 1 | `trapdoor/attack` | Found weak walls and a swapped-plate fault, both fixed in version 2. Scripts expect the version 1 parts in `attack/cad_v1` |
| When loose play can open a shortcut | [trapdoor/theory/edge_retract.md](trapdoor/theory/edge_retract.md) | Written proof with tests, not in Lean |
| Fit, motion and print checker, renderer | [shared](shared/README.md) | Passes its planted-fault tests |

## Run
`npm install` here gets manifold-3d and three. Python needs numpy scipy trimesh shapely manifold3d matplotlib pillow.

- `node trapdoor/logic/trapdoor.js 1 2` prints one Hard puzzle. `python3 trapdoor/logic/check.py FILE` checks it.
- `node trapdoor/cad/export.js [layout.json]` writes the STL files. `node trapdoor/cad/verify.js [layout.json]` checks them.
- `node lantern/final/cad/build.js layout.json outdir` writes the Lantern STL files, flat side down in `outdir/print`.
