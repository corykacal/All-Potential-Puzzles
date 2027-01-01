# Puzzle Workshop

[Open the workshop](https://corykacal.github.io/All-Potential-Puzzles/) or open [docs/index.html](docs/index.html) locally in a modern browser. Generation, solving, previews and export run on the device. The page uses no external libraries or build step.

## From a challenge to a print

1. Pick a family. **Basic** sets difficulty, size and seed. **New puzzle** changes the seed. A seed can repeat a layout, especially for a small kit or a fixed reference design.
2. **Expert** changes the puzzle generation rules. **3D print settings** is available in both modes for physical dimensions and clearances. Switching to Basic clears algorithm overrides and keeps print settings.
3. Compare **Start state** and **Win state**. Open **How to solve** and press **Play** for an animated 3D solution. Pause, drag the step slider or use Previous and Next to inspect a move from any angle.
4. Drag to rotate the model. Inspect **Exploded** and **Print plate** views. Export a single part if the plate exceeds the bed. STL stores triangle geometry. The 3MF plate preserves separate named objects. Preview colors distinguish the pieces on screen.
5. **Save recipe** records the settings, chosen layout and print placements. **Open recipe** rebuilds the design and checks the layout. **Copy link** shares settings for the current generator. Keep the exported files for an exact archive. **Print guide** gives the player a setup sheet with the solution hidden.

Choose **Label** to check the underside before exporting. The standard engraving reads the puzzle name and **ALL POTENTIAL PUZZLES**. Gold shows the recesses in the preview. The optional settings line includes seed, difficulty, size preset, pitch and gap. The mark goes on the tray, on the Dials spindle base or on a separate fitted display stand for Interlocks. Choose **None** for unmarked parts without the display stand.

## What the solver counts

Choose the mechanism first. Each family defines its own moves, goals and difficulty. Scores apply to the stated model. They do not predict a person's solving time.

| Family | How to win | What changes |
| --- | --- | --- |
| [Ferry](research/ferry.md) | Pack around P, lift it, slide, then reseat P in the target. | Choose **Generated** for sides of 4–7 cells and 4–11 sliders plus P. The shortest route applies to the pictured packing. Three 5 × 5 research kits also count viable starts. |
| [Sliders](systems.py) | Move the gripped bar to the three notches on the right. | Choose sides of 4–9 cells, 3–26 bars, lengths of two, three or four cells, initial blockers and a slide range. A move slides one bar one square along its length. |
| [Dials](research/dial_transfer.md) | Turn the rounded tabs and work the common pin through every rim without lifting it. | Set 2–6 discs, 5–13 radial intervals and 1–5 turn pairs. Only radial crossings count. **Research 57** fixes three reference tracks. **Nested** needs at least twice the disc count plus one interval, with at most 4,096 radial runs. |
| [Breakwater](research/breakwater.md) | Match the domino pattern while keeping a small-puck exit after every flip. | Choose odd sides from 5 to 13 cells, flip limits, target exits and whether open sides are protected. **Turn the Tide** needs eight protected flips or six with free edges. Boards above 7 × 7 sample targets and check a lower bound against the solution length. |
| [Interlocks](research/false_twin.md) | Assemble the solid block using straight axial slides. | **Custom box** supports 4–8 cells in width and depth, 2–6 in height and 2–8 pieces. **False Twin** retains its specific four identical pieces and 4 × 4 × 2 target. Custom boxes can have different shapes and do not claim a second locked packing. |

The ranges describe individual controls. Some combinations cannot fit. Others may require more search than the browser allows. A failed search is not an impossibility proof. Try another seed or relax the limits. For large puzzles, check the dimensions of the largest individual part against your print bed.

## Contributing

Keep a distinct family name, physical objective, solver and controls when adding a mechanism. Each engine registers fields, presets and a build function returning its parts, layout, rules, walkthrough and measurements. [geometry.js](docs/geometry.js) handles triangle meshes, the print layout and binary STL. [three-mf.js](docs/three-mf.js) uses the same placed meshes. [diagrams.js](docs/diagrams.js) draws setup and goal diagrams.

Run the regression tests with Node 22.2 or later from the repository root.

```sh
node test_generator.js
node test_three_mf.js
```

The tests run in memory. They cover known solver results, replay of generated solutions, plate separation, closed oriented meshes, binary serialization and deterministic regeneration. Physical fit, friction, required supports and slicer settings still need checking on the intended printer.

The site at the project URL serves the contents of `docs/` from the root of the `gh-pages` branch. After changing that directory on `main`, publish the tested tree there. No generated puzzle files belong in the site.
