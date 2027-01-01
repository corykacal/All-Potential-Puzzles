# Puzzle Workshop

[Open the workshop](https://corykacal.github.io/All-Potential-Puzzles/) or open [docs/index.html](docs/index.html) locally in a modern browser. Generation, solving, previews and export run on the device. The page uses no external libraries or build step.

## From a challenge to a print

1. Pick a family. **Basic** sets difficulty, size and seed. **New puzzle** changes the seed. A seed can repeat a layout, especially for a small kit or a fixed reference design.
2. **Expert** exposes family-specific design and fit controls. Return to Basic to clear expert overrides. If the solver finds no match, relax the filters or change the seed.
3. Compare **Start state** and **Win state**. **How to solve** walks through one solution in 3D. Use Previous and Next to inspect a step from any angle. The walkthrough never changes the exported puzzle.
4. Drag to rotate the model. Inspect **Exploded** and **Print plate** views. Export a single part if the plate exceeds the bed. STL stores triangle geometry. The 3MF plate preserves separate named objects. Preview colors distinguish the pieces on screen.
5. **Save recipe** records the settings, chosen layout and print placements. **Open recipe** rebuilds the design and checks the layout. **Copy link** shares settings for the current generator. Keep the exported files for an exact archive. **Print guide** gives the player a setup sheet with the solution hidden.

## What the solver counts

Choose the mechanism first. Each family defines its own moves, goals and difficulty. Scores apply to the stated model. They do not predict a person's solving time.

| Family | How to win | What changes |
| --- | --- | --- |
| [Ferry](research/ferry.md) | Pack around P, lift it, slide, then reseat P in the target. | Three kits, minimum and maximum slides, and whether exactly one starting packing works. One step moves one piece one square. |
| [Sliders](systems.py) | Move the gripped bar to the three notches on the right. | Vary the board and bar lengths. The solver samples 160 layouts, dropping searches that exceed 6,000 states. Each reported path is shortest for its chosen start. |
| [Dials](research/dial_transfer.md) | Work the common pin through every rim without lifting it. | The score counts radial intervals. Turns are free. **Research 57** fixes the reference tracks. **Nested** needs at least five intervals with two discs or seven with three. |
| [Breakwater](research/breakwater.md) | Match the domino pattern while keeping a small-puck exit after every flip. | Change the board, flip bounds and whether open sides are protected. **Turn the Tide** needs eight protected flips or six with free edges. |
| [Interlocks](research/false_twin.md) | Assemble four identical pieces into a 4 × 4 × 2 block. | Filter by surface area and whether an assembly requires joining pairs. First splits count optimal ways to begin taking the displayed packing apart. |

## Contributing

Keep a distinct family name, physical objective, solver and controls when adding a mechanism. Each engine registers fields, presets and a build function returning its parts, layout, rules, walkthrough and measurements. [geometry.js](docs/geometry.js) handles triangle meshes, the print layout and binary STL. [three-mf.js](docs/three-mf.js) uses the same placed meshes. [diagrams.js](docs/diagrams.js) draws setup and goal diagrams.

Run the regression tests with Node 22.2 or later from the repository root.

```sh
node test_generator.js
node test_three_mf.js
```

The tests run in memory. They cover known solver results, replay of generated solutions, plate separation, closed oriented meshes, binary serialization and deterministic regeneration. Physical fit, friction, required supports and slicer settings still need checking on the intended printer.

The site at the project URL serves the contents of `docs/` from the root of the `gh-pages` branch. After changing that directory on `main`, publish the tested tree there. No generated puzzle files belong in the site.
