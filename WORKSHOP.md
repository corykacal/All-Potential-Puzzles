# Puzzle Workshop

[Open the workshop](https://corykacal.github.io/All-Potential-Puzzles/) or open [docs/index.html](docs/index.html) locally. Generation, solving, 3D previews and export run in your browser without installation.

## Design and print

1. Choose a family and physical version. **Basic** offers difficulty, size and seed. **New puzzle** changes the seed. Small catalogs can repeat designs.
2. **Expert** difficulty selects a demanding preset. **Expert controls** lets you tune any preset. Choose difficulty first because changing it reloads the preset. **3D print settings** adjusts dimensions and clearances in either mode.
3. Compare **Start state** and **Win state**. Drag to rotate or scroll to zoom. Press **Play** under **How to solve** or step through individual moves.
4. Inspect **Print plate**. Download the plate or individual parts as STL or 3MF. The 3MF preserves named objects. Slice at 100% in millimeters. Check bed size, supports, gaps and first layers. Physical fit remains untested.
5. **Save recipe** records the settings and layout. **Open recipe** checks the rebuilt layout. **Copy link** shares settings for the current generator. Keep exported meshes for an exact archive. Save or print a player guide without the solution.

## Choose a challenge

| Family | Play and settings |
| --- | --- |
| [Ferry](research/ferry.md) | **Corner Run** opens by default. Slide the gap from the single notch to the opposite corner at the three notches. Choose 4–7 cells per side and 6–26 tiles, subject to fit. In **Freight**, lift the smooth key and slide the ribbed crates. **Gate** checks the tall key’s new berth with a lid. Both key versions offer three 5 × 5 kits or generated boards with 4–7 cells per side and 4–11 sliders plus the key. |
| [Sliders](systems.py) | Align the raised grip with the single tactile V-notches on top and left. Slide one bar one square lengthwise per move. Bring the grip bar to the three right-hand notches. Choose 4–9 cells per side and 3–26 bars of length 2–4. |
| [Breakwater](research/breakwater.md) | Quarter-turn parallel pairs in a 2 × 2 square while keeping an exit open. The default **Harbor** uses a tugboat and lighthouses. **Switchboard** uses a center ring and aligned rail joins. **Canopy** checks the target posts with a lid. Choose odd sides from 5 to 13, one or two target exits or either, and whether flips may touch open edges. |
| [Dials](research/dial_transfer.md) | Turn the tabs and guide the shared pin through every rim without lifting. Count one crossing per radial interval. Choose 2–6 discs, 5–13 intervals and 1–5 turn pairs per disc. **Research 57** fixes the reference tracks. |
| [Interlocks](research/false_twin.md) | Join groups with straight axial slides. **False Twin** uses four identical pieces in a 4 × 4 × 2 block. Its second locked packing is specific to that design. **Change pieces** opens **Custom box** with 2–12 pieces of potentially different shapes, width and depth of 4–10 cells and height of 2–8. |
| [Relay](research/wire_projection.md) | Free the split ring through gates in 2–4 rails and 3–4 sectors. Count each gate crossed. Rail spacing of 18–30 mm scales both parts. With seed 42, Medium gives Relay and Hard gives Switchback. Select a rank up to 64 within a crossing count or let the seed pick. |

## Reset and assembly

**Name + guide** adds recovery marks. Inspect **Label** and **Empty tray**. Match recessed outlines to reset a tray. Leave Corner Run’s diamond empty. Ferry’s research kits mark only the key so players can discover the packing. Interlocks records the target on a fitted stand. **None** omits engravings, stand and token.

In [Relay](https://corykacal.github.io/All-Potential-Puzzles/#relay), match the frame openings to **Reset map**. The dot marks the starting pocket. Choose **Reassemble** to follow the return path from a loose ring. Keep the split facing the hub. Use **How to solve** to free the ring again.

The digital recovery tests shuffle intact, uncolored parts. They check setup marks, matching shapes, and orientation cues on selected kits. A real drop can damage a part, and readers can interpret markings differently. Print fit, impact resistance and first-time player comprehension still need physical trials.

Preview lids with **Check fit**. Print lip up. Seat the Gate key or remove the Canopy puck, then lower the lid lip down with its V-notch at the back. Never force it.

Print the Dials spindle and pin wide ends down and cap opening up. Stack the most-notched disc first with one notch on top. Each slot should bend clockwise from its closed end. Hand-tighten clockwise to the shoulder. Check free rotation, align the closed ends and insert the loose pin from above.

The [MIT-licensed thread generator](docs/fastener.js) draws on the [BOSL2 trapezoidal thread reference](https://github.com/BelfrySCAD/BOSL2/wiki/threading.scad#module-trapezoidal_threaded_rod). The right-hand screw uses a 2.4 mm pitch, 8.4 mm thread length, 0.32 mm radial clearance and 0.45 mm stack play.

## Search limits

Scores apply to the stated rules. Human difficulty varies. An unsuccessful sample leaves feasibility open. Try another seed or wider filters.

- **Ferry** counts single-square slides. Corner Run samples up to 320 layouts, or 960 for 26 tiles on 7 × 7, with a 100-slide cutoff. Key kits enumerate packings. Generated key boards sample 48 layouts, up to 192 for Expert with nine sliders on 7 × 7. Their 40-slide limit applies to the pictured start.
- **Sliders** tries 160 layouts with 6,000 states each. Above six cells per side or 13 bars it tries 48 with 2,500 expansions each and searches through 100 slides.
- **Breakwater** searches the flip graph on 5 × 5 and 7 × 7. Larger boards sample targets up to 80 flips away and verify lengths against a lower bound.
- **Dials** samples up to 96 layouts with 50,000 states each and 600,000 per batch. **Nested** requires at least twice the disc count plus one interval, with at most 4,096 radial runs.
- **Interlocks** enumerates four-copy packings. Custom boxes rank nine partitions, or 18 at Expert, by required group size and initial splits.
- **Relay** enumerates gate trees for two or three rails. Four rails search only routes visiting every pocket once. Clearance assumes ideal rigid parts.

## Contributing

[Engines](docs/core.js), [controls](docs/options.js) and [physical versions](docs/forms.js) feed the browser preview. [STL](docs/geometry.js) and [3MF](docs/three-mf.js) share placed meshes. Run the in-memory tests from the repository root with Node 22.2 or later.

```sh
node test_generator.js
node test_options.js
node test_reset.js
node test_recovery.js
node test_forms.js
node test_fastener.js
node test_relay.js
node test_relay_reset.js
node test_three_mf.js
```

To reproduce the icon sheets, run these commands from the repository root with Node and Blender 5.2 on your path. The [puzzle render](art/render_workshop_icons.py) reads [workshop solids](art/icon_models.js) in memory. The [toolbar render](art/toolbar_icons.py) models the controls with the same materials and lighting.

```sh
blender -b --factory-startup -noaudio -t 3 --python-exit-code 1 --python art/render_workshop_icons.py
blender -b --factory-startup -noaudio -t 3 --python-exit-code 1 --python art/toolbar_icons.py
```

GitHub Pages serves the contents of `docs/` from the root of `gh-pages`. Publish the tested tree after changing `docs/` on `main`. Keep generated puzzle files out of the site.
