# Puzzle Workshop

[Open the workshop](https://corykacal.github.io/All-Potential-Puzzles/) or open [docs/index.html](docs/index.html) locally. Generation, solving, 3D previews and export run in your browser without installation.

## Design and print

1. Choose a family. Ferry offers three physical versions. Where available, choose a difficulty, then use **New challenge** or **New puzzle** to change the seed. Small catalogs can repeat designs. Toggles has a rule selector instead.
2. **Expert** difficulty selects a demanding preset. **Expert controls** exposes the seed and generation settings. Choose difficulty first because changing it reloads the preset. **3D print settings** adjusts size and clearances. **Auto** tries Medium on a 220 × 220 mm bed, then Small if needed. Check the actual plate dimensions.
3. Compare **Start state** and **Win state**. Drag to rotate and scroll or pinch to zoom. Press **Play** under **How to solve**. Press **Next** during a move to finish it immediately. Rapid clicks advance one step each. **Previous** works in reverse.
4. Inspect **Print plate**. Download the plate or individual parts as STL or 3MF. The 3MF preserves named objects. Slice at 100% in millimeters. Check bed size, supports, gaps and first layers. Physical fit remains untested.
5. **Print how to play** gives you four illustrated steps on one page. **Download challenge PDF** saves the current challenge with its settings, pictures and rules. Both keep the answer hidden. Check [which parts you can reuse](KITS.md).
6. **Save recipe** records the settings and layout. **Open recipe** checks the rebuilt layout. **Copy link** shares settings for the current generator. Keep your exported meshes and PDF together. Changes to the solver can produce different layouts from old seeds.

## Choose a challenge

| Family | Play and settings |
| --- | --- |
| [Ferry](research/ferry.md) | **Corner gap** opens by default. Move the empty square from the single notch to the opposite corner at the three notches. Choose 4–7 cells per side and 6–26 tiles, subject to fit. In **Grips**, lift the smooth key and slide the ribbed pieces. **Key lid** checks the tall key’s new berth with a lid. Both key versions offer three 5 × 5 kits or generated boards with 4–7 cells per side and 4–11 sliders plus the key. |
| [Sliders](systems.py) | Align the raised grip with the single tactile V-notches on top and left. Slide one bar one square lengthwise per move. Bring the grip bar to the three right-hand notches. Choose 4–9 cells per side and 3–26 bars of length 2–4. |
| [Roll](https://corykacal.github.io/All-Potential-Puzzles/#roll) | Start at the single notch. Tip the die along the bridges. Reach the three notches with the top and front faces shown in **Win**. You may backtrack. Choose 4, 8, 16, 20, 24 or 32 rolls under **Expert controls**. |
| [Tilt](https://corykacal.github.io/All-Potential-Puzzles/#tilt) | Tilt the whole tray to cover four rings at the same time. Let every puck stop against a wall. Choose 4–18 tilts and the number of different shortest routes. One tray and four identical pucks play all 985 starts. |
| [Blackout](https://corykacal.github.io/All-Potential-Puzzles/#blackout) | Flip and turn the loose plates until no hole goes straight through the stack. Use every plate. Choose a 5–8 cell grid, 3–5 layers including the tray and 1, 2, 4, 8 or 16 winning alignments. |
| [Breakwater](docs/breakwater.js) | Match every domino and the raised dot to the goal diagram. Turn two parallel dominoes a quarter turn in a 2 × 2 square. **Fixed dot** keeps the dot in the center and requires an open path after each turn. Under **Protected**, avoid edges that were open before the turn. **[Moving dot](DOT.md)** allows swapping the dot tile with a domino and drops the open-path rule. |
| [Dials](research/dial_transfer.md) | Turn the tabs and guide the shared pin through every rim without lifting. Difficulty counts the fewest disc turns, one spoke at a time. The [walkthrough](research/convex_words.md#a-network-of-sliding-passages) first minimizes pin crossings. Among equally short routes it picks the fewest disc turns, then the least total rotation. A longer route can still take fewer turns. Choose 2–6 discs, 5–13 intervals and 1–5 turn pairs per disc. **Research 57** fixes the reference tracks. |
| [Interlocks](research/false_twin.md) | Join groups with straight axial slides. **False Twin** uses four identical pieces in a 4 × 4 × 2 block. Its second locked packing is specific to that design. **Change pieces** opens **Custom box** with 2–12 pieces of potentially different shapes, width and depth of 4–10 cells and height of 2–8. |
| [Relay](research/wire_projection.md) | Free the split ring through gates in 2–4 rails and 3–4 sectors. Count each gate crossed. Rail spacing of 18–30 mm scales both parts. **Expert** at seed 42 gives Relay. For Switchback use **Expert controls** with 3 rails, 4 sectors, 9 crossings and rank 1. |
| [Crossgrain](research/comb_puzzle.md) | Start with plain letters up in rows ABC, DEF, GHI. Find the other complete fit with the underlined letters up. Lift or place one tile at a time and keep at most four loose, including the one in your hand. Changing the tooth pattern requires a matching set of nine tiles. |
| [Toggles](workshop_concepts.md) | Start with all six pegs toward you and finish with all six away in six turns. Turn one tile end for end in its pocket. Check each move with the gauges. **Open**, **Shell** and **Restricted** use the same kit and allow different move orders. |

## Compare difficulty

Keep the seed fixed when comparing presets. Here are solver results for seed 42. Each row keeps the board dimensions and piece count fixed. Standard Ferry, Sliders and Breakwater reuse the same printed parts at every level. Interlocks, Dials and Relay can change shape.

| Puzzle and measured quantity | Easy | Medium | Hard | Expert |
| --- | ---: | ---: | ---: | ---: |
| Ferry · Corner gap, minimum slides | 4 | 8 | 13 | 25 |
| Sliders, minimum slides | 5 | 12 | 25 | 43 |
| Breakwater · Moving dot, minimum moves | 2 | 8 | 9 | 12 |
| Breakwater · Fixed dot, minimum flips | 2 | 9 | 11 | 15 |
| Relay, minimum crossings | 2 | 3 | 4 | 5 |
| Dials, minimum single-spoke turns | 18 | 54 | 90 | 342 |
| Roll, minimum edge turns | 8 | 16 | 20 | 32 |
| Tilt, minimum full tilts | 4 | 8 | 12 | 18 |
| Blackout, winning alignments out of 512 | 16 | 8 | 4 | 1 |

Interlocks measures how many ways the finished block can first split on an optimal assembly plan. The four levels allow 6–18, 4, 2 and 1 openings respectively. For larger builds, [try ten pieces](https://corykacal.github.io/All-Potential-Puzzles/#interlocks-10) or select **Change pieces**. Crossgrain has a fixed transfer constraint. Toggles offers three rules with the same minimum length.

Human difficulty varies. Narrow filters can force ties, and different seeds can overlap. The displayed score applies to the current design.

## Reset and assembly

Match the tray notches to the challenge sheet and use the start diagram to place the pieces. **Underside label** identifies the kit. Use **Label** to inspect it. Interlocks uses a separate fitted stand and Relay uses a reset token. **None** omits these optional labels, stand and token.

In [Relay](https://corykacal.github.io/All-Potential-Puzzles/#relay), match the frame openings to **Reset map**. The dot marks the starting pocket. Choose **Reassemble** to follow the return path from a loose ring. Keep the split facing the hub. Use **How to solve** to free the ring again.

The digital recovery tests shuffle intact, uncolored parts. They check setup marks, matching shapes, and orientation cues on selected kits. A real drop can damage a part, and readers can interpret markings differently. Print fit, impact resistance and first-time player comprehension still need physical trials.

Preview Ferry's **Key lid** with **Check fit**. Print lip up. Seat the tall key and lower the lid lip down with its V-notch at the back. Never force it.

Use **Reassemble** for Dials too. Print the spindle and pin wide ends down and cap opening up. Stack the most-notched disc first with the one-notch disc on top. Each slot should bend clockwise from its closed end. Hand-tighten clockwise to the shoulder. Check free rotation, align the closed ends and insert the loose pin from above.

The [MIT-licensed thread generator](docs/fastener.js) draws on the [BOSL2 trapezoidal thread reference](https://github.com/BelfrySCAD/BOSL2/wiki/threading.scad#module-trapezoidal_threaded_rod). The right-hand screw uses a 2.4 mm pitch, 8.4 mm thread length, 0.32 mm radial clearance and 0.45 mm stack play.

## Search limits

Scores apply to the stated rules. Human difficulty varies. An unsuccessful sample leaves feasibility open. Try another seed or wider filters.

- **Ferry** counts single-square slides. Corner gap samples up to 320 layouts, or 960 for 26 tiles on 7 × 7, with a 100-slide cutoff. Key kits enumerate packings. Generated key boards sample 48 layouts, up to 192 with nine sliders on 7 × 7. Their 40-slide limit applies to the pictured start.
- **Sliders** enumerates the positions reachable in the standard kit's lane arrangement. Other settings try 160 layouts with 6,000 states each. Above six cells per side or 13 bars the search tries 48 with 2,500 expansions each and searches through 100 slides.
- **Breakwater** searches backward from the target on 5 × 5, and on 7 × 7 with the fixed dot. For larger boards it checks a route against a lower bound. With the moving dot, a swap counts as one move.
- **Dials** considers up to 100 candidates with 50,000 states each and 600,000 per batch. **Nested** requires at least twice the disc count plus one interval, with at most 4,096 radial runs.
- **Interlocks** enumerates four-copy packings. Custom boxes rank nine partitions, or 18 at Expert, by required group size and initial splits.
- **Relay** enumerates gate trees for two or three rails. Four rails search only routes visiting every pocket once. Clearance assumes ideal rigid parts.
- **Crossgrain** has two complete fits. The transfer takes 18 lifts and placements with four tiles off the tray at peak. The proof assumes one action at a time.
- **Toggles** has 684 shortest orders in Open, 648 in Shell and 36 in Restricted. All three take six turns. Gauge placement is free.

## How Roll fits three routes on one board

The [rolling die experiment](research/rolling_mission.md) showed how a lane of eight rolls can change which faces point up and forward. [Roll](docs/roll.js) uses a reflected R lane above a straight crossing and an X lane below. Each square joins its neighbors only across raised bridges. Cross in either direction as often as needed. The only goal is to arrive with the pictured faces.

With 6 up and 2 toward you, try reaching the three notches with 2 up and 3 toward you. The direct crossing leaves both original faces unchanged. This is the 32-roll Expert challenge at seed 42.

The solver searches by square and orientation. From each of the 24 starting orientations, exactly 12 goal orientations are reachable. The [independent test](test_roll.js) reconstructs the track and die from the exported solids and checks all 576 combinations. It also checks the midpoint of each animated tip. Players must keep the die on the connected squares and avoid lifting, sliding or spinning it. Real-world grip, print fit and usability still need testing.

## How Tilt moves four pucks together

[Open Tilt](https://corykacal.github.io/All-Potential-Puzzles/#tilt). Put the V-notch at the top and match the four dots in **Start**. Lower one edge and wait for all four pucks to stop. A puck already against a wall stays put. Cover all four recessed rings at once. A wrong move always leaves a way to win under these rules.

Choose **Try it** to lower an edge with a button or arrow key. Playing with a printed tray? Choose **Match tray**, tap where each puck stopped and select **Use position**. Keep the V-notch at the top. Only positions reachable by full tilts are accepted. If the dots don't match a legal stop, check for a stuck puck or reset from the challenge sheet.

**Hint** shows one move from your current position. For the rest of the route, go straight from **Try it** to **How to solve** and use **From my tray**. Switch back to **Try it** to keep playing. **Restart** restores the original start. Practice leaves the challenge PDF, solution text, recipe and print files unchanged.

The [Three Clocks experiment](research/three_clocks.md) asks how much harder it is to land every puck together than to ignore one of them. Try Expert at seed 42. Any three pucks can reach their rings in at most 15 tilts. All four need 18, with five shortest routes. Tilt uses four compact lanes. Its distances come from [searching this tray](docs/tilt.js) independently of the modular construction in Three Clocks.

The solver starts at Win, finds 1,630 reachable positions and searches backward along the recorded moves. It offers 985 starts with every ring uncovered and a minimum of 4–18 tilts. An exact route count appears in **Expert controls** when at least two starts match. **New challenge** changes the start while keeping the same parts. The [independent search](test_tilt.js) checks the distances, route counts and results with one puck omitted.

When several shortest routes exist, the guide uses the [wrong-turn experiment](research/repair_puzzle.md#how-the-physical-tray-handles-mistakes) with a single edge substitution. Imagine lowering the wrong edge once, then finishing the remaining directions as written. Count the extra tilts needed to win. Try all three alternatives at each step, including blocked moves. The guide minimizes the worst repair first, then the total across these cases. On Expert seed 42 the worst repair falls from 17 to 15 extra tilts compared with taking the first shortest route. Both guides take 18 tilts when followed correctly. The [independent check](test_tilt_mistake.js) covers all 1,786 shortest routes across the 985 starts.

The [digital drop test](test_tilt_drop.js) recovers the tray orientation and targets from rotated solids, places interchangeable pucks using the sheet and replays the motion. The model assumes straight slides to a wall. It shows the centers of the lanes within the available clearance. Check the floor and grooves for roughness. Nudge a sticking puck straight to the wall. Friction, diagonal drift and impact resistance still need physical trials.

## How Blackout checks a stack

Place the empty tray on a light background and lay out the loose plates. No starting arrangement is required. Put all the plates in the tray, then look straight down through the holes. If you can see the background through a square, try another turn or flip. Print in opaque material. A faint glow through plastic or a reflection on a wall can be misleading.

The [sliding mask experiment](research/mirror_budget.md#turning-lights-into-travel-allowances) counts straight passages where holes line up. [Blackout](docs/blackout.js) applies that test to a stack of square plates. A square stays open only when the tray and every plate have a hole there. The order of the layers has no effect.

Each loose plate has eight distinct orientations. With three loose plates the solver checks all 512 combinations against the fixed tray. It also removes each layer in turn and rejects a kit if any smaller stack can block every hole. Each plate has one more hole than the previous one, so even single-color pieces can be identified by the counts on the sheet.

At Expert, seed 42, the 6 × 6 tray and three plates have just one winning alignment. **How to solve** shows the next plate face up and the openings left after placing it. The [independent check](test_blackout.js) reconstructs the windows from the exported solids, checks all orientations and replays the movement. The generator tries up to 480 candidate sets per seed, then uses the verified seed 42 set for those settings if necessary. Seeds can repeat.

The count assumes flat, aligned plates and straight sightlines. The square openings are 56% of the grid pitch. Warping, sideways play, tilted viewing and real material opacity still need bench tests.

## Contributing

Start with the [PROCEDURAL workflow](CONTRIBUTING.md#procedural) and [engine guide](docs/AGENTS.md). If the move rule or minimum is still in question, use the [THEORY workflow](CONTRIBUTING.md#theory) to test it. See [kit reuse](WORKSHOP_KITS.md) for part compatibility and [Workshop style](WORKSHOP_STYLE.md) for the player experience.

Load the family script in [index.html](docs/index.html) after [core.js](docs/core.js) and before [workshop.js](docs/workshop.js). Register the engine in `PuzzleLab.engines` as [Crossgrain](docs/comb.js) does. Connect [controls](docs/options.js) and any [physical versions](docs/forms.js). [STL](docs/geometry.js) and [3MF](docs/three-mf.js) share placed meshes. Run a focused check first, then the full suite from the repository root with Node 22.2 or later.

```sh
node test_comb.js
node --test --test-concurrency=1 "test_*.js"
```

To reproduce the icon sheets, run these commands from the repository root with Node and Blender 5.2 on your path. The [puzzle render](art/render_workshop_icons.py) reads [workshop solids](art/icon_models.js) in memory. The [toolbar render](art/toolbar_icons.py) models the controls with the same materials and lighting.

```sh
blender -b --factory-startup -noaudio -t 3 --python-exit-code 1 --python art/render_workshop_icons.py
blender -b --factory-startup -noaudio -t 3 --python-exit-code 1 --python art/toolbar_icons.py
```

GitHub Pages serves the contents of `docs/` from the root of `gh-pages`. Publish the tested tree after changing `docs/` on `main`. Keep generated puzzle files out of the site.
