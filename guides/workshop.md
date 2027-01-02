# Puzzle Workshop

[Open the workshop](https://corykacal.github.io/All-Potential-Puzzles/) or open [docs/index.html](../docs/index.html) locally. Generation, solving, 3D previews and export run in your browser without installation.

## Design and print

1. Choose a puzzle. **Relay** opens by default. Where available, choose a difficulty, then use **New challenge** or **New puzzle** to change the seed. Small catalogs can repeat designs.
2. **Expert** difficulty selects a demanding preset. **Expert controls** exposes the seed and generation settings. Choose difficulty first because changing it reloads the preset. **3D print settings** adjusts size and clearances. Choose your **Fit test result** there and the gaps are set for your printer. [How to print the test](print_fit.md). **Auto** tries Medium on a 220 × 220 mm bed, then Small if needed. Check the actual plate dimensions.
3. Compare **Start state** and **Win state**. Drag to rotate and scroll or pinch to zoom. Press **Play** under **How to solve**. Press **Next** during a move to finish it immediately. Rapid clicks advance one step each. **Previous** works in reverse.
4. Inspect **Print plate**. Download the plate or individual parts as STL or 3MF. The 3MF preserves named objects. Slice at 100% in millimeters. Check bed size, supports, gaps and first layers. Physical fit remains untested.
5. **Print how to play** gives you four illustrated steps on one page. **Download challenge PDF** saves the current challenge with its settings, pictures and rules. Both keep the answer hidden. Check [which parts you can reuse](kits.md).
6. **Save recipe** records the settings and layout. **Open recipe** checks the rebuilt layout. **Copy link** shares settings for the current generator. Keep your exported meshes and PDF together. Changes to the solver can produce different layouts from old seeds.

## Choose a challenge

Ferry, Breakwater, Crossgrain, Toggles, Blackout, Loop and Quilt are no longer offered on the website, because [judges found their goals unclear or not worth chasing](finding_good_puzzles.md#why-the-weak-ones-failed). Their engines and tests stay, and saved recipes and full puzzle links still open them. The links below use such a link.

| Family | Play and settings |
| --- | --- |
| [Ferry](../research/puzzles/ferry.md) | **Corner gap** is the first version. Move the empty square from the single notch to the opposite corner at the three notches. Choose 4–7 cells per side and 6–26 tiles, subject to fit. In **Grips**, lift the smooth key and slide the ribbed pieces. **Key lid** checks the tall key’s new berth with a lid. Both key versions offer three 5 × 5 kits or generated boards with 4–7 cells per side and 4–11 sliders plus the key. |
| [Sliders](../systems.py) | Align the raised grip with the single tactile V-notches on top and left. Slide one bar one square lengthwise per move. Bring the grip bar to the three right-hand notches. Choose 4–9 cells per side and 3–26 bars of length 2–4. |
| [Roll](https://corykacal.github.io/All-Potential-Puzzles/#roll) | Start on the single dot with 1 up. Tip across the bridges. Finish on six dots with 6 up. Any side can face you. Choose an even minimum from 8 to 32 rolls. |
| [Tilt](https://corykacal.github.io/All-Potential-Puzzles/#tilt) | Put a puck on each circle. Lower one edge at a time until every puck stops. Cover all four flags at once. Choose 4–18 tilts and filter the number of shortest routes. |
| [Snake](https://corykacal.github.io/All-Potential-Puzzles/#snake) | Turn the chain where two cubes meet until the brick becomes the picture. Pick one of 23 pictures or draw your own with 18 squares. |
| [Stopper](https://corykacal.github.io/All-Potential-Puzzles/#stopper) | Slide the blocks through the hole into the box, one at a time. Win when all of them are inside and the top is flat. A level has 3 or 4 blocks. Use **Try it** to slide them on screen. |
| [Key Bunch](https://corykacal.github.io/All-Potential-Puzzles/#keybunch) | Slide three jagged keys through one tight ring, one key at a time. Win when the gold key is in your hand. Use **Try it** to slide them on screen. |
| [Loop](https://corykacal.github.io/All-Potential-Puzzles/#%7B%22version%22%3A1%2C%22family%22%3A%22loop%22%2C%22level%22%3A1%2C%22size%22%3A1%2C%22seed%22%3A42%2C%22params%22%3A%7B%7D%7D) | Start on six dots. Turn one handle a quarter turn. Keep the track in one loop after every turn. Finish with two handles at flags and four at dots. |
| [Quilt](https://corykacal.github.io/All-Potential-Puzzles/#%7B%22version%22%3A1%2C%22family%22%3A%22quilt%22%2C%22level%22%3A1%2C%22size%22%3A1%2C%22seed%22%3A42%2C%22params%22%3A%7B%7D%7D) | Flip whole rows or columns to match the notches on the goal sheet. Use **Try it** to see the two kinds of flips. All tiles are identical. |
| [Blackout](https://corykacal.github.io/All-Potential-Puzzles/#%7B%22version%22%3A1%2C%22family%22%3A%22blackout%22%2C%22level%22%3A1%2C%22size%22%3A1%2C%22seed%22%3A42%2C%22params%22%3A%7B%7D%7D) | Flip and turn the loose plates until no hole goes straight through the stack. Use every plate. Choose a 5–8 cell grid, 3–5 layers including the tray and 1, 2, 4, 8 or 16 winning alignments. |
| [Breakwater](../docs/breakwater.js) | Match every domino and the raised dot to the goal diagram. Turn two parallel dominoes a quarter turn in a 2 × 2 square. **Fixed dot** keeps the dot in the center and requires an open path after each turn. Under **Protected**, avoid edges that were open before the turn. **[Moving dot](dot.md)** allows swapping the dot tile with a domino and drops the open-path rule. |
| [Dials](../research/tracks/dial_transfer.md) | Turn the discs by their horned gates, bring the gates together and slide the shared pin out between them without lifting. The slots branch, and many branches are dead ends. Difficulty counts the fewest disc turns, one disc at a time between crossings. The [walkthrough](../research/gates/convex_words.md#a-network-of-sliding-passages) first minimizes pin crossings. Among equally short routes it picks the fewest disc turns, then the least total rotation. A longer route can still take fewer turns. Choose 2 or 3 discs, 5 or 6 rings and a range of crossings. Saved links to the first design, one unbranched slot per disc, still open it. |
| [Interlocks](../research/puzzles/false_twin.md) | Join groups with straight axial slides. **False Twin** uses four identical pieces in a 4 × 4 × 2 block. Its second locked packing is specific to that design. **Change pieces** opens **Custom box** with 2–12 pieces of potentially different shapes, width and depth of 4–10 cells and height of 2–8. |
| [Relay](../research/puzzles/wire_projection.md) | Free the split ring through gates in 2–4 rails and 3–4 sectors. Count each gate crossed. Rail spacing of 18–30 mm scales both parts. **Expert** at seed 42 gives Relay. For Switchback use **Expert controls** with 3 rails, 4 sectors, 9 crossings and rank 1. |
| [Crossgrain](../research/puzzles/comb_puzzle.md) | Start with plain letters up in rows ABC, DEF, GHI. Find the other complete fit with the underlined letters up. Lift or place one tile at a time and keep at most four loose, including the one in your hand. Changing the tooth pattern requires a matching set of nine tiles. |
| [Toggles](workshop_concepts.md) | Start with all six pegs toward you and finish with all six away in six turns. Turn one tile end for end in its pocket. Choose **Try it** to turn tiles on screen. Check the pegs by eye. The default print has a tray and six identical tiles. Four optional bars can check the fit. **Open**, **Shell** and **Restricted** use the same kit and allow different move orders. |

## Compare solver length

Shortest length has predicted human time on sliding-block puzzles and much less well on Sokoban. Keep the seed fixed when comparing presets. Here are solver results for seed 42. Each row keeps the board dimensions and piece count fixed. Standard Ferry, Sliders and Breakwater reuse the same printed parts at every level. Interlocks, Dials and Relay can change shape.

| Puzzle and measured quantity | Easy | Medium | Hard | Expert |
| --- | ---: | ---: | ---: | ---: |
| Ferry · Corner gap, minimum slides | 4 | 8 | 13 | 25 |
| Sliders, minimum slides | 5 | 12 | 25 | 43 |
| Breakwater · Moving dot, minimum moves | 2 | 8 | 9 | 12 |
| Breakwater · Fixed dot, minimum flips | 2 | 9 | 11 | 15 |
| Relay, minimum crossings | 2 | 3 | 4 | 5 |
| Dials, minimum disc turns | 13 | 21 | 39 | 52 |
| Roll, minimum edge turns | 8 | 16 | 20 | 32 |
| Tilt, minimum full tilts | 4 | 8 | 12 | 18 |
| Snake, dead ends folding blind, heart, seed 42 | 679 | 2,545 | 4,839 | 11,785 |
| Stopper, minimum slides with 3, 3, 4 and 4 blocks | 4 | 6 | 6 | 8 |
| Key Bunch, minimum slides | 10 | 16 | 22 | 43 |
| Loop, minimum quarter turns | 4 | 6 | 8 | 10 |
| Quilt, minimum sweeps on 3 × 3 with neighbors | 4 | 7 | 8 | 10 |
| Blackout, winning alignments out of 512 | 16 | 8 | 4 | 1 |

Interlocks measures how many ways the finished block can first split on an optimal assembly plan. The four levels allow 6–18, 4, 2 and 1 openings respectively. For larger builds, [try ten pieces](https://corykacal.github.io/All-Potential-Puzzles/#interlocks-10) or select **Change pieces**. Crossgrain has a fixed transfer constraint. Toggles offers three rules with the same minimum length.

Human difficulty varies. Narrow filters can force ties, and different seeds can overlap. The displayed score applies to the current design.

## Reset and assembly

Match the tray notches to the challenge sheet and use the start diagram to place the pieces. **Underside label** identifies the kit. Use **Label** to inspect it. Interlocks uses a separate fitted stand and Relay uses a reset token. **None** omits these optional labels, stand and token.

In [Relay](https://corykacal.github.io/All-Potential-Puzzles/#relay), match the frame openings to **Reset map**. The dot marks the starting pocket. Choose **Reassemble** to follow the return path from a loose ring. Keep the split facing the hub. Use **How to solve** to free the ring again.

The digital recovery tests shuffle intact, uncolored parts. They check setup marks, matching shapes, and orientation cues on selected kits. A real drop can damage a part, and readers can interpret markings differently. The [fit guide](print_fit.md) has a small gauge to print first and the gap to set for each puzzle. Print fit, impact resistance and first-time player comprehension still need physical trials.

Preview Ferry's **Key lid** with **Check fit**. Print lip up. Seat the tall key and lower the lid lip down with its V-notch at the back. Never force it.

Use **Reassemble** for Dials too. Print the spindle and pin wide ends down and both caps opening up. Stand the pin beside the spindle and lower the discs over both, the most-notched disc first and the one-notch disc on top. Each slot should leave its wide round hole clockwise. Screw the large cap onto the spindle and the small cap onto the pin, clockwise by hand until they stop. Check free rotation. The pin slides but cannot fall out, and leaves only where the gates line up. At Small and Medium print sizes, Easy and Medium difficulty fit on one 220 mm bed. Hard takes two beds and Expert up to three.

The [MIT-licensed thread generator](../docs/fastener.js) draws on the [BOSL2 trapezoidal thread reference](https://github.com/BelfrySCAD/BOSL2/wiki/threading.scad#module-trapezoidal_threaded_rod). The right-hand screw uses a 2.4 mm pitch, 8.4 mm thread length and 0.45 mm stack play. Its radial clearance follows the pin gap from 0.32 to 0.5 mm. The pin has a 6 mm thread of the same pitch. Its clearance stops at 0.4 mm, because a short cap tilts more and would hold by too little. The discs stand 5.4 mm above the table, so the pin's foot stays off it when they tip.

## Search limits

Scores apply to the stated rules. Human difficulty varies. An unsuccessful sample leaves feasibility open. Try another seed or wider filters.

- **Ferry** counts single-square slides. Corner gap samples up to 320 layouts, or 960 for 26 tiles on 7 × 7, with a 100-slide cutoff. Key kits enumerate packings. Generated key boards sample 48 layouts, up to 192 with nine sliders on 7 × 7. Their 40-slide limit applies to the pictured start.
- **Sliders** enumerates the positions reachable in the standard kit's lane arrangement. Other settings try 160 layouts with 6,000 states each. Above six cells per side or 13 bars the search tries 48 with 2,500 expansions each and searches through 100 slides.
- **Breakwater** searches backward from the target on 5 × 5, and on 7 × 7 with the fixed dot. For larger boards it checks a route against a lower bound. With the moving dot, a swap counts as one move.
- **Dials** tries up to 12 stacks and changes one disc at a time, 400 times each, to reach the requested crossings with enough choices. It rejects a disc when cutting its narrow necks would free a piece of 5% of the disc area or more. Easy and Medium use two discs, Hard and Expert three. The [branch test](../test_dial_branches.js) solves the exported shapes again without using the generator's answer. Nobody has printed or played this version yet.
- **Interlocks** enumerates four-copy packings. Custom boxes rank nine partitions, or 18 at Expert, by required group size and initial splits.
- **Relay** enumerates gate trees for two or three rails. Four rails search only routes visiting every pocket once. Clearance assumes ideal rigid parts.
- **Crossgrain** has two complete fits. The transfer takes 18 lifts and placements with four tiles off the tray at peak. The proof assumes one action at a time.
- **Toggles** has 684 shortest orders in Open, 648 in Shell and 36 in Restricted. All three take six turns. The optional checking bars cost no turns.

## How Roll goes from one to six

[Open Roll](https://corykacal.github.io/All-Potential-Puzzles/#roll). Put the die on the single dot with 1 facing up. Roll across a narrow bridge onto the next square. You can roll back. Win by landing on the six dots with 6 facing up. Keep the die on the track, without sliding or spinning.

The [rolling die experiment](../research/puzzles/rolling_mission.md) tracks how each tip changes a die’s orientation. For this goal the [generator](../docs/roll.js) only needs the location of the one-dot face. When that face points down, 6 points up. The same sequence works for all four starting rotations.

Each seed grows a connected network of bridges on a 5 × 5 grid, opens loops and removes dead ends. The solver counts the fewest rolls to finish with 6 up. It rejects boards where a shortest crossing already does this. The [independent test](../test_roll.js) recovers the die, pads, bridges and endpoint pips from shuffled solids, searches full die orientations and checks all four ways to start. Grip, print fit and first-time play still need hands-on testing.

## How Tilt moves four pucks together

[Open Tilt](https://corykacal.github.io/All-Potential-Puzzles/#tilt). Keep the V-notch at the top. Put a puck on each recessed circle. Lower one edge and wait for all four pucks to stop. A puck already against a wall stays put. Cover all four recessed flags at once. A wrong move always leaves a way to win under these rules.

Choose **Try it** to lower an edge with a button or arrow key. Playing with a printed tray? Choose **Match tray**, tap where each puck stopped and select **Use position**. Keep the V-notch at the top. Only positions reachable by full tilts are accepted. If the dots don't match a legal stop, check for a stuck puck or return the pucks to the circles.

**Hint** shows one move from your current position. For the rest of the route, go straight from **Try it** to **How to solve** and use **From my tray**. Switch back to **Try it** to keep playing. **Restart** restores the original start. Practice leaves the challenge PDF, solution text, recipe and print files unchanged.

The [Three Clocks experiment](../research/travel/three_clocks.md) asks how much harder it is to land every puck together than to ignore one. The [generator](../docs/tilt.js) carves four winding lanes, computes all reachable stops and searches backwards from a candidate finish. It rejects a board if a legal move could strand the player. At 12 tilts or more, removing **any** puck must shorten the solution. On Expert seed 42, any three need at most 16 tilts. All four need 18.

**Expert controls** offers a minimum of 4–18 tilts. Choose **Any** to leave the route count open. For an exact count, choose 1–2 routes for 4–7 tilts, 1–3 for 8–11, or 1–4 for 12–18. These are generation limits. A maze can have more shortest routes. The [independent search](../test_tilt_generated.js) checks every filter across four seeds and compares the walls after accounting for rotations, reflections and rearranged mazes.

When several shortest routes exist, the guide uses the [wrong-turn experiment](../research/tilt/repair_puzzle.md#how-the-physical-tray-handles-mistakes). Lower the wrong edge once, then finish the remaining directions. Count the extra tilts needed to win. Try all three alternatives at each step, including blocked moves. The guide minimizes the worst repair first, then the total across these cases.

The [digital drop test](../test_tilt_drop.js) recovers the starts and goals from shuffled single-color solids without a sheet. The model assumes straight slides to a wall. Nudge a sticking puck straight to its stop. Friction, diagonal drift and impact resistance still need physical trials.

## How Loop makes you borrow turns

[Open Loop](https://corykacal.github.io/All-Potential-Puzzles/#%7B%22version%22%3A1%2C%22family%22%3A%22loop%22%2C%22level%22%3A1%2C%22size%22%3A1%2C%22seed%22%3A42%2C%22params%22%3A%7B%7D%7D) and choose **Try it**. Tap a handle. If the turn splits the track in two, it turns back. On a printed board, trace one continuous line from any point. Go straight across each bridge. If you get back to the start without covering every track, undo the turn. A wrong turn costs nothing once undone.

Start with all six handles pointing to dots. The two flagged handles must change direction. All four others must finish on their dots. Turning either flag first breaks the loop. Try another handle, then see whether a flag can turn. **Hint** uses your current position. **How to solve** starts from the printed setup.

The [One Necklace result](../research/puzzles/weave_puzzle.md#consequences-for-playing-and-designing) gives an exact count. Each handle joins two pairs of track ends. Trace the starting loop and record each handle as you pass it. Each appears twice. Link two handles if their visits alternate. Starting at either flag, find the shortest chain of links to a handle you can turn first. If that distance is *d*, the two flags and their helpers need exactly **2 + 2d** turns. Each helper turns once and later turns back. The [generator](../docs/loop.js) requires the flags to alternate, both to be blocked initially and every knob to be usable. It checks the predicted length by searching legal turns.

On Expert seed 42 with one overpass, both flags need all four helpers. The fastest solution takes ten turns. The [independent test](../test_loop.js) checks all 64 knob settings on each sampled board. The [digital drop test](../test_loop_drop.js) recovers the sockets, raised tracks, overpasses, dots and flags from anonymous solids without a sheet. The board leaves it to the player to turn one knob at a time and keep a single loop. Actual bridge quality, knob fit and ease of tracing need physical trials.

## How Quilt turns a single tile

[Open Quilt](https://corykacal.github.io/All-Potential-Puzzles/#%7B%22version%22%3A1%2C%22family%22%3A%22quilt%22%2C%22level%22%3A1%2C%22size%22%3A1%2C%22seed%22%3A42%2C%22params%22%3A%7B%7D%7D). Put the tray notch at the top and start every tile with its notch on the upper edge toward the left. Choose **Try it**. The gold squares in the goal need their notches on the bottom edge toward the right.

1. Sweep **Row 1**. Flip each tile in the top row top to bottom, keeping it in its own square.
2. Sweep **Column 1**. Pinch the bottom-left and top-right corners of each tile in that column and flip it over the diagonal between your fingers.
3. Repeat the same row and column in that order. Look at the top-left square. Only its notch changed.

**Neighbors** also lets you flip two adjacent rows or two adjacent columns in one sweep. **Single** allows one line per sweep. In **Expert controls**, choose three or four columns and a shortest solution length. Try three columns, Neighbors and seed 392 at eight sweeps for the [research diagonal](../research/puzzles/hand_probe.md). It has 16 shortest solutions. Seed 70 at nine sweeps exchanges two marks and admits 288 shortest solutions.

The [solver](../docs/quilt-search.js) records whether each row and column has flipped an odd number of times and which tiles have turned halfway around. The [independent search](../test_quilt_search.js) follows the physical notches instead. The two agree on minimum length and shortest solution count for all 511 nonempty pictures on nine tiles and 4,095 on twelve under both rules. The [drop test](../test_quilt_drop.js) recovers the tray and tiles from single-color exports. Players enforce the flip axes and the whole-line rule. Fit, grip and first-time play still need physical trials.

## Which parts can I keep?

**New puzzle** on Roll, Tilt or Loop changes the board. Reuse the die at the same edge length, the four pucks at the same lane width and clearance, or the six knobs at the same cell width and clearance. Use the parts menu to print just the new board. The seed selects a design. Increase the measured minimum to get a longer solution.

Old links and version 1 recipes still open the original fixed boards with their matching sheets. Use **Reset** under Design to switch to generated boards. The [kit guide](kits.md) lists what you can reuse across the Workshop.

## How Blackout checks a stack

Place the empty tray on a light background and lay out the loose plates. No starting arrangement is required. Put all the plates in the tray, then look straight down through the holes. If you can see the background through a square, try another turn or flip. Print in opaque material. A faint glow through plastic or a reflection on a wall can be misleading.

The [sliding mask experiment](../research/observation/mirror_budget.md#turning-lights-into-travel-allowances) counts straight passages where holes line up. [Blackout](../docs/blackout.js) applies that test to a stack of square plates. A square stays open only when the tray and every plate have a hole there. The order of the layers has no effect.

Each loose plate has eight distinct orientations. With three loose plates the solver checks all 512 combinations against the fixed tray. It also removes each layer in turn and rejects a kit if any smaller stack can block every hole. Each plate has one more hole than the previous one, so even single-color pieces can be identified by the counts on the sheet.

At Expert, seed 42, the 6 × 6 tray and three plates have just one winning alignment. **How to solve** shows the next plate face up and the openings left after placing it. The [independent check](../test_blackout.js) reconstructs the windows from the exported solids, checks all orientations and replays the movement. The generator tries up to 480 candidate sets per seed, then uses the verified seed 42 set for those settings if necessary. Seeds can repeat.

The count assumes flat, aligned plates and straight sightlines. The square openings are 56% of the grid pitch. Warping, sideways play, tilted viewing and real material opacity still need bench tests.

## Contributing

Start with the [PROCEDURAL workflow](../CONTRIBUTING.md#procedural) and [engine guide](../docs/AGENTS.md). If the move rule or minimum is still in question, use the [THEORY workflow](../CONTRIBUTING.md#theory) to test it. See [kit reuse](workshop_kits.md) for part compatibility and [Workshop style](workshop_style.md) for the player experience.

Load the family script in [index.html](../docs/index.html) after [core.js](../docs/core.js) and before [workshop.js](../docs/workshop.js). Register the engine in `PuzzleLab.engines` as [Crossgrain](../docs/comb.js) does. Connect [controls](../docs/options.js) and any [physical versions](../docs/forms.js). [STL](../docs/geometry.js) and [3MF](../docs/three-mf.js) share placed meshes. Run a focused check first, then the full suite from the repository root with Node 22.2 or later.

```sh
node test_comb.js
node --test --test-concurrency=1 "test_*.js"
```

Give a new puzzle its icon and its card with one command. It renders the same solids that the Workshop exports. [Workshop style](workshop_style.md#render-pictures-from-the-parts) explains the setup and the other pictures.

```sh
python art/render_workshop_icons.py --model comb
```

GitHub Pages serves the contents of `docs/` from the root of `gh-pages`. Publish the tested tree after changing `docs/` on `main`. Keep generated puzzle files out of the site.
