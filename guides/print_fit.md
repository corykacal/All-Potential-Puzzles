# Will the parts fit?

Every puzzle here has small gaps between its moving parts. Too little gap and they stick. Too much and they rattle, or slip past a stop. Printers differ, so print one small test first and set the gap from it. If you skip the test, the Workshop uses loose settings.

Nobody has recorded a test print of these puzzles yet. The numbers below come from measuring the exported shapes and from published tests on other people's printers. They assume a home filament printer with a 0.4 mm nozzle, 0.2 mm layers and PLA.

## Print a popular test first

The [Kickstarter × Autodesk FDM test](https://github.com/kickstarter/kickstarter-autodesk-3d/tree/master/FDM-protocol) is free under the Apache 2.0 license. Two common slicers already have it, so there is nothing to download.

- **Bambu Studio:** add a primitive and pick **ksr FDMTest**.
- **OrcaSlicer:** right-click the plate, open **Add Handy Model** and pick **Autodesk FDM Test**.
- **Other slicers:** download `ksr_fdmtest_v4.stl` from the page above.

One part of it is a row of five loose pins, each printed inside its own hole. The air around them is 0.2, 0.3, 0.4, 0.5 and 0.6 mm on each side. We measured this on the file.

1. Print it with the material, speed and layer height you will use for the puzzle. Keep it at 100% scale. Only the lowest 16 mm matters here, so you can cut off the rest to save time.
2. Pull the pins with your fingers. Use no tools.
3. Count the pins that come out.

If no pin comes out, fix the printer before you print a puzzle. Look for a wide first layer, too much plastic (flow), or a wrong scale.

## Set the gap

Open **3D print settings** in the [Workshop](https://corykacal.github.io/All-Potential-Puzzles/) and choose the number of pins under **Fit test result**. Every puzzle you open then gets gaps that suit your printer, and the saved files use them. The Workshop remembers the result in your browser. **Not tested** gives loose, safe gaps.

You can still set a gap by hand. A shared link keeps the gaps it was made with. The table shows what the Workshop chooses. Puzzles do not all count the gap the same way, so read your row.

| Puzzle | Setting | 5 pins | 4 pins | 3 pins, or not tested | 2 pins | 1 pin |
| --- | --- | --- | --- | --- | --- | --- |
| Interlocks | Part gap | 0.3 | 0.4 | 0.5 | 0.6 | 0.7 |
| Tilt | Puck clearance per side | 0.3 | 0.4 | 0.5 | 0.6 | 0.6 |
| Sliders | Piece gap | 0.45 | 0.6 | 0.75 | 0.9 | 1.0 |
| Snake | Gap per side | 0.15 | 0.2 | 0.25 | 0.3 | 0.3 |
| Stopper | Gap per side | 0.3 | 0.4 | 0.5 | 0.55 | too tight |
| Key Bunch | Gap per side | 0.35 | 0.45 | 0.55 | too tight | too tight |
| Dials | Pin clearance per side | 0.3 | 0.4 | 0.5 | too tight | too tight |
| Dials | Axle clearance per side | 0.3 | 0.4 | 0.4 | too tight | too tight |
| Relay, Roll | None | | | | | |

The table adds 0.1 mm to the smallest gap that worked, because a puzzle has longer faces than a pin and has to move many times. **Too tight** means that even the loosest build we tested has less air than your printer needs. Tune the printer and print the test again. Relay and Roll have wide gaps at every size.

[print-fit.js](../docs/print-fit.js) holds the same rules, and [test_print_fit.js](../test_print_fit.js) measures the built parts against them. On a Sliders board 4 cells wide with a four-cell bar, one bar fills the lane, so the gap is larger: 0.6, 0.8 and 1.0 for 5, 4 and 3 pins, and too tight below that.

Two places are closer than the table suggests. A Sliders bar in the middle of its lane has half the setting beside the tray wall. The ring of Key Bunch has 0.15 mm less than the setting above and below the keys.

## A finer test

The pins go up in steps of 0.1 mm and start at 0.2. For smaller steps, and for flat faces as well as round ones, print our own gauge.

```
node lab/fit_test.js fit_test.stl
```

This writes one plate of 129 × 54 mm with a gauge, a square tile and a round peg. It holds about 20 g of plastic if printed solid, and less with normal infill. No supports are needed.

Hold the gauge level. Try the tile in each square window, starting at 50 and going down. Then try the peg in each round hole. Find the smallest number that each one **drops through by its own weight**. Numbers are hundredths of a millimetre on each side, so 25 means 0.25 mm. Use the larger of the two results as the air you need. Sliders needs one and a half times that number, and Snake needs half of it.

## How much gap is enough

A gap is used up from both sides. If every printed face can be off by some error, a bar between two walls needs **more than twice that error on each side**. [How loose may a crossed-bar puzzle be?](../research/universal/crossbar_tolerance.md) works this out for bars that slide and turn in the plane. Its proof has had no second reader. Bending is left out.

| Each face is off by up to | Gap per side for bars that slide in channels |
| --- | --- |
| 0.1 mm | 0.35 mm |
| 0.2 mm | 0.5 mm |

Our own gauge tests the same thing directly. The tile drops through once the gap is larger than both errors together.

This is how the designs compare at their default gap. The last column is half the gap, the largest error that every face may have before the part can bind.

| Moving part | Gap per side | Largest error |
| --- | --- | --- |
| Interlocks, Tilt | 0.40 mm | 0.20 mm |
| [Freewheel](../lab/engine/freewheel/README.md), peg between plates | 0.40 mm | 0.20 mm |
| [Flower Bed](../lab/engine/roundblock/README.md) petals, [Latchkey](../lab/engine/latchkey/README.md) key, [Flush and Drawers](../lab/flush-drawers/README.md) bars | 0.35 mm | 0.17 mm |
| Freewheel, peg beside peg | 0.32 mm | 0.16 mm |
| [Key Bunch](../lab/engine/keybunch/README.md) keys | 0.30 mm | 0.15 mm |
| Sliders beside the wall | 0.25 mm | 0.12 mm |

In Sliders the air adds up along a row. Two long bars end to end share 1.0 mm, so each face may be off by about 0.16 mm.

Do not raise the gap of Flush alone. Its stops depend on it, and the [study](../research/universal/crossbar_tolerance.md) gives the sizes that have to change together.

## What others have measured

| Source | Finding |
| --- | --- |
| [Pareek and others, 2014](https://utw10945.utweb.utexas.edu/sites/default/files/2014-059-Pareek.pdf) | Separate 20 mm shafts could not be assembled below 0.25 mm on the diameter, which is 0.125 mm per side. |
| [Joints printed in place, 2025](https://www.mdpi.com/2227-7080/13/10/436) | 10 mm joints fused below 0.05 mm and turned best at 0.15 to 0.25 mm. |
| [Prusa](https://help.prusa3d.com/article/modeling-with-3d-printing-in-mind_164135) | Leave at least 0.3 mm between moving parts. The page does not say whether that is per side. |
| [University of Florida](https://makerspace.uflib.ufl.edu/services/3dprocess/recommended-software-for-3d-printing/designing-for-3d-printing-tolerances-on-the-mk4-and-xl/) | 0.15 to 0.20 mm is snug, 0.20 to 0.25 slides and 0.30 to 0.40 is loose. Per side or in total is not stated. |

Each study used its own printer. We found no measured study of flat sliding parts, which is what most of these puzzles use.

## Three things that spoil a fit

- **A wide first layer.** The bottom layer spreads by about 0.2 mm. Sliders bars have a 0.4 mm slope around the bottom edge to make room for it, and Interlocks pieces have 0.6 mm. Turn on elephant foot compensation in your slicer as well, and scrape off any lip.
- **Small round holes.** They come out [smaller than drawn](https://www.hubs.com/knowledge-base/how-design-parts-fdm-3d-printing/). That is why the gauge has round holes too.
- **Scaling the file.** Scaling a plate to 90% shrinks its gaps too. Change the size in the settings instead, which keeps the gap.

## When friction stops a puzzle

Some jams cannot be pushed through. Each move has a critical friction that depends only on its shape and on where you push. If the plastic is rougher than that, no push is strong enough. Plan with **0.5** for dry PLA on PLA, **0.6** as the worst case and **0.25** with candle wax. [The proofs](../research/puzzles/friction.md) and [a test of every formula](../lab/test_friction.py) are in the repository.

A direct test between printed PLA parts gave [0.12 to 0.38](https://api.crossref.org/works/10.1177/1464420720978997) to start a slide. PLA on steel gave [0.47 to 0.62](https://reference-global.com/article/10.2478/msp-2025-0039?tab=article). Wax cut printed ABS on ABS [from 0.35 to 0.14](https://www.colorado.edu/lab/barthelat/media/126). We found no measurement of waxed PLA, so 0.25 is an estimate.

**If you print.** Scrape the lip off the first layer. Move every part back and forth twenty times. If it still drags, rub candle wax on the sliding faces. Never wax Roll: its die needs the grip. Push close to the track, not at the end of a handle. If a part sticks, let go and push nearer its middle. Keep prints out of hot cars: PLA softens near 58 °C and can shrink by more than the gap.

**If you design.** Keep every critical friction at 0.6 or more, and near 1.0 for the moves made most often. At 1.0 dry friction doubles the push. At 0.6 it makes it six times as hard.

| Kind of move | Critical friction | Build it so that |
| --- | --- | --- |
| Slider of guided length L, pushed e off its middle line | L / (2e) | L is at least 1.2 e, better 2 e |
| Foot in a slot, handle at height h | L / (2h), or L / (2(e + h)) if also off to the side | the handle is low and in the middle |
| Ramp at angle a that lifts a part | tan((90° − a) / 2) | a is 28° or less, better 20 to 25°, and the lifted part is guided right down to the ramp |
| Lifted part that pushes the ramp back | tan(a / 2) | the player can pull the ramp itself |
| Row pushed round a bend | the push grows 2.2 times per quarter turn at 0.5 | rows are short and corners are round |
| Closed ring of parts | none if there is slack | slack is left when all parts lie inside |
| Turning part, bearing radius r, finger at radius R | R / √(r² − R²) | R is more than 0.52 r |
| Part that slides when tipped | slides at 27° for 0.5 and 31° for 0.6 | no shelf is flatter than 35° at the tip |

| What you feel | Cause | Fix |
| --- | --- | --- |
| It sticks harder the harder you push, and frees when you let go | Push too far from the guide | Lengthen the guide, or move the grip nearer |
| It stays stuck after you let go | Two corners wedge a guide shorter than half its width | Lengthen the guide, round the corners |
| It drags everywhere, even with a light push | No gap, or a first-layer lip | Scrape, then print with a wider gap |
| It goes one way but not back | A ramp that holds itself. This can trap the player | Add a grip on the ramp |
| The first part moves, the row does not | Bend too sharp or row too long | Wider bend, fewer parts, wax |
| A tall part tips instead of sliding | Push too high | Push lower, or hold its foot in a slot |

Try it by hand. Hold the middle of the part so that it cannot travel and push at the grip. If the grip creeps forward by more than 1.6 times the gap per side, the part can jam. A wider gap does not cure that.

## When you design a puzzle

- Say whether a gap is per side or on the diameter.
- Start at 0.35 mm per side for a part that slides, and 0.5 mm when a jam would spoil the puzzle. Check that no stop becomes too weak.
- For two parts pressed together once, leave 0.15 mm per side and add small ribs that crush. A bare gap of 0.05 mm is a matter of luck.
- Slope the bottom edge of sliding parts, and of every hole that takes one, by 0.4 mm.
- Run `node lab/engine/check.js FOLDER`. It moves the finished parts and repeats the test with tight and loose gaps. See [the engine guide](../lab/engine/README.md).

[test_fit_test.js](../lab/test_fit_test.js) measures the gauge itself. Each window and hole has the promised gap to within 0.02 mm, and all three parts pass the check for printing without supports.
