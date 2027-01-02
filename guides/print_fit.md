# Will the parts fit?

Every puzzle here has small gaps between its moving parts. Too little gap and they stick. Too much and they rattle, or slip past a stop. Printers differ, so print one small gauge first and set the gap from it.

Nobody has recorded a test print of these puzzles yet. The numbers below come from measuring the exported shapes and from published tests on other people's printers. They assume a home filament printer with a 0.4 mm nozzle, 0.2 mm layers and PLA.

## Print the gauge first

```
node lab/fit_test.js fit_test.stl
```

This writes one plate of 129 × 54 mm with a gauge, a square tile and a round peg. It holds about 20 g of plastic if printed solid, and less with normal infill. No supports are needed.

1. Print it with the material, speed and layer height you will use for the puzzle. Keep it at 100% scale.
2. Hold the gauge level. Try the tile in each square window, starting at 50 and going down. Then try the peg in each round hole.
3. Write down the smallest number that the tile **drops through by its own weight**, and the same for the peg. Numbers are hundredths of a millimetre on each side, so 25 means 0.25 mm.
4. Set the gap from the table below.

If the tile sticks in 50, fix the printer before you print a puzzle. Look for a wide first layer, too much plastic (flow), or a wrong scale.

## Set the gap

Open **3D print settings** in the [Workshop](https://corykacal.github.io/All-Potential-Puzzles/). Puzzles do not all count the gap the same way.

| Puzzle | Setting | What the number means | Set it to at least | Default |
| --- | --- | --- | --- | --- |
| Interlocks | Part gap | Air between two faces | Tile number | 0.4 |
| Tilt | Puck clearance per side | Air on each side of a puck | Tile number | 0.4 |
| Sliders | Piece gap | Air between two bars. Beside the tray wall it is half. | Twice the tile number | 0.5 |
| Crossgrain | Bore allowance | Extra width of the whole hole | Twice the peg number | 0.5 |
| Relay, Roll | None | The gaps grow with the size | Choose a larger size if it is tight | |

Keep the default if your number asks for less. For example, a tile number of 25 or less fits the default of all four. With 30, set Sliders to 0.6.

The lowest settings are for well tuned printers. At its lowest, Sliders leaves 0.1 mm or less beside the tray wall and Crossgrain 0.075 mm around each post. Most home printers will jam there.

## How much gap is enough

A gap is used up from both sides. If every printed face can be off by some error, a bar between two walls needs **more than twice that error on each side**. [How loose may a crossed-bar puzzle be?](../research/universal/crossbar_tolerance.md) works this out for bars that slide and turn in the plane. Its proof has had no second reader. Bending is left out.

| Each face is off by up to | Gap per side for bars that slide in channels |
| --- | --- |
| 0.1 mm | 0.35 mm |
| 0.2 mm | 0.5 mm |

The gauge tests the same thing directly. The tile drops through once the gap is larger than both errors together.

This is how the designs compare at their default gap. The last column is half the gap, the largest error that every face may have before the part can bind.

| Moving part | Gap per side | Largest error |
| --- | --- | --- |
| Interlocks, Tilt | 0.40 mm | 0.20 mm |
| [Freewheel](../lab/engine/freewheel/README.md), peg between plates | 0.40 mm | 0.20 mm |
| [Flower Bed](../lab/engine/roundblock/README.md) petals, [Latchkey](../lab/engine/latchkey/README.md) key, [Flush and Drawers](../lab/flush-drawers/README.md) bars | 0.35 mm | 0.17 mm |
| Freewheel, peg beside peg | 0.32 mm | 0.16 mm |
| [Key Bunch](../lab/engine/keybunch/README.md) keys | 0.30 mm | 0.15 mm |
| Sliders beside the wall, Crossgrain posts | 0.25 mm | 0.12 mm |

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

- **A wide first layer.** The bottom layer spreads by about 0.2 mm. Bars in Sliders have a 0.4 mm slope around the bottom edge to make room for it. Interlocks pieces have square edges, so they need more care. Turn on elephant foot compensation in your slicer as well, and scrape off any lip.
- **Small round holes.** They come out [smaller than drawn](https://www.hubs.com/knowledge-base/how-design-parts-fdm-3d-printing/). That is why the gauge has round holes too.
- **Scaling the file.** Scaling a plate to 90% shrinks its gaps too. Change the size in the settings instead, which keeps the gap.

## When you design a puzzle

- Say whether a gap is per side or on the diameter.
- Start at 0.35 mm per side for a part that slides, and 0.5 mm when a jam would spoil the puzzle. Check that no stop becomes too weak.
- For two parts pressed together once, leave 0.15 mm per side and add small ribs that crush. A bare gap of 0.05 mm is a matter of luck.
- Slope the bottom edge of sliding parts, and of every hole that takes one, by 0.4 mm.
- Run `node lab/engine/check.js FOLDER`. It moves the finished parts and repeats the test with tight and loose gaps. See [the engine guide](../lab/engine/README.md).

[test_fit_test.js](../lab/test_fit_test.js) measures the gauge itself. Each window and hole has the promised gap to within 0.02 mm, and all three parts pass the check for printing without supports.
