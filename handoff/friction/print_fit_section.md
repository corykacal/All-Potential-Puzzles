## When friction stops a puzzle

Some jams cannot be pushed through. Each move has a critical friction that depends only on its shape and on where you push. If the plastic is rougher than that, no push is strong enough. Plan with **0.5** for dry PLA on PLA, **0.6** as the worst case and **0.25** with candle wax. [The proofs](../research/puzzles/friction.md) and [a test of every formula](../lab/test_friction.py) are in the repository.

A direct test between printed PLA parts gave [0.12 to 0.38](https://api.crossref.org/works/10.1177/1464420720978997) to start a slide. PLA on steel gave [0.47 to 0.62](https://reference-global.com/article/10.2478/msp-2025-0039?tab=article). Wax cut printed ABS on ABS [from 0.35 to 0.14](https://www.colorado.edu/lab/barthelat/media/126). We found no measurement of waxed PLA, so 0.25 is an estimate.

**If you print.** Scrape the lip off the first layer. Move every part back and forth twenty times. If it still drags, rub candle wax on the sliding faces. Push close to the track, not at the end of a handle. If a part sticks, let go and push nearer its middle. Keep prints out of hot cars: PLA softens near 58 °C and can shrink by more than the gap.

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
