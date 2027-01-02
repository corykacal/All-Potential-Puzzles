# Trapdoor logic, version 2

`trapdoor.js` makes and solves puzzles. `check.py` is an independent checker that shares no code with it.
`trapdoor_v1.js` is the old generator, kept so the `samples/v1_*.json` files stay reproducible.

## What version 2 guarantees
* **Home is a pocket.** In all four mazes the home cell is a dead end.
* **Plates cannot be put back wrong.** Home always has v0 = 1, v1 = 2 (n = 4), so both pin plates are the same part.
  A plate fits its own bay, or turned half round in the facing bay. That gives four assemblies.
  Turning all four plates is the same box seen from the other side. Turning only the pin plates changes nothing, because
  they are twins. So no condition on h is needed. The checker rebuilds every assembly from bare shapes and confirms it.
* **Any position the plates drop into can be solved.** Every position with all four pins in slots connects to home.
  Target, not yet a hard rule: 239 of 240 tested puzzles meet it, one Expert puzzle has one bad position.
* **No loops in a slot**, so no loose islands. Every visible slot can really be travelled.
* **Walls are short.** "Lever" is the distance, in cells, between a pin's push and the wall section that must carry it.

## How to run
~~~
node trapdoor.js <seed> <level 0-3>          one puzzle as JSON
python3 check.py samples/hard.json           check files
python3 check.py --sweep 60 2                60 seeds of one level
node bench.js 2 60                           what the level measures
python3 draw.py out.png samples/*.json       pictures
node strength/dump.js samples/hard.json t '{"pinD":4}' && cd strength && python3 ../../attack/a3_walls.py t
~~~

## Measured, 60 seeds per level, all through check.py (results/sweep60_v2.txt)
| | Easy | Medium | Hard | Expert |
|---|---|---|---|---|
| Slides, shortest | 6-8 | 11-14 | 19-22 | 28-31 |
| Clicks, shortest | 9-13 | 15-22 | 22-29 | 33-47 |
| Reachable positions | 40-64 | 79-120 | 118-189 | 133-213 |
| Worst share of slides left after opening one maze | .88 | .79 | .74 | .64 |
| Longest wall lever, cells | 0.5 in all 60 | 0.5 in all 60 | 0.5 in all 60 | 1.5 in all 60 |
| Walls at lever 0 / 0.5 / 1.5 | 69/31/0 % | 58/42/0 % | 46/54/0 % | 36/49/15 % |
| Fitting assemblies tested, all the same puzzle | 240 | 240 | 240 | 240 |
| Positions that cannot be solved after a drop-in | 0 | 0 | 0 | 1 |
| Distinct boards | 60 | 60 | 60 | 60 |
| Seeds missing a soft target | 1 | 5 | 16 | 7 |
| Slowest seed | 1.5 s | 2.9 s | 6.5 s | 2.9 s |

Feel, 24 seeds, medians (results/bench24_v2.txt)
| | Easy | Medium | Hard | Expert |
|---|---|---|---|---|
| Simulated explorer, slides | 58 | 126 | 214 | 255 |
| Slides that only take back that plate's last slide | .13 | .17 | .21 | .21 |
| One-stop slides | .75 | .67 | .68 | .69 |
| Choices per step | 3.3 | 3.3 | 3.0 | 2.6 |

Version 1 Expert had .35 take-backs and .76 one-stop slides over 34-39 slides.

## Wall strength, samples with seed 1 (strength/out_v2_*.txt)
Finite elements (scripts in `../attack`) on slices of the version 1 plates with 4 mm pins and **no footbridges**.
Weakest contact: Easy 77 N, Medium 33 N, Hard 33 N, Expert 18 N. These are pessimistic slices of the version 1 plates. The finished version 2 plates reach 26 N or more at every level, see `../cad/README.md`.

## Negative controls
* The version 1 easy and medium samples fail the assembly test. Version 1 hard and expert pass only because home happened to add up.

## Limits
* One of 60 Expert puzzles has a drop-in position that cannot be solved.
* Hard takes up to 6.5 s.
* Nothing here has been printed or tried by a person.
