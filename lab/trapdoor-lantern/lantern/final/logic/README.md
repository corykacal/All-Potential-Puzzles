# Gemfall: generator and solver

## Files
- `lantern_c.js`: the generator, one file for Node and the browser (`Gemfall.generate(seed, level)`, `Gemfall.report(layout)`). Same JSON schema as variant_c; extra numbers only inside `report`, plus one key `made` ("varied" or "core"). `report.moves` lists the shortest solution as [part 0-6, signed clicks].
- `layouts/`: four per level, `seed<N>_<level>.json`, chosen as the most different among seeds 1 to 12. The generator reproduces all 16 exactly.
- `check.py`: independent Python checker (numpy, scipy). `python3 check.py layouts/*_easy.json`, about 2 s per layout; `--fine 40` runs small boards on a 1/8-station grid.
- `wip/lantern_src.js` is the source; `node wip/pack_cores.js` adds the core tables from `wip/{e2,m2,h2,x2}.pool` and writes `lantern_c.js`. `wip/chain3.sh` grows the pools, `wip/make_layouts.js` picks layouts, `wip/table.js` measures timing and variety.

## How it works
A seed takes one pre-searched core (15 Easy, 30 Medium, 32 Hard, 29 Expert), walks away from it through other boards that meet all targets within 10,000 looks, strips idle teeth, then turns or mirrors the lantern. If the walk finds nothing it returns the core.

| Level | Hand moves | Least moves per floor | Cores |
|---|---|---|---|
| Easy | 8-12 (found so far: 10-12) | 2 | 15 |
| Medium | 13-16 | 2 | 30 |
| Hard | 19-22 | 3 | 32 |
| Expert | 25-30 | 3 | 29 |

## Checked by program
- All 16 layouts: hands, clicks, both paths, floors over all shortest solutions (none over 40%), every tooth, block, bar and rim matters, no dead state, drops apart, dull-play numbers, and no saving from stopping between stations (exact cell search).
- The checker refused 10 of 10 deliberately damaged layouts.
- 40 random small boards on a 1/8-station grid with all parts moving at once reached nothing that station play does not.
- Node and headless Chrome gave identical boards for seeds 1-10 of each level; worst time 1.6 s in Chrome.

## Weak spots
- Seeds repeat a core after 15 to 32 seeds; a repeat usually has different teeth but the same solution idea.
- Easy is the weakest: few solution ideas, and 8 or 9 move boards were not found.
- Nobody has played it. How hard or how much fun it feels is unknown.
