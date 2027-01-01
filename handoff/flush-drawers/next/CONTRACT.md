# Version 2: proposed shared data formats

A plan. Only this file and `pocket_arrangements.js` exist so far.

Everything for version 2 lands in this `next/` folder. Each file has one owner.

| File | Owner | What |
| --- | --- | --- |
| `crossed-mesh.js`, `check2.py`, `dump.js`, `render.py` | mesh | solid parts, independent checker, pictures |
| `kit-flush.js`, `kits-flush.json`, `test_kit_flush.js` | flush kit | generator for one print with four levels |
| `kit-drawers.js`, `kits-drawers.json`, `test_kit_drawers.js` | drawers kit | generator for one print with four levels |
| `theory/` | theory | notes, checkers, Lean |

## Rules

Upper bars `i = 0..nx-1` slide in x. Lower bars `j = 0..ny-1` slide in y and carry one pin per window. Every bar has stops `0..m-1`. A rule table `r` for the crossing of upper bar i and lower bar j is a flat array of `m*m` zeros and ones. `r[u*m+v] = 1` means the pin may stand there when the upper bar is at stop `u` and the lower bar at stop `v`. One move is one push of one bar, any distance, stopping on a stop. Two legal integer positions are connected by pushes exactly when they are connected by any continuous motion (see `../proof/note.md`).

**Walls.** A wall is a cell with 0. Every wall must be joined to the window's rim through shared edges: a border cell counts as joined, otherwise it needs an edge neighbour that is joined. Corner contact does not count.

## Design: one assembled puzzle

~~~json
{"kind":"flush","nx":2,"ny":2,"m":5,"home":[2,2,2,2],"rule":[[...25],[...25],[...25],[...25]],
 "pose":[0,3],"start":[0,1,4,3],"depth":37,"states":118,"pocket":true}
~~~

`rule` is indexed `i*ny+j` and is given **after** the pose is applied, so a solver never looks at `pose`. Drawers designs also have `"sx":1,"sy":-1,"closed":true,"gem":<lower bar index>,"front":<mm>` and `home` all zero, and their start is home.

## Kit: one print

~~~json
{"kind":"flush","nx":2,"ny":2,"m":5,"home":[2,2,2,2],"seed":42,
 "bars":[{"rules":[[...25],[...25]]},{"rules":[[...25],[...25]]}],
 "levels":[{"pose":[0,0],"start":[...],"depth":10,"states":60,"effort":25}, ... four of these, easiest first]}
~~~

`bars[i].rules[j]` is the window of upper bar i over lower bar j in pose 0. The poses of one upper bar:

| pose | meaning | table over lower bar j |
| --- | --- | --- |
| 0 | as printed | `r[j][u][v]` |
| 1 | turned over front to back | `r[j][u][m-1-v]` |
| 2 | turned over end for end | `r[ny-1-j][m-1-u][v]` |
| 3 | turned round flat by half a turn | `r[ny-1-j][m-1-u][m-1-v]` |

Poses 2 and 3 need a centred home stop and no handle, so Drawers uses only 0 and 1. Slot order never matters to the rules, because swapping two upper bars only relabels them. Turning or mirroring the whole Flush puzzle changes nothing either, so two upper bars give 4 different puzzles and three give 16. Three upper drawers give 8.

Every kit module exports `make(seed, options) -> kit`, `design(kit, level) -> design` and `solve(design) -> {path, depth}` where `path` is a list of `[bar, from, to]`. Plain scripts that run in a browser and in Node, no clock and no `Math.random`.
