# Flush and Drawers, version 2

Two puzzles from one idea. Upper bars slide left and right, lower bars slide front to back, and a peg on each lower bar runs in a maze cut through each upper bar. Every push drives a whole row or column of small mazes at once.

- **Flush**: bars stick out all around. Push every end level with the frame.
- **Drawers**: a gem stands in a closed cabinet. Open its drawer all the way and lift the gem out.

**Status:** Flush is finished as a study. Its parts pass `node lab/engine/check.js lab/flush-drawers/flush` at three clearances, and `kits-flush.json` holds four kits. Levels 3 and 4 need fewer pushes than planned (14 to 23 instead of 28 and 40). [Blind judges](../../research/puzzles/puzzle_ranking.md) found level bar ends a weak goal, so it goes no further without a better one. Drawers is being redesigned as a small chest. Nothing has been printed yet.

## Files

| File | What it does |
| --- | --- |
| `rules.js`, `test_rules.js` | Seeds, windows, poses, shortest solutions, simulated player, quality. Run `node --test lab/flush-drawers/test_rules.js` |
| `window.js` | One window as a rounded maze |
| `flush-parts.js`, `drawers-parts.js` | Printable solids, each with a test beside it |
| `kit-flush.js`, `kit-drawers.js` | One print with four graded levels from a seed. `kits-*.json` hold the finished ones |
| `dump.js`, `check_parts.py` | Writes one level out as plain solids, then checks them without using the generator |
| `look.js` | Quick pictures of any level |
| `theory/` | What these sliders can and cannot do |
| `sample-flush.json`, `sample-drawers.json` | Real but dull kits for testing parts |

## Parts

`flush-parts.js` and `drawers-parts.js` export `parts(kit, level, settings) -> {parts, q}`.

- `parts` are `PuzzleGeometry.part(...)` objects at their assembled pose with every bar at its home stop. Each also carries `role` (`tray`, `lower`, `upper`, `lid`, `gem` or `loose`) and `index`, the bar's number in its own group.
- `q` holds every dimension used, at least `pitch`, `lane`, `pin`, `sx` and `sy`.
- Build each upper bar once in pose 0. Place it with `invert` for pose 1, `rotate=Math.PI` and `invert` for pose 2, `rotate=Math.PI` for pose 3. The printed solid is then the same in every level.
- `node lab/flush-drawers/dump.js kit.json level out.json` writes solids in world coordinates. `shift()` in the same file says where a part goes when its bar stands at another stop.

## Formats

A **kit** is one print. A **level** says how to put it together and where to start.

```json
{"kind":"drawers","nx":3,"ny":3,"m":4,"home":[0,0,0,0,0,0],"seed":5,"gem":0,
 "bars":[{"rules":[[16 cells],[16 cells],[16 cells]]}, "..."],
 "levels":[{"pose":[0,1,0],"start":[0,0,0,0,0,0],"gem":1,"depth":10,"states":123,"effort":22}]}
```

- Upper bars `0..nx-1` slide in x, then lower bars `0..ny-1` slide in y. Cell `u*m+v` is 1 when the pin may stand there with the upper bar at `u` and the lower bar at `v`.
- `design(kit, level)` applies the poses. A solver or checker reads only `rule`.
- Poses of an upper bar: 0 as printed, 1 turned over front to back, 2 turned over end for end, 3 half a turn flat. Poses 2 and 3 need a centered home and no handle, so Drawers uses 0 and 1.
- World axes: x right, y away from the player, z up. Lower bar `j` is centered at `x=(j-(ny-1)/2)*S`, upper bar `i` at `y=((nx-1)/2-i)*S`. An upper bar moves by `sx*(u-home)*pitch` and a lower bar by `sy*(v-home)*pitch`. Flush uses `sx=sy=1`. Drawers uses `sy=-1`, so drawers open towards the player.

## Decisions for the parts

- **Flush reads as four small mazes.** Each has a round peg and a round socket at home. "Bring all four pegs home" and "push every end level" are the same goal. A shallow ring marks the socket on both faces.
- **Build every upper bar once**, in pose 0, and place it with a rigid turn. One print then serves every level by construction. One or two holes near a corner show which way it lies.
- **Lower bars are identical.** In Drawers the gem can therefore sit in any of them. Eight flips times three places give 24 locks from one print.
- **A lid that slides in under grooves and clicks** replaces the four loose pegs. Loose pegs stay the fallback.
- **The gem is a spool** standing in front of the side drawers: base in the drawer, neck in a slot that runs to the front edge, crown on top. The player sees the goal, pulls it, and feels it catch.
- **Only the upper bars carry the puzzle.** Tray, lid, lower bars and gem are the same for every seed of one size, so a new puzzle is one small extra print.
- Finger scoops at every bar end. Yellow is what moves first, trays are dark slate blue.

## Decisions for the generators

- Every wall reaches the rim through shared edges (`anchored`). Penalize corner contacts (`corners`).
- Fill any opening that no level can reach. Both samples have some, and they only add noise.
- In Flush, each pocket opens on one side: left or right on the first bar, front or back on the second.
- Aim for a tempting wrong push on at least 70% of steps and no dull run over four. `quality` measures both. Version 1 scored 51% and 13 on Flush, 26% and 10 on the first Drawers.
