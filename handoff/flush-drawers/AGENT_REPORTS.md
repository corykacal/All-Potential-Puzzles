# Agent reports, condensed

## First look at Flush (one picture, no instructions)
Understood: blue bars go left and right, yellow front to back, pegs catch on the blue steps. Said the visible blocking is the best thing about it.
Goal: guessed either "pull one out" or "push all four flush". Nothing marks a finish.
Confused by: blue shapes look like random blobs, some look like loose islands, bars look alike, corner squares look like buttons. 5/10. A clear goal would make it about 7.

## First look at Drawers (one picture, no instructions)
Understood: five handles to pull, pegs hitting walls in the cut-outs. Goal not clear: guessed one drawer comes out. The three slots with red inside looked like an indicator, not a gem.
Confused by: which of yellow and red is the target, loose-looking blocks, corner squares, no visible stops. 5/10. "Make the win state obvious from the closed position" and "make the slots explain themselves or remove them".

## Play testing (simulated player, not calibrated on people)
* d2 good. d1 weak, half corridor. f1 expert only, with a dull stretch of 13 pushes. 3x3 with four stops under the first objective gives huge shapeless searches.

| | f1 | d1 | d2 |
|---|---|---|---|
| shortest / states | 45 / 228 | 24 / 75 | 30 / 216 |
| steps with a tempting wrong push at least 3 deep | 51% | 23% | 83% |
| longest dull run | 13 | 11 | 4 |
| effort p10 / p50 / p90 | 245 / 599 / 1446 | 44 / 110 / 293 | 160 / 553 / 1617 |

* Scrambling f1 by 30, 100 or 300 random pushes leaves it a median 3, 4 or 6 pushes from home. Use set starts, and only reachable ones.
* Closing the drawers again takes the same minimum as opening (24 and 30). Simulated effort 77 for d1, 358 for d2, which is a second puzzle or a chore.
* New objective in `play/objective.js`: dull run falls from 10-28 to 3-4 in corridor cases, sometimes at the cost of depth.
* Useful ranges: 2x2 four stops depth 10-25; 2x2 five stops 15-42; 3x2 four stops 15-45; 3x3 four stops 15-30.
* Targets: tempting steps at least 70%, dull run at most 4, states 4 to 6 times depth.

| level | Drawers: size, depth, effort | Flush: size, depth, effort |
|---|---|---|
| Easy | 2x2 m4, 10-12, 30-60 | 2x2 m4, 10, 15-30 |
| Medium | 2x2 m4, 18, 70-110 | 2x2 m4, 18, 100-170 |
| Hard | 3x2 m4, 26-28, 200-300 | 2x2 m4 at 25 or 3x2 m4 at 28, 220-400 |
| Expert | 3x2 or 3x3 m4, 30-32, 400-550 | 2x2 m5 at 30 or 3x2 m4 at 45, 500-750 |

* Effort is too slow and noisy to use inside the search. Filter finished designs by it. For Drawers also keep closing effort within 1.5 times opening.

## Mechanical review (beam and finite-element estimates, solid PLA)
Fixed in `mech/crossed-mesh.js`: cover can be opened (push-out holes, split pegs); floor hatches and grip grooves for recessed Flush bars; gem pocket moved back (opening one stop early was 10.7 mm against a 10.3 mm gem, now 8.0); pins 4.6 to 5.4 mm with a flared root (snap at the tip about 52 to 82 N); 0.35 mm bevel on bottom edges; heights on 0.2 mm layers, pin 0.8 mm below the cover; pitch 9 and lane 7, slack 0.8 mm; filleted inside corners.
No problem found: jamming (guide is twice the bar width at full travel, yaw 0.5 degrees), pins climbing (4.2 mm engaged), knobs.
Only a print can settle: peg grip, warping (the biggest risk, a bow over 0.4 mm binds a 12 mm thick bar), feel, real pin strength. Gem and pegs are choking hazards.
d2's longest bar is 175 mm: tight on a 180 mm bed.

## Proof
The claim is true for slack 0 < e < 1/2, and e < 1/2 is sharp. Reachability and the minimum number of one-bar pushes are exact. Two hands moving two bars together can use fewer strokes (4 pushes become 2 in a 3x3 staircase), so the rules must say one bar at a time. The window has the same configuration space as a crossbar stud of half-width 1-e. A through window prints as one piece exactly when every wall reaches the border by king moves: 511 of 512 tables at m=3, 64,943 of 65,536 at m=4. All four Crossbar 78 tables qualify, and that puzzle takes 57 pushes (78 counts unit steps). Not formalized in Lean: GitHub answered 403 for the toolchain.

## Website version
Both families register with PuzzleLab. Copy `crossed.js`, `crossed-mesh.js`, `flush.js`, `drawers.js` into `docs/`, loaded in that order after `geometry.js` and `core.js`. Put the test in the repo root. Add menu, icon, play-steps and play-pictures entries. Rebuild the page with `node build_demo.js <docs folder>`.
Targets are placeholders at the top of each engine file (Flush 8, 16, 26, 38; Drawers 7, 13, 21, 30; 40 failed on 5 of 8 seeds).
Keep part names, `q.pitch`, `q.sx`, `q.sy` and `stand`. Pins wider than about 6 mm fold over the handle's grid lines. At 10 mm pitch the gem escaped one stop early until its pocket scaled with pitch.
Headless Chrome solved puzzles by mouse, touch and arrow keys with no page errors. Not done: drop test, start picture for Flush, research link, physical print.
