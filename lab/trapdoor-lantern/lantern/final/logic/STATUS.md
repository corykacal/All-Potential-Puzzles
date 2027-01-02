# Gemfall logic: status, 2027-01-02 01:35 UTC

**Not finished. `lantern_c.js`, `core.js`, `make_layouts.js`, `candidates.js`, `geometry.js` here are still the untouched variant_c copies.** They have the old pacing fault. All new work is prototype code in `wip/` (copied from /tmp/gem). No new checker, no sample layouts and no continuous-motion test exist yet.

## Why a new generator
Of the 16 old variant_c layouts, 12 put more than 40% of the hand moves on one floor (worst 67%, seeds 1 and 3 Expert).

## Chosen approach (`wip/s9.js`, using g2, b7, g4, del, s2, s5, rich)
1. Draw rims and teeth. Build only the reachable wheel/bar graph with compact ids (`g2.js`, component capped).
2. **Solve backward from the exit, one floor at a time** (`b7.js`). Pockets and exit are only markers on that graph, so one pass per marker choice values every start at once.
3. Require consecutive drops to be at least r hand moves apart from ANY arrival (r=2 Easy/Medium, 3 Hard/Expert). This gives each floor its own subproblem and rules out double drops.
4. Climb by small mutations with early cut-off, restart often.
5. Prune every tooth and rim block whose removal leaves the minimum unchanged (`del.js`). One pass is enough, because deleting parts can only shorten the solution. What remains is strictly necessary.
6. Re-grade with the exact solver over all shortest solutions. Accept only if every target below is met.

Seeded RNG and an evaluation budget, no clock and no sin/log/exp, so results should match across browsers (not tested).

## Targets now in `SPEC`
| | hands | moves per floor | max share | r |
|---|---|---|---|---|
| Easy | 8-10 | >=2 | 40% | 2 |
| Medium | 13-16 | >=2 | 40% | 2 |
| Hard | 20-24 | >=3 | 40% | 3 |
| Expert | 28-34 | >=4 | 40% | 3 |

Floor limits hold over every shortest solution, not just the one shown. Also: retraced moves <=10%, immediate reversals <=1 (Easy 2), forced run <=2, one-click moves <=60% (Easy 70%), at least 2 movable parts on average, every part moved (Medium up; twice on Expert).

## Measured (shared 4-core VM, Node 22, noisy timings)
- `b7.js` equals the exact solver `exact.js` on 1,656 start/marker cases (hands, clicks, per-floor min and max): 0 mismatches, 17 us against 219 us.
- `fast.js` equals the old variant_c BFS on 281 random boards: 0 mismatches. `exact.js` has NOT been compared with the old BFS directly.
- `del.js` pruning equals plain pruning on 41 boards, 2.3-2.7 times faster.
- `s7.js`, 30,000 evaluations: Medium 8/8 seeds (median 0.43 s, max 1.05 s), Hard 5/8, Easy 2/8, Expert 0/8.
- `s7.js`, Hard, 60,000 evaluations: 86/101 seeds, median 0.63 s, 90th percentile 2.5 s, max 3.9 s. **Poor variety**: 10 identical pairs, 41 clusters, largest 23 (`pool2.jsonl`, `cluster.py`, at most 8 differing bits of 60).
- `s9.js` (no wheel-swap mutation), Hard: 24/36 seeds, 22 clusters, 0 identical pairs.
- `s9.js` successes per second: Easy 0.18, Medium 0.98, Hard 0.50, Expert 0.04. Easy and Expert rest on 4 and 1 successes. About 2/s is needed to finish under 3 s reliably. **So the 3 s goal is met by no level yet with good variety.**
- Easy with component cap 250 gave 0.68/s (10 successes); caps 80, 150, 800 gave 0.12-0.31. Too few to trust.

## Learned
- Pacing by earliest arrival misleads: shortest solutions then often fall two floors at once. Separation r fixes it.
- Tiny components (24-30 positions) give long but dull puzzles: 14-15 of 30 moves were retraced.
- Restarts beat long local search (Hard 8/16 solved against 1-3/16).
- Freezing random rims solved 0/16. Forcing random empty crossings gave all-distinct boards but solved only 8/25 and 7/25.
- Easy boards read well: move the bar, turn the wheel, drop, turn back. Many reuse one pattern, so Easy variety is the weakest.

## Argued, not yet checked by program
- **No stranding.** The marble blocks nothing, so wheel/bar moves are reversible and the same on every floor. A solvable board contains every alignment in that one connected graph, so the exit stays reachable after any drops.
- **Tilting cannot shorten.** A lower marble is never worse, so a forced drop never hurts.
- **Off-station play.** With contact half-width a=3/4 station, round every part at one shared pivot in (1-a, a). Each of the three wheel-to-wheel drops spoils an interval of pivots no longer than the drop tolerance d. If 3d < 2a-1 (d < 1/6 station, 10 degrees) a good pivot remains, so off-station play opens no new route and saves no one-part hand move.

## Left to do
1. Raise Easy and Expert success rates; add a fixed evaluation budget with a fallback that keeps the hard rules (range, 40%, separation, pruning).
2. Write the final `lantern_c.js`, same JSON schema and exports, new keys only inside `report`.
3. New Python checker sharing no code: hands, clicks, floors, deletions, stranding, tedium, exact slab/band continuous cells, fine grid on small cases.
4. 4 layouts per level; 40+ seeds per level for variety and timing, in Node and in Chrome.
5. Blind-play simulation as a rough difficulty order. Nobody has played or printed this.

## Rerun
`cd wip; node test8.js` (engine check), `node s9.js LEVEL FROM TO 60000 800 3 2 12 1112 0 0`, `node lam.js ./s9.js LEVEL SECONDS`. Only `prof.sh` still points at /tmp/gem; `test1.js` needs `variant_c/`.
