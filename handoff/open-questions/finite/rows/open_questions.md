# Replacement rows for research/open_questions.md

Each row replaces the row with the same title. Links are written for `research/open_questions.md`.

## Answered. Remove the row

| Question | Answer | Where |
| --- | --- | --- |
| Can subdivision create separation? | No for stacks of tracks, for every number of probes. `Lean-accepted` | boards/subdivision_invariance.md |
| The smallest order forcing comparable starts | Twelve. The lower bound is `computed` by two programs, the upper bound is the earlier written proof | spaces/comparable_starts.md |
| A returning reader with six marks | 2⌈n/4⌉ + 2 for n ≥ 12. `written` for n ≥ 41, `computed` from 9 to 100 | travel/six_marks.md |
| Four labels without named trials | Six. For n ≥ 3 labels the middle binomial coefficient. `written`, finite core `Lean-accepted` | spaces/natural_meters.md |
| Delaying a price difference with the fewest sliders | Six sliders for one box and four for the other. `Lean-accepted` | spaces/delayed_sliders.md |
| Precision for several projective planes | Seven rows do not improve the order 1/p, eight do. With r rows the order is p^(-1/e), e = ⌊2r/3⌋ - 3. `written` | spaces/plane_precision.md |

## Narrowed. Replace the row

| Question | What has been established | Next test |
| --- | --- | --- |
| [Can rank profiles always be lifted?](spaces/profile_lifting.md) | Every list on at most five labels lifts (`lift_iff`), and every list on six labels was lifted by program. A yes for all n would prove Griggs's conjecture on chain sizes. A ten-element order with regular levels has a list that does not lift (`no_lift`). | (cost) Search seven labels for a list that fails. Prices need only some feasible lift, so treat the price question separately: look for a price pair in the relaxed region without a lift at seven labels. |
| [Tilt depth at degree three](tilt/three_exits.md) | Four commands per arc suffice at optimal worst-case volume. Three suffice for every graph on at most seven pads with at most three exits and entrances, and for every graph on eight pads with exactly three. No common arrival axis is needed, and a route may stay in one plane. | (bound) Prove it for all graphs. Split the pads into three arrival classes with few arcs inside classes, and bound the sets of pads that must share a coordinate. |
| [Paired sweeps with two different menus](puzzles/paired_sweeps.md) | Two visits per line are not always enough. Two menus on eight lines have a script of 22 sweeps, and scripts with two visits per line need 23. Through four lines two visits are enough. | (cost) Confirm the 23 with a second program. Then settle five to seven lines for scripts that alternate more than n + 1 times, and find the true price formula. |
| [The intercept of a blind tilt price](tilt/round_price.md) | For d varying axes the eventual price is dk + C precisely for a corner with a single positive sink after reflection. A script that repeats rounds of forward calls often enough proves C and the budget from which the formula holds (`certified`), and [a program](../lab/round_price.py) finds such scripts. | (cost) Prove that every such board has a certifying script, and bound the first budget by the size of the board. The program is slow on some boards with about twenty cells. |
| [Do three solver numbers predict what players find hard?](background/player_difficulty.md) | On 70 Rush Hour boards and 25 Tower of London problems the shortest length ranks human effort at 0.86 and 0.92, and group switches and the guided walk add nothing. On Sokoban levels from the web they add something. In the presets of the website length and walk agree except for Stopper and one step of Dials. | (example) Choose pairs of Stopper puzzles with equal length and very different walks and give them to players. |
| [The smallest board on which two bars never move together](bars/three_mazes_lean.md) | One flat maze and one comb used twice play every map with n rooms and m passages on a board of 4n + 1 by 4m + 1 cells with three levels. Without loops and parallel passages [one street for each room](bars/on_rails.md) is enough, on 3n - 1 by 4n - 1 cells, which is 14 by 19 for five mutually joined rooms. If a passage may be a single step between two rooms, a board of 5 by 5 cells plays these five rooms without legal squares (`computed`). | (M bound) Find the smallest board on which every passage has a position of its own. The 5 by 5 board fails this. Then prove a lower bound for n rooms by counting steps minus positions. |
| [Finite steps that Lean does not cover](bars/pair_gates_lean.md) | The [comparison of Lean files with their claims](../audit/lean_coverage.md) lists what stays on paper. The removal of a hidden bar with two positions, the idle loop, the safe moves of two-position bars and the bounds on studs are now in Lean (HiddenBar, IdleLoop, SafeMoves, StudBounds). | (M) Take the next written steps for M and T from the comparison. |
| [Largest reordering with one set of tiles](travel/night_reorder.md) | The largest window is 144, 320, 672 and 1402 tiles on eight to eleven rows (`computed`, every rule). One family reaches these values and has a formula for every n (`written`). The largest share of a replacement is 14/66, 26/100, 40/140 and 62/192 on seven to ten rows, and it is always below one half. | (cost) Is the formula the maximum for every n ≥ 12? It is proved when a single row has a choice. What is the limit of the largest share? |
| [Does the Gear Maze work in the hand?](puzzles/gear_kit.md) | A finished study. Four AI judges gave its picture a low score for appeal. Dropping the same wheels in at other teeth gives 60 to 5,760 settings of one set of wheels, and many of them cannot be solved. Nobody has printed or played it. | (example) Only if it is taken up again: finish the count of different mazes, then check whether play in the teeth can open a closed place. |
| [Is a tilt cube worth building?](puzzles/tilt_cube.md) | The rules, generator and solver work, a picture is drawn, and the coupling of the three balls is in Lean. No ball has to leave its target again in most small cubes. The generator selects cubes where one must. | (example) Judge the picture. If it passes, design the trays, lids and ball loading and follow a whole solution with the real shapes. |

## Unchanged

"Relative cost of sharing two memory banks" was not worked on. Its row stays as it is.
