# Audit: loops and turning in the box of plates and rods

Commit 912ffad. I ran Lean once to print exact types (`plates/types.log`). That run accepted the seven plate files and what they import, with no error and no `sorry` (`plates/runs.log`). I did not run `OneBodyLoops.lean`. Merge commit 7d13c7a had said "The Lean files have not been rerun here yet". `plates/check.py` holds small computations of mine.

## Short answers

- **Different ways to solve stay different.** `lean` for exact cubes that only translate, when every plate is read, helpers included. `written` for the reading into the puzzle itself.
- **Parts that turn.** `written`, no second reading on record. Lean checks inequalities only. No plate file defines a turned solid.
- I found no wrong step in the turning proofs.

## The Lean theorems

Common hypotheses of the first five entries: pieces numbered injectively by numbers below N (so finitely many), every rule has at most three choices, the box is `build code N F`.

### `SlidingPlates.lean` `sliding_iff` (367)
- Says: give every part any real translation at once. The wall is at zero and interiors are disjoint if and only if plates move only along axis 2 by x_i in [0,1], rods only along axes 1 and 3 by (u,v) in [0,1]^2, and every rule passes `Safe`.
- Definitions: `Fits` 238, legality as above. `Corner t b` 128, t is not the stop opposite to b. `Pinned` 184, the literal's plate stands exactly at its true stop. `Safe` 188, the rule is nonempty and, if it has no opposite literals, every corner of the rod's smallest face selects a pinned literal. `Cubes F` 192, all x in [0,1]^I such that every corner of the smallest face of x meets F. This is the complex X of the notes.
- Companion: `Cubes.choice_on_face` (378). On a legal plate face every rule is nonempty, and a rule without opposite literals has one literal true on the whole face.
- Mismatch: none.

### `PlateHomotopy.lean` `plate_equivalence` (610)
- Says: the plate reading from `Fits` to `Cubes F` has an explicit inverse `lift F`, with both homotopies, all jointly continuous and legal throughout.
- Definitions: `Inverse` 588. Continuity (30 to 40) is convergence along every filter, coordinate by coordinate, over Dedekind reals.
- Companions: `stop_fixed` (622), a plate at a stop stays there during the sweep. `fiber_contracts` (680), over each legal reading the rod choices contract with all plates still.
- Mismatch: none.

### `PlatePaths.lean` `every_class` (223) and `path_classes` (298)
- Says: let a, b be any two legal arrangements, rods included, with any real coordinates. Every path in `Cubes F` between their readings is, up to deformation with fixed ends, the reading of a legal physical path from a to b. Two legal physical paths from a to b deform into each other with fixed ends if and only if their readings do. `loop_contracts` (348) is the case of a loop.
- Definitions: `Path` 35, `Same` 43, a continuous legal square with both ends fixed.
- Hypotheses easy to overlook: the reading keeps **all** plates. The target is the filled complex of the rule list, so two orders of two independent switch moves are the same class.
- Does not say: anything about a puzzle, a count of moves, or compatibility with joining paths. The word "bijection" is prose. `Same` is not shown to be an equivalence relation (standard).
- Mismatch: `subtheorems.md` lists this under "Part of the puzzle theorem" as "all solution classes with fixed endpoints". It should say "of the rule list, read on all plates".

### `PlateTurns.lean` (inequalities over an ordered commutative ring)
| Theorem | Says |
|---|---|
| `slot_lock` 29 | c,u,v >= 0, c^2+u^2+v^2 = 1, u+v <= k(1-c), k(u+v) < 1 give c = 1, u = v = 0 |
| `end_patch` 114 | the patch of the end bar stays strictly between 4 and 6 in its lane, for every permitted roll |
| `stop_blocks_roll` 157 | if one of two points is not inside the rolled arm, then the roll is zero |
| `arm_lane` 179 | a rolled arm stays in [0,6] x (-1,3) |
| `unroll` 212, `unrolled` 218 | the permitted intervals grow as the roll shrinks |
- Does not say: that solids or motions satisfy the hypotheses. The file header says so. Mismatch: none.

### `PlateReverse.lean` `other_assembly` (135)
- Says: for one plate and the rule (a), the rod turned end for end is cell for cell the rod of (not a), and it fits with the plate at false. In the right orientation no whole placement shows false.
- Does not say: that the two placements lie in different components (written, `plate_turns.md` 651). Mismatch: none.

### `PlateTilt.lean` (`finish` 42, `footprint` 69, `chamber` 86, `left_arm` 99, `right_arm` 112, `common_gap` 126) and `PlateMargin.lean` (`near_row` 18, `tab_row` 24, `side_column` 58, `vertical_band` 68, `separated_probes` 76)
- Say: pointwise bounds for the long plate example, and margins for the inverse length bound in hundredths of a cell.
- The boxes and the homotopy are written only. Mismatch: none.

### `OneBodyLoops.lean` `total_closed` (1629), `count_label` (2819)
- Says: tools for the loop group of **one loose body**, unfinished by its own header. Nothing about plates and rods. No bearing on the two rows.

## Question 1: which step is proved where

| Step | Status |
|---|---|
| Actual unit-cube solids, arbitrary simultaneous translation, touching allowed, gap zero | lean |
| Continuous time, any legal ends, all plates read | lean |
| Paths in `Cubes F` between vertices are one-bit walks modulo cancelling and legal squares (`Deform`) | written, `plate_paths.md` 156 to 202 |
| Forgetting the helper plates for a table of switch settings | written, 212 to 243. Logic only in `LoopsKept.lean` `every_puzzle_keeps_loops`, which is not joined to the solids |
| The machine of `small_exact` in logic | lean, `Exact.loops` |
| The same machine as a box, read into the puzzle graph | written, 245 to 330 |
| Gaps without turning, box covers, 3 x mover retreat + wall retreat < 1/2 | written, 345 to 406 |

**The stated theorem.** Yes, the "Graph theorem", `plate_paths.md` 253 to 264 (`plate_graph`, `written`). Hypotheses: a nonempty finite simple undirected graph (so a finite reversible puzzle with at least one position), distinct n-bit pictures, and g NAND gates that tell validity of each picture and adjacency of two distinct valid ones. Conclusion: a box with 94n+10g+117 moving solids and a continuous reading onto the graph that is a homotopy equivalence. For any two arrangements that read vertices, physical paths up to deformation with fixed ends correspond to walks up to cancelling immediate reversals. Every walk can be played with waits. One box for each puzzle, not one for all. Translation only, gap zero. `plate_turns.md` extends it to free turning.

I checked rooms, passages and counts against `UniversalPuzzle.Fits` and `exact_circuit` and found no error.

**No Lean statement of this kind exists for solids.** There is a shorter route that nobody wrote down: apply `path_classes` to the list F of `small_exact` and then `Exact.loops`. Only row 3 of the table is then missing in Lean, a standard fact on cube complexes. This covers ends at whole placements and avoids rooms and passages.

Two meanings of "the same solution" are in use. On switches, swapping independent moves changes nothing. On the graph it does.

## Question 2: the turning theorem

**Statement** (`plate_turns.md` 14 to 43). Fix a list F with rules of length at most three, the solids of `PlatesOnRods.lean`, a fixed housing with solid exterior, and a finite cover of each part by boxes with integer corners. A is the union of components of legal rigid poses that contain a correct whole placement, at gap zero. There is eps > 0, depending on the design and the cover, such that for all independent inward retreats of box faces below eps the assembled space retracts strongly onto A, A onto the sliding space P, and the plate reading P to X is an equivalence. At a positive gap the reading is a clipped plate centre (425 to 437).

**Is there room to turn at exact size?** Plates: none. Each plate fills its chamber in width and height, so its eight corners lock it (131 to 148). Rods: they cannot tilt, because the end bar is flush between two walls (168 to 190). They can **roll** about their long axis when all their arms are clear. From c + 3q <= 2 the sine is at most (12 - sqrt 24)/20 = 0.355, about 20.8 degrees (my arithmetic). The proof allows these poses. It shows that an arm beside a plate that is wrong for it forbids any roll (197 to 237), then unrolls all rods at once (239 to 278).

| Step | Lines | Lean |
|---|---|---|
| Plates locked | 131-148 | row test only |
| Rod axis fixed, no shift along it | 150-195 | `end_patch`, `slot_lock` |
| A set B of rolled poses is open and closed, so B = A | 102-115, 271-274 | no |
| Stops block roll | 197-237 | `stop_blocks_roll`, `arm_lane` |
| Unrolling | 239-278 | `unroll`, not the continuity |
| Isolation of A, limits at small gap | 292-324 | no |
| Retraction lemma for many parameters | 326-387 | no |
| Calibrated reading | 421-444 | no |

**Second reading.** None recorded. The index says `written`. The proof came in one commit (9cf3b91) and was merged the same day without review notes.

**My reading as a referee.** I recomputed the inequalities, the lemma, the long plate sweep and the bounds of the tab example, and found no wrong step. Places where a reader has to add something:

1. 36 to 38: each trimmed union counts as one rigid part even if it falls into pieces. Said only at 288 to 290. A real part needs the adjacent-pair boxes.
2. 133 and 180: the closed hollow argument uses that the wall is the closure of its interior. True, not said.
3. 271: that every point of P joins a whole placement is deduced in one line from the coordinate test. Lean has the test, not this sentence.
4. 284 to 287: an infinite wall gives infinitely many retreats, the lemma needs finitely many. Repaired at 305 to 307.
5. 337 and 347: Hardt triviality and compatible triangulation are cited. I did not open the sources.
6. 404 to 419: "computable" means that a search ends. No number and no time bound.
7. 497 to 533: closed sets must be marked before eps is chosen, and the number M of bad levels must not depend on eps. Both hold, but the order of choices is scattered.
8. 54: at a positive gap "reading" must mean the clipped centres.

I read the budget section (465 to 553) less closely. My reading is not the independent second reading that `INDEX.md` asks for.

**Does not say:** anything for wrong assemblies, anything uniform in size, any count of moves beyond the length of the graph reading.

## Question 3: the explicit bound

`plate_turn_bounds.md` 8 to 48, `written`, no second reading. Lengths are in cells. N is the number of plate slots, m of rods.

L = max(8, 8m+N+2, 3N+m+2, N+5), d = 1/(1,000,000 L).

Every solid and the wall lie inside the nominal shape and contain each nominal cell trimmed by d. The material between is arbitrary. All rigid motions from the correct seats are allowed. Report f_i = clip(2 r_i - 1/2) for the centre shift r_i of plate i. Then:

- f always lies in X, so no assembled pose shows a forbidden setting.
- Two seats are joined exactly when whole slides join them. Nominal classes between seats never merge, and every class of X still occurs.
- The least weighted plate travel in each displayed class is unchanged (224 to 231).

I rechecked the constants and found no error.

**Not excluded:** extra classes. Rough surfaces can add loops at any size of error (770 to 845). **Scale:** for m = 2, N = 2 the bound is 5e-8 of a cell, half a nanometre for 10 mm cells. **Sharpness:** the order 1/L is shown by the long plates, which fail at 5/(8m+2). There the width 8m+N+2 dominates. Sharpness in the rod length is not shown, and the two constants differ by a factor above a million.

This settles, in writing, the statement that item 2 of `subtheorems.md` prints at line 79 (reachability below a stated width). The open part is the stronger "First step" at line 82.

## Question 4: latch, switches at rest, assembly

- **Latch.** No. `latchBox n` is a box of short rules, so the sliding and turning theorems apply to its solids **without** the latch rule and with free switches. The latch rule is a relation between whole states, with no continuous version, as `OneLatch.lean` says ("free sliding with the latch rule is not" treated).
- **Switches at rest.** Not stated. Holding switches restricts paths and deformations to a subcomplex, which can have more classes than the whole. `plate_paths.md` 125 says in one sentence that the equivalence restricts to any subcomplex. `stop_fixed` is the Lean part for the sweep. At gap zero unrolling fixes all plates, so the same holds there, a short deduction nobody wrote. At a positive gap nothing is written.
- **Assembly.** Assumed. The theorems start at a correct seat. `box_opens` lifts whole pieces straight up after cutting every plate, and plates are then taken as rigid and whole. By my computation wrong assemblies are not limited to one rod: with two plates and the rules (a), (b), exchanging both rods end for end makes the box show only 00.

## Question 5: open statements on turning

1. **New classes at a useful gap** (`subtheorems.md` 82 and "First test", `open_questions.md` 16). Is there c > 0 such that for every list F, retreats below c/L of the cover by cells and adjacent pairs add no class? Weaker: some inverse polynomial bound. Or find a family with new classes below every such bound. *Idea:* the tests of the inverse length bound confine all orientations. Missing is a legal retraction. *Failed:* one gap for all sizes (`uniform_turn_gap`), arbitrary surfaces (`rough_print_loops`), closeness alone (`plate_turns.md` 324).
2. **One meter for all gaps** (item 3). Can the progress intervals be fixed before the trims? *Idea:* a finite menu works, and one choice works along each ray. *First step:* can the exceptional levels fill an interval as the ratios of trims vary?
3. **Excluding wrong assemblies** (`open_questions.md` 16). Can asymmetric end rooms do it? *Failed:* counting all rigid placements (`every_orientation`).
4. **Latch and turning** (item 1). Join the falling latch to the plates with tolerances, reset and continuous motion. No idea on record beyond `FallingLatch.lean`.
5. **Prescribed relations at small size** ("Strongest next theorem"). First test: fill one given square and keep the least travel in every class.
6. **Puzzles that turn by design.** A bounded list of stops read from axes and cuts. No theorem found for solids (`jumbling_solids`).

Not on any list: a second reading, a Lean proof of the turning theorem, and switches at rest under turning.

## How the theorems of this group fit together

In Lean: `fits_iff` gives `sliding_iff`, then `choice_on_face`, `plate_equivalence`, `path_classes`. In prose: from `path_classes` to walks, the graph theorem, free turning at gap zero (uses `plate_equivalence`), small trims (uses gap zero and the lemma), the explicit bound (uses the sliding classes, not the trim theorem). The turning inequalities meet the solids only in prose.

**For the progress table.** Row "different ways to solve stay different": Lean in logic, Lean for solids on all plates, written for the puzzle reading. Not a full 1 by the Lean standard of the other rows. Row "parts that turn": no longer 0. A written proof exists for each fixed design, unreviewed, with the explicit bound in one direction.

## Mistakes or stale sentences found

1. `puzzles.md` 41 and 67: "For solids this is open", "Round trips stay apart in solids | open". Stale: Lean for exact sliding with all plates read.
2. `puzzles.md` 37 and 68: "Nobody has proved that it still blocks." Stale: written for small gaps that depend on the design.
3. `index/theorems.md` 113 and `PlatesOnRods.lean` 98: "has room to tilt". Wrong at exact size, where a rod can only roll.
4. `puzzles.md` 38: "The allowed gap shrinks as parts are added." True for rough parts in `printed_iff_whole`. For sliding with trimmed faces a bound independent of the number of parts is written (`plate_trim`).
5. `subtheorems.md` 149 to 155: the two rows and "75 percent" predate these results. Line 138 says so.
6. `subtheorems.md` 81: does not say that the statement at line 79 is settled in writing by the explicit bound.
7. `NoIdleLoops.lean` 81: solid parts "may bring idle loops back". `plate_equivalence` shows that exact sliding plates and rods do not.
