# Audit: one fixed box, one key, and continuous motion

Files: `proofs/UniversalBox.lean`, `proofs/OneKey.lean`, `proofs/GridMotion.lean`, `proofs/PrintedBox.lean`, at commit 912ffad. I read the statements and every definition they use. I did not run Lean and did not recheck any proof. All theorems below have status `lean` in the index, and that is taken as given.

Extra files, in `/root/out/audit/motion/`: `lean_cheat.py` and `controls.py`. They hold the numerical check of section 6. It is mine, in floating point, with no second reading. In the name of the first file "lean" means leaning.

Notation. A position of n two-place pieces is a function x from {0..n-1} to {false, true}. R is a set of positions. `Route R x k y` is a walk of exactly k moves from x to y that stays in R. Each move changes exactly one piece.

## 1. UniversalBox.lean

### `UniversalBox.lean` `universal_box` (line 2369)

- **Says.** For every n (0 is allowed) there are a number N, a room, n plates and a comb such that the following holds. The room lies strictly inside the block |x|,|y|,|z| ≤ N. The walls are one piece. Each of their three layers (base, ring, lid) is one piece. Every plate and the comb is one piece. For **every** set R of positions there is a key, one piece, with four properties. (1) Every legal arrangement shows some x in R. (2) Every x in R is shown by some legal arrangement. (3) For all legal arrangements a and b that show x and y, and for every k, a play from a to b with exactly k visible steps exists if and only if `Route R x k y`. (4) For every legal arrangement a and every distance, the three layers and all loose parts can start further apart than that distance and reach the closed box with arrangement a inside, by sliding one solid by one cell at a time.
- **Definitions it rests on.**
  - `Cells` (63): a solid is any set of integer points.
  - `Fits` (72), `Apart` (76): lies in the room, shares no cell.
  - `Part n` (390): n plates, comb, key. So exactly two parts are hidden.
  - `Legal` (396): every part has some whole translation, lies in the room, and no two parts share a cell. All whole translations are tried. Nothing is guided.
  - `Slide` (400): any **group** of parts moves by one cell along one axis.
  - `Play` (406): all arrangements on the way are legal. A step counts 1 if some plate changes its place and 0 if none does.
  - `OneMove` (375), `Route` (379): see the notation above. The start must lie in R.
  - `Reads a x` (945): plate i stands at (bit(x_i), 0, 0). So every plate slides along the first axis by one cell.
  - `OnePiece` (1111): connected through faces. `Walls` (1318): the block minus the room.
  - `Spread` (1549): any two solids have more than the given number of empty layers between them along the third axis.
  - `Steps` (1524): one solid, one cell, one axis, nothing shares a cell.
  - `kit` (1903), `closed` (1910): the three layers and the n + 2 loose parts, and the arrangement in which they form the closed box.
  - `Boxed` (2360): room strictly inside the block, walls one piece, three layers one piece each.
- **Hypotheses easy to overlook.** None are needed. R can be any set, also empty. For empty R no arrangement is legal and the other clauses hold with nothing to check. The order is: first n, then the box, plates and comb, then R, then the key. So the box is fixed per n and not for all n at once.
- **Does not say.** It gives no size. N = 2V + 4n + 9 with V docks appears only inside the proof. It gives no number of hidden steps. It says nothing about continuous motion, gaps, turning, forces, or what holds the three layers together. The number of visible steps is a count of steps in which plates move, not of distance.
- **Mismatch with prose.**
  - `index/theorems.md`, limits: "Parts slide by whole cells, one at a time, and do not turn." The words "one at a time" are weaker than the theorem. `Play` lets any group move together. Only the assembly is one at a time. `PrintedBox.lean` repeats it in its header: "its parts move one cell at a time".
  - "The proof uses 2ⁿ(n + 1) docks" (`two_keys.md`) and "some key needs 2^n cells" (index) are correct short counts, but both are prose. No lemma in Lean states them.
  - The index says "single slides put the layers and the loose parts together from any distance". In Lean the distance is along one axis, in a stack that the proof chooses. It is not every scattered start.

### `UniversalBox.lean` `same_puzzle` (line 948)

- **Says.** Let d be a list of V ≥ 1 docks. Every dock shows one position or two positions that are one move apart, and every such pair has a dock. Then for every R the room with its plates, comb and the key made from R satisfies clauses (1), (2) and (3) of `universal_box`.
- **Definitions it rests on.** `Docks` (568), `Good` (576): a dock is good when all positions it shows lie in R. Only the key uses this.
- **Hypotheses easy to overlook.** Full arrangements are all legal arrangements. No "ready" state of comb or key is asked for. So "for all legal a and b" includes every setting of the hidden parts.
- **Does not say.** It does not promise that the play uses few hidden steps.
- **Mismatch with prose.** None. `puzzles.md` states it correctly: "wherever the hidden parts stand".

### `UniversalBox.lean` `box_opens` (line 2341)

- **Says.** For V ≥ 1, a full list of docks, N = 2V + 4n + 9, every R, every legal a and every distance, there is a spread arrangement b of all solids with `Steps` from b to the closed box that holds a.
- **Hypotheses easy to overlook.** Each step moves a single solid by one cell. Since a is any legal arrangement, this also covers every start position of the puzzle.
- **Does not say.** Steps are reversible, so the box can also be taken apart from every legal arrangement. That is true but is not stated as a theorem in this form. It does not say the order of the parts.
- **Mismatch with prose.** None. The order lid, key, plates, ring, comb in the header is the order of the proof.

## 2. OneKey.lean

### `OneKey.lean` `one_key` (line 1144)

- **Says.** Let n ≥ 7. Take any room, any n plates, any key, and for each plate an axis and a push of exactly +1 or -1 along it. Let S be any step relation in which every step moves the key and any set of plates together by one cell along one axis. Then this machine is **not** the same puzzle as "one or two pieces are in". Here "the same puzzle" means two things. The plates can show exactly the allowed positions. For all k and all legal pairs, a play with count k exists if and only if a route with k moves exists.
- **Definitions it rests on.**
  - `OneOrTwo` (361), `one_or_two_iff` (370): some piece is in, and no three different pieces are in.
  - `Machine` (446), `spot` (458): room, plates, axes, strokes, key. Plate v is **only ever placed** at its drawn place or one stroke further.
  - `Legal` (463): plates at those spots, key at any whole translation, all inside the room, no shared cells.
  - `Together` (485): a group step. `Alone` (480): one part moves.
  - `Play` (491): a step that moves m plates counts **m**.
  - `SamePuzzle` (500): as above.
- **Hypotheses easy to overlook.** (a) The plates are guided by definition. That is part of the model and not derived from the solids. (b) S may be any part of `Together`. So the theorem covers single steps, group steps and every house rule that forbids some steps. (c) Shapes are arbitrary. They may be empty, infinite or in several pieces. (d) Both directions of "same puzzle" are denied together. A box that shows the right positions but takes other numbers of moves is not excluded separately.
- **Does not say.** Nothing for n ≤ 6. Nothing for pushes of two cells or more. Nothing for turning, gaps or continuous motion. Nothing about other puzzles on seven pieces: it gives one puzzle that no such box plays.
- **Mismatch with prose.**
  - `puzzles.md`: "No box with a single loose part, of any shape, is this puzzle." It omits that the sliders are guided. The header of the file says it: "Each plate slides along an axis of its own."
  - For "two is the exact number", see section 5.

### `OneKey.lean` `one_key_two_axes` (line 1160)

- **Says.** Let n ≥ 5, all pushes ±1, and let some axis be used by no plate. Then the machine with steps of **single parts** (`Alone`) is not the same puzzle as "one or two pieces are in".
- **Hypotheses easy to overlook.** S is `Alone` here. The general S of `one_key` is missing.
- **Does not say.** Nothing about groups with five or six plates on two axes.
- **Mismatch with prose.** Yes, see section 7, number 2. The header of `OneKey.lean` is correct: "Here parts move one at a time."

### `OneKey.lean` `five_regions` (line 312)

- **Says.** In the grid Z² there are no five connected sets B_0..B_4 and ten connected sets C_ij (i < j) with all of the following. C_ij meets B_i and B_j. The B_i are pairwise disjoint. C_ij is disjoint from B_k for k different from i and j. C_ij and C_kl are disjoint when {i,j} and {k,l} are disjoint.
- **Definitions it rests on.** `Near` (99), `Reach` (103), `Joined` (306): connected by steps to the four neighbours inside the set.
- **Hypotheses easy to overlook.** Connectors with a common end may meet. Sets may be infinite.
- **Does not say.** It is for the grid. The statement for regions of the real plane is not derived.
- **Mismatch with prose.** Index: "ten connected regions that avoid all others". This is a little too weak as a result: connectors with a common end need not avoid each other, and the theorem still holds. `lean.csv` row 88 has the same wording.

### `OneKey.lean` `two_free` (line 615)

- **Says.** Assume the plates never meet each other or the walls, in any choice of their spots (`Quiet`), and every legal position has one or two pieces in. Then no legal arrangement with key place h has two different plates i and j that are both free at h. Free means: the key at h leaves both spots of the plate empty.
- **Definitions it rests on.** `Free` (529), `Quiet` (552). `quiet` (584) derives `Quiet` from the hypothesis that the legal positions are exactly "one or two in".
- **Does not say.** It is a lemma of the proof and needs no count of moves.
- **Mismatch with prose.** None.

## 3. GridMotion.lean

### `GridMotion.lean` `whole_steps` (line 380)

- **Says.** Take finitely many axes, any set of parts and any rules of the form "the cells of p and q are at least so many whole cells apart along one of these axes". If n small steps lead from a to b, then for some k ≤ 2 · (number of axes) · n there are k whole steps from the rounded-down a to the rounded-down b. Every stop of the whole steps is legal.
- **Definitions it rests on.**
  - `Line` (90): an ordered line with whole shifts and a whole part. The reals, the integers and fine grids are examples.
  - `Rules`, `Legal` (173, 176), `solids` (186): for cube solids, any two cells of different parts are a full cell apart along some axis. Touching faces are allowed.
  - `Joint` (180): each demand is met by one and the same side before and after the step.
  - `Motion` (196): n small steps. In each one every coordinate changes by at most one cell, the step is `Joint`, and parts outside M stay fixed.
  - `Step M` (203): a nonempty group inside M moves by one cell along one axis. `Walk` (208): all stops legal.
  - `wholes` (214): round every coordinate down.
- **Hypotheses easy to overlook.** The number of parts may be infinite here. A large number of axes makes the bound larger.
- **Does not say.** It is one direction. It does not bound steps for a continuous motion.
- **Mismatch with prose.** None.

### `GridMotion.lean` `glide_iff_whole` (line 1006)

- **Says.** Let there be finitely many parts and axes, arbitrary cube solids, and whole arrangements g and h. A continuous motion from g to h in which only parts of M move exists if and only if some number of whole group steps of M leads from g to h.
- **Definitions it rests on.**
  - `Continuum` (612): a complete ordered line. `Continuum Real` (1231) is the instance, with the reals built in the file.
  - `Glide` (702): a path through legal arrangements, continuous in every coordinate, that is a at one time and b at another. Parts outside M keep their place.
- **Hypotheses easy to overlook.** Finitely many parts and axes. Shapes may be infinite, so the walls can be a part. Translations only.
- **Does not say.** No number of steps, no number of plate moves, no travel, no loops.
- **Mismatch with prose.** The index does not say that the number of parts must be finite for continuous motion. The header of the file says it.

### `GridMotion.lean` `glide_iff_rounded` (line 1080)

- **Says.** The same for legal real arrangements a and b, if the parts outside M stand at whole places in both. A continuous motion exists if and only if whole steps join the rounded-down arrangements.
- **Hypotheses easy to overlook.** The fixed parts must stand at whole places.
- **Mismatch with prose.** None. The index states this limit.

### `GridMotion.lean` `glide_iff_single` (line 1480)

- **Says.** If in addition every part of M is exactly a box of cells, then steps of one part at a time are enough.
- **Definitions it rests on.** `Solo` (1319), `Blocks` (1336).
- **Hypotheses easy to overlook.** Only the moving parts must be blocks. Plates with holes, combs and rods with arms are not blocks. So this theorem does not apply to the boxes of this project. For plates and rods `pushes_play` in `PlatesOnRods.lean` gives single steps by another route.
- **Mismatch with prose.** None.

### `GridMotion.lean` `hook_needs_groups` (line 1570)

- **Says.** For one pair of plane shapes (a 3 by 3 ring without its centre and one corner, and a peg in the centre) no walk of single steps leaves the start, and one group step does.
- **Does not say.** It has no walls and lies in the plane. It shows only that groups cannot be dropped in general.
- **Mismatch with prose.** None.

### `GridMotion.lean` `printed_iff_whole` (line 1915)

- **Says.** Let a cell be N fine units wide. Every part p gets a trim t_p. The printed part lies inside the full cells of p and contains every cell of p trimmed by t_p on all sides. Let r be a whole number with t_p + t_q ≤ r for all different p and q, and let 2 t_p < N. Let m be the length of a list that contains all moving parts. **If (m + 1) · r < N**, then a continuous motion of the printed parts between two whole arrangements g and h exists if and only if whole steps of the full solids lead from g to h.
- **Hypotheses easy to overlook.** Finitely many parts and axes. Fixed parts stand at whole places. The walls are one of the parts, so r must cover the gap between two moving parts as well as the gap to the wall. If each moving part is trimmed by e on each face, then r is 2e. Both ends are whole arrangements. The trimmed part need not be one piece. No turning.
- **Does not say.** See section 4.
- **Mismatch with prose.** Yes, see section 7, numbers 1 and 3.

## 4. Question (1): the model of motion

**Paths.** A motion is a curve of translations. With P parts and three axes it is a path in the real space of 3P coordinates. Each coordinate is continuous. Many parts may move at once, at different speeds, back and forth. Parts may touch. No part turns.

**Fixed parts.** The box is one of the parts. It stays at one whole place during the whole motion.

**A real gap.** The full parts have width of whole cells. A printed part is a little smaller. It lies between the full solid and the solid in which every cell is trimmed by t_p. The gap r is the **sum** of the trims of two neighbours.

**The exact condition.** (number of moving parts + 1) · r < width of a cell, strictly. Gaps are fractions r/N of a cell.

| Box | Moving parts | Condition for a cell of width 1 |
|---|---|---|
| Any | m | (m + 1) r < 1 |
| 10 mm cells, 0.4 mm gaps | 23 pass, 24 do not | 24 · 0.4 = 9.6 < 10, but 25 · 0.4 = 10 |
| `universal_box` with n plates | n + 2 | (n + 3) r < 1. The join is not in Lean |
| Plates and rods, N plates and M rods | N + M | (N + M + 1) r < 1. The join is not in Lean |
| `circuit_box` with n pieces and g gates | 37n + 40g + 19 | (37n + 40g + 20) r < 1. The join is not in Lean |

**Intermediate arrangements.** Without gaps every arrangement on the way rounds down to a whole arrangement that whole steps reach. This is `glide_iff_rounded`, since every time of a motion is the end of a shorter motion. With gaps, `glide_play` (1784) gives for every reached real arrangement b one shift for each axis, the same for all parts, after which b rounds down to a whole arrangement that whole steps reach. The shift may depend on the time.

**What is not said about the way.** Nothing says that the rounded arrangements follow each other in order, or how many there are. So "a solution with exactly k moves" is proved for plays of whole steps only. For a continuous motion of any of these boxes the four audited files prove only that some k exists. For the box of plates and rods the newer files `SlidingPlates.lean`, `PlateHomotopy.lean` and `PlatePaths.lean` say more, for exact parts that only slide. `UniversalBox` has nothing of this kind.

## 5. PrintedBox.lean, and how the theorems fit together

### `PrintedBox.lean` `legal_grid` (line 62)

- **Says.** For every family of solids and every whole arrangement, "legal" of GridMotion and "no two pieces share a cell" of UniversalBox are the same.
- **Definitions it rests on.** `solid` (43), `grid` (47), `back` (53) translate places into coordinates and back. `Loose` (88): the three wall layers are held and the n + 2 loose parts may move.
- **Mismatch with prose.** None.

### `PrintedBox.lean` `walk_iff_play` (line 279)

- **Says.** Let the room lie strictly inside the block, and let a be a legal arrangement. For every b: some number of group steps of GridMotion leads from the closed box with a to the closed box with b if and only if some play of UniversalBox leads from a to b.
- **Hypotheses easy to overlook.** It holds for every room and every shape of n plates, a comb and a key.
- **Does not say.** The two numbers of steps are not related. It is "some k" on both sides. Printed parts and continuous motion do not appear.
- **Mismatch with prose.** None that is false. In `puzzles.md` it stands for "The same box when groups of parts move". `universal_box` already allows groups by itself. What `walk_iff_play` adds is the bridge to GridMotion.

### `PrintedBox.lean` `real_steps` (line 344)

- **Says.** Take rules R, a gap r with (m + 1) r < N, and a motion in **small steps with play** from a real arrangement a to a real arrangement b. The fixed parts start at whole places. For a shift s that is clear at a, the fixed parts are still at their places in b. For every shift s' that is clear at b, whole steps lead from the shifted and rounded a to the shifted and rounded b.
- **Definitions it rests on.** In GridMotion: `loose` (1620) weakens every demanded distance by r, `snap` (1627) shifts and rounds down, `Clear` (1631) says that no part is too close to a cell border.
- **Hypotheses easy to overlook.** It is about `Motion`, not `Glide`. One direction only.
- **Mismatch with prose.** The header says "take a motion with play between any two real arrangements" without saying that it is a motion in small steps. The step from a continuous motion to small steps exists in GridMotion, but the combined statement is not written in this file.

### What is joined where

| Join | In Lean | Only in prose |
|---|---|---|
| `same_puzzle` + `docks` + pieces + `box_opens` → `universal_box` | yes | |
| UniversalBox plays = GridMotion whole steps, walls held | yes, `walk_iff_play` | |
| UniversalBox with continuous motion of exact parts | | A short deduction that I did not find written: `walk_iff_play` with `glide_iff_whole` gives "a continuous motion joins the closed boxes with a and b if and only if x and y are joined by a route in R" |
| UniversalBox with printed gaps | | The missing statement. It needs a list of the n + 2 movers, the trims, and a proof that trimmed parts stay one piece. `PrintedBox.lean` and `puzzles.md` call it open. All three seem routine. The mathematics is in `printed_iff_whole` |
| Plates and rods with `glide_iff_whole` and `printed_iff_whole` | `steps_route` gives the whole-step side | The conclusion stands in a comment of `PlatesOnRods.lean`. No theorem names both |
| `one_key` with continuous motion | | Comment in the header of `OneKey.lean`. The guide of each plate would have to be written as a rule first |
| `one_key` + `universal_box` → two is the exact number | | See below |

**"Two is the exact number of loose parts."** The two files use different models. In UniversalBox the plates are free solids and a group step counts 1. In OneKey the plates have two spots by definition and a group step counts one for each plate. The conclusion still holds, by a short deduction that nobody has written down. Suppose a box in the sense of UniversalBox with plates and one loose part were this puzzle. Every legal arrangement shows a position, so the plates only stand at their two spots. A step in which two plates move would be a play with count 1 between positions that differ in two pieces, and no route has length 1 there. So every visible step moves exactly one plate and both counts agree. `one_key` then gives a contradiction. This needs all plates to slide by one cell and n ≥ 7. For 1 ≤ n ≤ 6 the exact number is not known in general (`open_questions.md` asks for it).

## 6. Older notes on turning, and the exact parts

The new files on turning (`plate_turns.md`, `plate_turn_bounds.md`, `plate_paths.md`, `PlateTurns.lean` and others) are audited elsewhere. This section covers the older entries and my own work.

**What the older entries say.**

| Entry | Exact content | Status |
|---|---|---|
| `finite_motion_map` (`known.md`) | Schwartz and Sharir 1983. The legal places of finitely many bodies given by polynomials, turning included, split into finitely many cells that can be computed. The number of cells may grow doubly exponentially. It gives no answer for a family of boxes | published, theorems read |
| `small_gap_type` (`families.csv`, `background/motion.md`) | If parts and box depend on a gap ε > 0 through polynomial conditions, then for each fixed design there is ε0 such that all gaps below ε0 give homeomorphic motion spaces, and either all or none of them reach the goal. Turning is allowed. No size for ε0. It says nothing about gap zero | `written` |
| `tolerance_topology` (`known.md`) | Baryshnikov, Bubenik and Kahle 2014, for hard balls: no change of shape at a given clearance if some direction widens every tight gap. For plates and rods it is not proved | published, other objects |
| `two_disc_jumbling` (`known.md`) | Hearn and others 2023, two overlapping discs that turn by fixed angles. Which pairs of angles can give infinitely many pieces | published, does not bear on tilting |
| `jumbling_solids` (`known.md`) | Observations on twisty puzzles from a secondary source | no theorem |
| `bar_tolerance` (`crossbar_tolerance.md`) | For crossed flat bars with given sizes, all moving, shifting and turning **in the plane**: no pin passes a closed place while stated inequalities hold. Tilting out of the plane was only derived by hand and sampled | `written` in the plane, `draft` out of it |

**Can parts of exact size turn inside the exact hollow?** (Status `draft`, mine, for the box of plates and rods.)

- Plates cannot turn. They fill the width and height of their chambers.
- Rods cannot tip in length. They fill their lanes from end to end.
- Rods **can roll** about their long axis, but only while all their arms lie in empty layers. The end bar allows at most about 20.8 degrees.
- A rolled rod gives no new move. An arm that meets its plate has no room to roll. So at every time every rule with arms still has a plate that stands at its right place.

The new note `plate_turns.md` proves the same with a clean argument ("Why a rolled arm cannot pass a stop"). I tried to break that step with random rolled arms and could not. The bound on the core of the rod is needed there. Without it the step would fail near the largest roll.

**What this means for compactness.** With shrinking gaps the spaces of legal places are compact and shrink to the space at gap zero. So for each fixed box there is a small gap below which two whole arrangements are joined exactly if they are joined at gap zero **with turning allowed**. Three things follow.

1. Compactness alone is not enough. It leads to gap zero with turning, not to sliding. The lemma that rolling adds nothing at gap zero is needed as well.
2. Compactness gives no size of the gap.
3. It speaks about which arrangements can be reached. It does not exclude new loops. That needs the extra argument of `plate_turns.md`.

For `UniversalBox` nobody has done the analysis at gap zero. So for that box nothing is known about turning, not even for very small gaps.

**The gap condition of GridMotion is not enough once parts can turn.** (Numerical, mine.) Take two plates p and q, the rules "p out or q in" and "q out or p in", and M rods: the first and the last carry these rules and all rods between carry empty rules. Only the positions out-out and in-in are legal, and no sliding joins them. Now trim every face of each moving part by e. Plate p leans, so that its left end is at "out" and its right end at "in". Then one rod shifts, q slides across, the other rod shifts, and p straightens at the other side.

| M | e | (moving parts + 1) · 2e | Result |
|---|---|---|---|
| 4 | 0.05 | 0.70 < 1 | passes. All parts stay apart by at least 0.014, and no point moves more than 0.0014 between samples |
| 10 | 0.02 | 0.52 < 1 | passes. All parts stay apart by at least 0.004, and no point moves more than 0.0007 between samples |
| 4 | 0.04 | 0.56 < 1 | no room for the leaning pose (control) |

In both cases `printed_iff_whole` says that no sliding motion joins the two arrangements. So the theorem is right and its condition does not carry over to hands that tilt. The gap needed for the trick falls about like 1/(6M) (estimate: e ≥ (4/3)/(8M − 2)). The repository has a related example at trim 5/(8M + 2), which lies above the limit of GridMotion. This one lies below it.

## 7. Mistakes or stale sentences found

Most serious first. None of them touches a proof.

1. **Small gaps are stated too strongly.** `index/lean.csv`, row GridMotion: "small gaps between printed parts change nothing". `puzzles.md`, claims table: "Smooth sliding and small gaps reach nothing new". The theorem covers reachability between whole arrangements, for parts that only slide. Under the same gap condition a tilt can reach a new position (section 6), and `plate_paths.md` shows that small gaps can add loops. Suggested: "parts with small gaps that only slide reach the same whole arrangements".
2. **Five plates and groups.** `index/theorems.md`, `one_key`: "... also when groups of parts slide together. ... When the plates use only two of the three axes, five plates are enough for the same conclusion." `index/lean.csv`, row OneKey: "also when parts move in groups; with plates on two axes five plates are enough for this". Lean has the five-plate theorem only for steps of single parts. Add "if parts move one at a time".
3. **The number of moves is lost in continuous motion.** `universal_box` counts visible moves exactly, and `glide_iff_whole`, `printed_iff_whole` and `walk_iff_play` only say "some number of steps". `puzzles.md` says so ("Moves are not counted here"). Any page that joins the two must not claim "exactly k moves" for a smoothly moved or printed box.
4. **Stale rows in `puzzles.md`.** "Turning. ... Nobody has proved that it still blocks", "Turning, larger gaps, hands, friction | open" and "Round trips stay apart in solids | open". Commit 912ffad has a written proof for turning with sufficiently small gaps (`plate_turns.md`), a written bound for the gap (`plate_turn_bounds.md`), and Lean proofs for round trips of exact sliding parts (`PlatePaths.lean`). Gaps of practical size are still open.
5. **"Two is the exact number"** (`index/theorems.md`, header of `OneKey.lean`) is a join of two different models that is not in Lean and not written in prose. It is true for seven or more plates, see section 5. The index sentence does not repeat "seven or more".
6. **"One at a time"** in the limits of `universal_box` is weaker than the theorem, which allows groups.
7. **PlatesOnRods.lean**, header of `steps_route`: "By `glide_iff_whole` ... the same holds for continuous sliding. By `printed_iff_whole` ... also for printed parts". Correct as mathematics, but there is no theorem with this statement. The claims table in `puzzles.md` marks it "Lean".
8. **PrintedBox has no entry in `index/theorems.md`.** `lean.csv` has one. It should say "in small steps" for `real_steps`.
9. **The counts 2ⁿ(n + 1) docks and 2ⁿ cells** are correct and only in prose. Their status is "short deduction, written in the header", not `lean`.
10. **Finite number of parts** is missing in the index entry `grid_motion` for continuous motion.
