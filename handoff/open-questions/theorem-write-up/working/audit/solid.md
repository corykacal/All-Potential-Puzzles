# Audit: the solid boxes and the latch

Files: `proofs/PlatesOnRods.lean`, `proofs/OneLatch.lean`, `proofs/FallingLatch.lean`. Read at commit 42ab2cd and compared again with commit 912ffad: the three Lean files and `lab/check_station.py` are unchanged, and quotations from the notes below are from 912ffad unless marked as repaired. I read the statements and every definition they use. Types were printed once from `PlatesOnRods.lean` + `OneLatch.lean`. In that run both files were accepted without errors, and the nine theorems of `OneLatch.lean` listed at its end use only `propext`, `Classical.choice`, `Quot.sound`.

Extra files, all in `/root/out/audit/solid/`:

| File | What it is |
|---|---|
| `Joined.lean`, `joined.log` | The hypotheses of `every_box`, `circuit_box`, `box_iff_undoable` discharged. Accepted by Lean (section 4) |
| `types.log` | Exact types of the theorems below |
| `slides.py` | Counts visible slides for one puzzle move, N = 3 (section 2) |
| `weight.py` | What happens if the rods fall too, N = 3 (section 5) |
| `pawl.py` | A candidate pawl and lifter on the two chambers only, N = 3, 4, 5 (section 5) |

The three Python files are finite searches of mine with no second reading. They prove nothing beyond their range.

## 1. The definitions in ordinary mathematics

Cubes are points of Z^3. A solid is a set S of points of Z^3, and S + d is its shift by d in Z^3. B = {false, true}, and bit(false) = 0, bit(true) = 1.

**Box over V** (`PlatesOnRods.lean` 180). A set of parts, a hollow H in Z^3, a solid S_p for every part p, and a map `shown` from V to the parts. Every cube outside H is wall. The definition asks nothing else. Parts may be infinite in number, disconnected or empty, and H may be unbounded. Those properties come from `Made` and from `Listed B.Part`.

**Fits** (188). An arrangement a gives every part p a shift a_p in Z^3. It fits when S_p + a_p lies in H for all p, and S_p + a_p and S_q + a_q are disjoint for p different from q. "Full arrangement" in the prose means exactly this.

**Reads, look** (213, 1793). a reads x in B^V when a_shown(v) = (0, bit(x_v), 0) for all v. `look a` is defined for every a: its value at v is true exactly when the second coordinate of a_shown(v) is 1.

**Slide, Play** (200, 204). A slide moves one part by one cube along one axis and leaves all others. A play is a finite sequence of slides in which every arrangement fits. Its number k counts the slides of parts in the image of `shown`.

**Same R**, for a set R of positions in B^V (219). (i) Every fitting a reads some x. (ii) x is in R exactly when some fitting a reads x. (iii) For all k and all fitting a, b that read x, y: there is a play from a to b with number k if and only if there is a walk x = x_0, ..., x_k = y in R in which consecutive positions differ in exactly one coordinate (`Route`).

**Single** (1355). For all a, b, k: a play with pushes of groups and number k exists exactly when a play of single slides with number k exists. A push that moves m shown parts adds m, not 1.

**Puzzle** (1764). A set P with a relation `move` that is never true of p and p. No finiteness, no start, no goal. `Undoable` means the relation is symmetric. `Route p k q` is a walk with exactly k moves.

**Turns, Plays** (1798, 1809). Given `read` from B^V to P. `Turns a k b` is a play of single slides in which read(look) changes exactly k times. **B.Plays read Z** means: (i) for every p some fitting a has read(look a) = p. (ii) For all k and all fitting a, b: Turns a k b if and only if Z has a walk of exactly k moves from read(look a) to read(look b).

**Made lo hi** (1529). Every cube of H lies strictly inside the block from lo to hi. The walls (block minus H) are one connected set, where neighbours share a face. Every part is nonempty and connected. Every drawing S_p lies in the block.

**Lifts** (2370), for pieces p with cubes C_p and a number turn(p). For all p different from q with turn(p) <= turn(q) and every whole h >= 0: C_p raised by h along the third axis is disjoint from C_q. So p can go straight up while all pieces with the same or a later turn are still in place. The turns are lid 0, upper plate halves 1, rods 2, lower plate halves 3, tray 4. The cut is between height 0 and height 1. Heights that are not whole are argued only in the comment.

**Machine parts, Shown n** (`OneLatch.lean` 173). N = n + 3. A switch for every ordered pair (u, v) with u different from v, a left row and a right row with one piece for each of the N positions, a latch and a button. All of them are "shown" parts. Hidden are n = N - 3 helper plates for each row and all rods.

**Legal** (210). (i) left u and right v both on, u different from v, requires switch (u, v) on. (ii) Each row has some piece on. (iii) Latch out: exactly one left piece is on. Latch in: exactly one right piece is on. (iv) Button in: every right piece that is on is also on in the left row.

**seen, reading, place** (238, 487, 1627). The position shown is the piece that is on in the left row while the latch is out, and in the right row while it is in. `name` from {0, ..., N-1} to P turns it into a position of the puzzle.

**Kept(s, t)** (272). Every switch is the same in s and t.

**Latch(s, t)** (397). Kept(s, t), and if the latch is in at s and out at t then the button is in at s.

**Wheel(s, t)** (409). Kept(s, t), and the pair (latch, button) either stays or takes the next step of the cycle (out, out), (in, out), (in, in), (out, in), (out, out). Wheel implies Latch.

**Slides law a b** (1485). a and b fit, b comes from a by one single slide, and law(look a, look b) holds. Only changes of `look` are seen by a law. Every law between Wheel and Latch allows look to stay.

**Ready sigma a** (1631). a fits, and every switch plate stands as sigma says. Nothing is asked of rows, latch, button, helpers or rods.

**Becomes law sigma name Z** (1637). (i) Every p is shown by some ready arrangement. (ii) For all k and all ready a, b: there is a sequence of slides obeying `law` from a to b in which the shown position changes exactly k times if and only if Z has a walk of exactly k moves from place(a) to place(b).

## 2. Direct answers

**Which starting arrangements are allowed? Can hidden parts be anywhere?** Yes. In `Same` and `Plays` both ends range over all arrangements that fit, with every integer shift of every part allowed at first. `fits_iff` shows what is left: each plate in one of two places, each rod in one of four, each rod where its rule allows. In `Becomes` the ends are also all such arrangements, with the one condition that the switch plates stand as sigma. Latch and button may be in or out at the start and at the end, and the free row may be in any legal state. With k = 0 this also says that any two arrangements with the same position are joined without a visible slide (`Same`), or without a change of the position (`Plays`, `Becomes`). Nothing is said about loops.

**What is counted?** There are two different counts, and the prose does not always say which one is meant.

| Theorems | The number k |
|---|---|
| `rules_box`, `every_box`, `circuit_box`, `pushes_play`, `build_single` | Slides of shown plates. In a `Same` box each such slide changes one coordinate of x, so this is also the number of changes of the vector x |
| `machine_box`, `box_iff_undoable`, `undoable_of_box`, all box theorems of `OneLatch.lean`, `latch_plays`, `free_plays` | Changes of the reading. Slides of shown plates that leave the reading alone are free |
| `steps_route`, `Joined.glide_route` | No count. They only say that some k exists |
| `falling_latch` | One push and the fall after it |

The two counts differ as soon as a reading forgets something. In `latchBox` the switches, rows, latch and button are all shown plates, but the position changes only when the latch goes in. For N = 3, going from "only u on, latch and button out" to the same state for v takes at least 8 slides of shown plates for one move of the puzzle. The first 3 already change the position (computed, `slides.py`). Latch in, button in, latch out, button out is 4 visible slides and 0 moves. So a sentence such as "with exactly k changes of what it shows" is right for `latchBox` only if "what it shows" means the named position.

## 3. The theorems

### `PlatesOnRods.lean` `fits_iff` (line 753)
- Says: Let the pieces be numbered injectively by numbers below N, and let F be a list of rules with at most three choices each. An arrangement fits if and only if there are s in B^(pieces) and w_r in B x B for every rod r such that plate i is shifted by (0, bit(s_i), 0), rod r by (bit(w_r1), 0, bit(w_r2)), and w_r is allowed: the choice named by w_r is met by s. Choice 2 is used when w_r2 is true, otherwise choice 0 or 1.
- Hypotheses easy to overlook: rules of length at most 3. A rule that names a piece in both positions leaves its rod free. An empty rule means that nothing fits.
- Does not say: that an arrangement exists.
- Mismatch with prose: none.

### `PlatesOnRods.lean` `rules_box` (line 1713)
- Says: Let V and H be finite, F a list of rules of length at most 3 on V + H, and R a set of positions in B^V. Assume `SamePuzzle R (Written F)`: x is in R exactly when some hidden setting h makes (x, h) meet F, and for all (x, h), (y, g) meeting F and all k, F can be played from one to the other with exactly k visible moves if and only if R has a walk of k moves from x to y. Then the box of F is `Same R` and `Single`, is `Made`, and has |V| + |H| + |F| parts. The outer block measures 8M + K + 3 by 3K + 2M + 3 by K + 7 for K = |V| + |H| plates and M = |F| rods (from `low` and `high`; the walls are not counted as a part).
- Hypotheses easy to overlook: the whole assumption `SamePuzzle`. It says that hidden pieces never get in the way. `lift_same` (2004) supplies it when nothing is hidden. Sizes are lengths of the given lists, so a list with repeats counts twice.
- Does not say: anything about a list whose hidden pieces can jam. For such a list `play_rules` and `rules_play` still match plays of the box with plays of F, hidden pieces included.
- Mismatch with prose: `index/theorems.md` `plates_on_rods`: "Every list of m rules of at most three pieces each on N two-place pieces is a closed box ... It shows exactly the legal positions, and plays with exactly k visible slides match solutions with exactly k moves." True when all pieces are visible. With hidden pieces the condition above is missing. The file header is close ("Some of the pieces may be hidden. Their moves are free.") but also does not name it.

### `PlatesOnRods.lean` `every_box` (line 1726)
- Says: Assume that for every n and every R in B^n there is a finite set K and a list of rules of length at most 3 on n + K pieces that is the same puzzle as R. Then for every n and every R there is a box with finitely many parts that is `Same R`, `Single` and `Made`. A box for each R, not one box for all.
- Hypotheses easy to overlook: the first assumption is `CompactMachine.every_puzzle`, now filled in (section 4). The moves of R are all single changes between positions of R. One cannot forbid a single change between two legal positions. R may be empty, and then nothing fits in the box.
- Does not say: any size.
- Mismatch with prose: none, once the hypothesis is filled in.

### `PlatesOnRods.lean` `circuit_box` (line 1740)
- Says: Let G be rules on n + K pieces with `SamePuzzle R (Written G)`, length at most 3 each, exactly 20n + 24g + 10 of them, and |K| = 16n + 16g + 9. Then the box of G is `Same R`, `Single`, `Made`, with 17n + 16g + 9 plates and 20n + 24g + 10 rods, together 37n + 40g + 19 parts.
- Hypotheses easy to overlook: no circuit occurs in the statement. It enters only through `CompactMachine.circuit_machine`. The circuit tests single positions of n two-place pieces, and the moves are single changes.
- Does not say: that the box is small for a puzzle in which one move changes many parts. That is `small_machine` with `machine_box`, with another count of k.
- Mismatch with prose: none after the join.

### `PlatesOnRods.lean` `machine_box` (line 2025)
- Says: Let F be rules of length at most 3 on a finite set I, `read` a map from B^I to P, and Z a puzzle on P. Assume `Machine`: every p is read from some state meeting F, and for all k and all s, t meeting F there is a play of single moves with exactly k changes of the reading if and only if Z has a walk of k moves. Then the box of F with |I| + |F| parts `Plays read Z` and is `Made`. All plates are shown parts and only the rods are hidden.
- Hypotheses easy to overlook: k counts changes of the reading.
- Does not say: `Single` or `steps_route` for the reading. Both follow from `rules_box` with `lift_same`, but nobody wrote it down.
- Mismatch with prose: none.

### `PlatesOnRods.lean` `box_iff_undoable` (line 2051)
- Says: Assume that if Z is reversible then there is a machine for it as in `machine_box`. Then Z is reversible if and only if some box with finitely many parts, together with a reading of its shown parts, is `Made` and `Plays read Z`.
- Hypotheses easy to overlook: the assumption is the forward half of `UniversalPuzzle.machine_iff_undoable` and needs P finite and nonempty. For an empty P the equivalence is false, because B^K is never empty. The backward half needs no assumption.
- Does not say: a size.
- Mismatch with prose: "A finite puzzle is ... exactly when" in `index/theorems.md` and `subtheorems.md` leaves out "with at least one position". Harmless, but the final statement should have it.

### `PlatesOnRods.lean` `undoable_of_box` (line 1852)
- Says: For every box with parts of any shape and number, every reading of the shown parts and every puzzle Z: if B.Plays read Z then every move of Z is reversible.
- Hypotheses easy to overlook: single slides, no house rule, and `Plays` for all fitting arrangements. `one_way_needed` removes the last two limits.
- Mismatch with prose: none for "No box of loose solids plays a one-way move".

### `PlatesOnRods.lean` `pushes_play` (line 1314) and `build_single` (line 1357)
- Says: For a box built from short rules with finitely many hidden pieces, whatever a play with pushes of groups does from a to b with number k, single slides do from a to b with the same number k. `build_single` adds the easy converse.
- Hypotheses easy to overlook: a push with m shown parts counts m. Boxes of this construction only.
- Does not say: that the number of pushes is kept, or anything about pushes under a house rule such as the latch.
- Mismatch with prose: none.

### `PlatesOnRods.lean` `steps_route` (line 2314)
- Says: Let V be finite, B `Same R` and `Single`, and a, b fitting arrangements that read x, y. A walk of whole steps of groups of parts from a to b exists if and only if R has a walk from x to y of some length.
- Does not say: how long, or anything about house rules or a reading. Continuous sliding enters through `GridMotion.glide_iff_whole` (section 4). Printed parts enter through `printed_iff_whole`, where one gap for each moving part and one more must add up to less than one cube.
- Mismatch with prose: none.

### `PlatesOnRods.lean` `build_made` (line 1616) and `box_opens` (line 2526)
- Says: `build_made`: the box of short rules is `Made` with the block above. `box_opens`: for every fitting arrangement a, cut walls and plates between heights 0 and 1. Then lid, tray, all plate halves and all rods are connected, and they `Lift` in the stated order.
- Does not say: how halves are joined, or that pieces are supported on the way.
- Mismatch with prose: none.

### `OneLatch.lean` `rules_same` (line 1431) and `slides_iff` (line 1525)
- Says: `rules_same`: for every n, `Legal` is the same puzzle as the list `rules n`, in the sense of `SamePuzzle`, with 2N(N-1) + 3N - 4 rules of three choices and 2(N - 3) hidden helpers. `slides_iff`: let B be `Same R`, and let `law` allow every look to stay. For every reading and all fitting a, b: slides of B obeying the law lead from a to b with exactly k changes of the reading if and only if single legal moves in R obeying the law lead from look a to look b with exactly k changes.
- Hypotheses easy to overlook: a law speaks only about `look` of the shown plates before and after one slide. Rods and helpers cannot be ruled.
- Mismatch with prose: none.

### `OneLatch.lean` `latch_plays` (line 815) and `free_plays` (line 839)
- Says: Let `name` map N = n + 3 numbers onto P, let Z be any puzzle on P, and let the switch (u, v) be on exactly when name u = name v or Z has the move from name u to name v. For every law with Wheel implies law and law implies Latch, and all legal s, t with these switches: single moves obeying the law lead from s to t with exactly k changes of the position if and only if Z has a walk of k moves. With `Kept` alone in place of the law the same holds for the puzzle `both Z`, in which every move may also be made backwards.
- Mismatch with prose: none.

### `OneLatch.lean` `one_latch` (line 1731)
- Says: For every n, with N = n + 3, the one box `latchBox n` has 3N^2 + 4N - 8 parts, is `Made` for some block, and opens as in `box_opens` from every fitting arrangement. For every set P, every map `name` from N numbers onto P and every puzzle Z on P there is one setting sigma such that (a) for every law between Wheel and Latch, `Becomes law sigma name Z`, (b) `Becomes Kept sigma name (both Z)`, and (c) `Becomes Kept sigma name Z` if and only if Z is reversible.
- From `rules_box`: N^2 + 3N - 4 plates, 2N^2 + N - 4 rods, outer block 17N^2 + 11N - 33 by 7N^2 + 11N - 17 by N^2 + 3N + 3 cubes. For N = 3 that is 14 plates, 17 rods and 153 by 79 by 21. These three sizes are my arithmetic and are not in the repository.
- Hypotheses easy to overlook: N >= 3. One box for each N, not one box for all puzzles. Smaller puzzles are covered by giving several numbers the same name. P is nonempty because numbers are mapped onto it. `Kept` is part of every law, so resting switches are a house rule too. One part moves at a time.
- Does not say: anything about pushes of groups or continuous sliding with the latch rule, loops, size from a circuit, a solid latch, or the slides between two moves.
- Mismatch with prose: `research/open_questions.md` 20: "One box of solid blocks with one latch plays every finite puzzle" turns "a box for each N" into one box. `index/lean.csv` names only the latch as a house rule and not the resting switches, and omits N >= 3. The header of the file states both.

### `OneLatch.lean` `every_puzzle` (line 1748)
- Says: For a finite P with at least one element and any Z on P there are name and sigma such that `latchBox |P|`, which has room for |P| + 3 positions, `Becomes Latch sigma name Z`.
- Does not say: that the box is made or opens (this is in `one_latch`). For |P| >= 3, `one_latch` gives the smaller box with N = |P|.
- Mismatch with prose: none that matters.

### `OneLatch.lean` `goals_alike` (line 1765)
- Says: If `Becomes law sigma name Z`, then for every set of goals, every ready a and every k: some ready b with a goal position is reached from a with exactly k changes if and only if Z reaches a goal from place(a) with exactly k moves.
- Hypotheses easy to overlook: a must be ready. "Take any arrangement" in the header omits this.
- Does not say: "no dead ends of its own" as a formula. It follows by applying the statement to every arrangement that is reached, which stays ready because the law keeps the switches. That is a short deduction, and a fair reading.

### `OneLatch.lean` `one_way_needed` (line 1797)
- Says: Take any box, any symmetric law on the looks of its shown parts, any set of wanted arrangements and any reading of whole arrangements, hidden parts included. If every p is shown by a wanted arrangement and plays between wanted arrangements match walks of Z with the same k, then Z is reversible.
- Hypotheses easy to overlook: single slides. The law sees only whether shown parts have second coordinate 1.
- Mismatch with prose: none. This is the stronger form of `undoable_of_box`. At 912ffad `subtheorems.md` cites it.

### `OneLatch.lean` `switches_least` (line 1975)
- Says: Let S be a finite set of two-place switches and `plays` any relation between settings in B^S and puzzles on N = n + 3 named positions. If each setting plays at most one puzzle and every puzzle is played by some setting, then |S| >= N(N - 1).
- Hypotheses easy to overlook: positions have fixed names. A machine that may rename positions is not covered. Puzzles with one-way moves are included, and for reversible puzzles alone the count is different. That `latchBox` meets the hypotheses follows from `Becomes.one` and `one_latch`, which is not stated as a theorem.
- Mismatch with prose: the header says "any machine that plays all puzzles with N positions, each with its own setting" and does not mention the names.

### `FallingLatch.lean` `at_rest` (line 212), `falling_latch` (line 292), `push_back` (line 352)
- Says: In a hollow of eight cubes lie three dominoes with any integer shifts. `at_rest`: the arrangements that fit and in which the pawl cannot go down one cube are exactly four, one for each choice of bolt out or in and button out or in. `falling_latch`: from one of them to another there is a turn if and only if exactly one of bolt and button changes and not (bolt comes out while the button is out). A turn is one push by one cube of any group that contains the bolt or the button, followed by falling of the pawl until it rests. `push_back`: for parts of any shape and a hollow of any shape, a push between two fitting arrangements can be pushed back.
- Hypotheses easy to overlook: only the pawl falls. The button slides up and is assumed to stay up. The bolt moves along the first axis, the button and the pawl along the third.
- Does not say: anything about plates, rods or `latchBox`.
- Mismatch with prose: `index/theorems.md` `falling_latch`: "So some part has to prefer one direction, and one small part that does is enough." Enough for this latch, yes. Enough for puzzles is not proved, as the limits line says. "Weight does this while the box stands upright" and, in the header, "one small part with weight is enough": weight would also pull down the raised button, and in the full box the rods (section 5).

## 4. The joins

Hypotheses from other files:

| Theorem | Hypothesis | Comes from |
|---|---|---|
| `every_box` | for every n and R a faithful list of short rules with finitely many hidden pieces | `CompactMachine.every_puzzle`, whole statement |
| `circuit_box` | `same`, `small`, `rules`, `inner` | `CompactMachine.circuit_machine`, its four parts |
| `box_iff_undoable` | Z reversible implies a machine with short rules | `UniversalPuzzle.machine_iff_undoable`, forward half, dropping its bound on the number of all moves |

`/root/out/audit/solid/Joined.lean` fills them in. Concatenation order:

```
cd /root/app/proofs
cat CompactMachine.lean UniversalPuzzle.lean GridMotion.lean PlatesOnRods.lean \
    /root/out/audit/solid/Joined.lean | lean --stdin
```

**Lean 4.12 accepted it in one run** (34 s, no error, no warning, log in `joined.log`). Results, each with only the three standard axioms:

- `Joined.every_box (n) (R)`: no hypothesis left.
- `Joined.circuit_box (C : Circuit n g)`: a box that is `Same C.Accepts` with 37n + 40g + 19 parts.
- `Joined.box_iff_undoable [Listed P] (start : P) (Z)`: Z is reversible if and only if it is a made box with a reading. P is finite and nonempty.
- `Joined.glide_route`: for a `Same` and `Single` box with finitely many parts, a continuous sliding motion joins two full arrangements if and only if the puzzle has a walk between their positions. `printed_iff_whole` was not joined here.

The only work is to carry statements across the copies of the same definitions. `OneLatch.lean` needs no such join. It has no open hypotheses and is checked after `PlatesOnRods.lean`.

## How the theorems of this group fit together

In Lean:
- `fits_iff` gives `build_same`, and with `build_single` and `build_made` it gives `rules_box`.
- `rules_box` + `lift_same` + `turns_iff` give `machine_box`, and then `box_iff_undoable` with `undoable_of_box`.
- `rules_same` + `rules_box` + `slides_iff` + `latch_plays` and `free_plays` give `one_latch`, with `box_opens`.
- `Joined.lean`: `CompactMachine`, `UniversalPuzzle` and `GridMotion` with `PlatesOnRods`.

Only in prose:
- The slim box. `machine_box` with the list of `SlimBox.one_slim_box` gives a solid box with at most 165 M parts for reversible puzzles with a small move test. The step "everything else works while the switch plates rest" is now close: take `slides_iff` with the law "the switch plates stay" and R = all rules met, then match `Moves` with `Turns` of `Setting F sigma` by induction. Short, not written down.
- Printed parts for the boxes of this group (`printed_iff_whole`).
- The falling latch as the latch of `latchBox`. Missing, see section 5.

## Item 1 of "What is missing" in `subtheorems.md`

At 912ffad item 1 has been rewritten as "A physical realization of the latch law". It now says that `OneLatch.lean` proves the discrete construction with the rule and that joining `FallingLatch.lean`, tolerances, reset and continuous motion are open. That agrees with this audit. The comparison below is with the older text of the item, which stated the whole theorem in three sentences.

1. "Every finite puzzle, with one-way moves or without, is such a box with one latch." **Lean: proved** by `one_latch` and `every_puzzle` in this form: P finite and nonempty, whole steps of single parts, exact number of changes of the position, all ready arrangements at both ends, solids connected and closed, box can be opened.
2. "The latch is one plate that clicks in and can only be pulled out again while a second plate, its release button, is pushed in." **In Lean this is the law `Latch`**, a rule that the player is assumed to obey. No solid enforces it.
3. "Without the latch no box can play a one-way move." **Lean: proved** by `undoable_of_box` without house rules and by `one_way_needed` with any symmetric house rule on the shown parts and any set of wanted arrangements.

Lean also has more than the item asks: one box for all puzzles with at most N positions (N >= 3), the free choice of the law between Wheel and Latch, the exact effect of leaving the latch out (`both Z`), and N(N - 1) as the least number of switches.

What remains:

| Gap | Status |
|---|---|
| The latch is a house rule and not a solid | `missing`. `FallingLatch.lean` has a solid latch alone |
| The switches rest by a house rule | For reversible puzzles on N positions with resting switches `one_latch` (c) settles it in the same sense. To get rid of the rule in a box for one given puzzle, add one rule with a single choice for each switch. Its rod then blocks the switch plate, and the box has 4N^2 + 3N - 8 parts. This is my deduction, not written down and not checked. In one box for all puzzles the switches have to be movable, so some such rule or a cover stays |
| The size follows N, the number of positions, and not a circuit | `missing` for one-way puzzles. `CircuitBox`, `SlimBox` and `small_machine` all assume reversible moves (`Simple.undo`). At 912ffad this is item 5 of `subtheorems.md`, with a construction in words (two pictures and the latch, size about (n+g) log(n+g)) that is marked "not written in Lean yet" |
| Pushes of groups and continuous sliding with the latch rule | `missing`. `Box.Single`, `steps_route` and `glide_iff_whole` have no house rule. First define the rule for a push and for a motion, for example: the latch plate leaves its inner place only while the button plate is at its inner place. Then show that rounding to whole steps keeps it |
| The slim solid box for reversible puzzles with resting switches | Short deduction from `slides_iff`, not written down |
| Loops of the box with the latch | `missing`. The new files `PlateHomotopy.lean` and `PlatePaths.lean` settle loops for sliding in the box of `rules_box` without a house rule, for the reading of all plates. They know no latch rule. An early record of another agent (`handoff/open-questions/counterexamples/filing/final.md`) argues that the present latch box has extra loops. I did not check it. See `loops.md`, section 2 |

## 5. What would join `FallingLatch` to `latchBox`

**The two plates.** Plates are numbered by their place in the list of pieces: N(N - 1) switches, N left, N right, latch, button, helpers. So the latch plate has number L = N^2 + N and the button plate L + 1 (read off from the list, not stated in Lean). Write M = 2N^2 + N - 4 for the number of rods.

| | Latch plate | Button plate |
|---|---|---|
| Out (false) | layer y = 3L + 1 | layer y = 3L + 4 |
| In (true) | layer y = 3L + 2 | layer y = 3L + 5 |
| Width | x from -1 - L to 8M | x from -2 - L to 8M |
| Height | z from -1 to 2N - 1 | z from -1 to 2N - 2 |
| Rods that name it | N(N - 1), from `leftRule` and `rightRule` | N, from `homeRule` |

Each plate is one cube thick and fills its layer except for the rod holes, which lie at heights 0 and 1. The chambers are neighbours. The wall y = 3L + 3 between them has only the rod windows. Above both chambers is solid wall up to z = N^2 + 3N.

**Why `falling_latch` cannot be used as it stands.** Both plates slide along the same axis y. In `FallingLatch.lean` the bolt slides along x, and the button along z, the axis of the pawl. One push moves its whole group in one direction, so the button plate cannot raise a pawl that falls along z. A further part that the hand moves up is needed. `open_questions.md` 20 says the same: "one hidden lifter that only the button plate releases". The latch plate itself can be the bolt: when it is in, layer 3L + 1 is empty and the pawl can drop behind its top edge. The files also use different definitions (`UniversalBox.Place`, `Legal`, group `Slide` against `PlatesOnRods.Place`, `Fits`, single `Slide`).

**A candidate.** With a column x0 and top T = 2N - 1, cut two shafts and add two parts. The pawl has cubes (x0, 3L+1, T), (x0, 3L+1, T+1), (x0, 3L+1..3L+4, T+2) and may be one higher. The lifter has cubes (x0, 3L+4, T-2), (x0, 3L+3, T-2..T+1) and may be one higher. The button plate gets a hole at (x0, T-2), so that the raised lifter needs the button plate in. In a search of these two chambers alone (`pawl.py`, N = 3, 4, 5, no rods, start given) there are exactly six resting arrangements: lifter up only with the button in, and the pawl down exactly when the latch is in and the lifter is down. The single changes of the two plates are exactly those that `Latch` allows, after free moves of the lifter. One push can also take both plates in together. This is `computed` for the two chambers and is no proof for the box.

**The missing statement.** Let B+ be `latchBox n` with the two shafts, the hole, the pawl and the lifter. Call an arrangement at rest if it fits and the pawl cannot go down. A turn of the hand is a push by one cube of one part other than the pawl, or of the lifter with the pawl on it, followed by the fall of the pawl until it rests. Then:

> For every n, every P, every `name` from n + 3 numbers onto P and every puzzle Z on P, with sigma = `code name Z`: every p is shown by some arrangement at rest with switches sigma. For all k and all arrangements a, b at rest with switches sigma, turns that leave the switches alone lead from a to b with exactly k changes of the position if and only if Z has a walk of exactly k moves from place(a) to place(b).

No latch law occurs in it. What has to be proved:

1. **Places.** `fits_iff` for B+: the parts of `latchBox` fit as before, and the pawl and the lifter have two places each, with "lifter up implies button in" and "pawl down implies latch in and lifter down". `plate_place` and `rod_place` must be redone for the larger hollow. If every shift is to be allowed at the start, the two new parts must fit nowhere else. The short parts of the candidate probably fail this, since a lifter may fit into a free layer with its foot in a rod hole. Stems longer than every chamber would cure it.
2. **Rest.** For each place of the other parts there is exactly one resting place of the pawl.
3. **No cheating.** Every turn, seen on the parts of `latchBox`, is a slide that obeys `Latch`, or moves nothing there.
4. **No loss.** Every slide of `latchBox` that obeys `Latch` can be made by turns after free moves of the lifter.
5. **Conclusion.** 3 and 4 give Run of turns if and only if Run of `Box.Slides (latchBox n) Latch`, and `latch_box` finishes. The rule now depends on the hidden lifter, so it is not a law on looks and `Becomes` cannot be used directly. A simulation lemma like `slides_iff` is needed.
6. **Groups.** If the hand may push any group, `pushes_play` is needed with the latch rule. For the push that takes both plates in, one has to show that latch first, button second is legal.
7. **Made and opened.** Walls with shafts and the plate with its hole are connected. `box_opens` must change, because the lifter sits in the wall that belongs to the lid.

**Weight is not an innocent choice for the fall.** The statement lets only the pawl fall. In `latchBox` the rods also have two heights. If every rod falls after each push too, the box no longer works. With N = 3 and all six moves allowed, in none of the four directions along x and z can every position be reached from every other one, even from the best placed rods, and in two of the four no move of the puzzle can be played at all (`weight.py`, ideal latch, hand lets go after each push). Reason: to change from a met choice 0 to choice 2, a rod has to be held up while the plate moves. Along y the plates themselves would fall. So the theorem needs a spring that acts on the pawl alone, or friction, or a hand that holds rods, and each of these is its own model. The lifter must stay up as well.

## Mistakes or stale sentences found

Still true at 912ffad:

1. `index/theorems.md` has no entry for `OneLatch.lean`, the main result on one-way moves. Only `index/lean.csv` has it, without N >= 3 and without the resting switches as a rule.
2. `index/theorems.md` `plates_on_rods`: the condition `SamePuzzle` is missing for lists with hidden pieces ("Every list of m rules ... It shows exactly the legal positions, and plays with exactly k visible slides match solutions with exactly k moves"). For a list with helpers this needs that the helpers can always be adjusted. The entry also passes from "visible slides" to puzzles with a reading without saying that the count is then changes of the reading. Its limit "loops are not treated" is true of the file, but the next entry, `plate_equivalence`, now treats them and should be named there.
3. `research/open_questions.md` 20: "One box of solid blocks with one latch plays every finite puzzle". It is one box for each N, and `subtheorems.md` line 50 says it correctly ("at most N positions").
4. `lab/check_station.py`, table `DEPS` (line 885): `OneLatch`, `NoIdleLoops`, `BlindPlay`, `PuzzleLimits`, `SwitchCount`, `FreeLabels`, `CircuitBox`, `SlimBox` are missing although each says "Prepend ...". The runner feeds them to Lean alone and they fail. This explains the eight failures in `/root/out/station.log`, whose first error is "unknown namespace 'PlatesOnRods'". `OneLatch`, `NoIdleLoops`, `BlindPlay` and `PuzzleLimits` pass when their file is put in front (my runs for this report and for `loops.md`). The other four I did not run.
5. `FallingLatch.lean` header and its entry in `index/theorems.md`: weight as the cause of the fall ignores the raised button, and the rods in the full box (section 5).
6. `index/lean.csv` lists CompactMachine, UniversalPuzzle and GridMotion under needs for `PlatesOnRods`, while the file stands alone. They are needed only for the join, which was in no file until `Joined.lean`.
7. `subtheorems.md` on the slim box: "`OneLatch.lean` proves a related restriction for its own construction." It proves more. `slides_iff` holds for every `Same` box and every house rule about the looks of shown plates. Only its use for the slim list is unwritten.

Repaired between 42ab2cd and 912ffad, listed so that nobody repairs them twice: the sentence that only the necessity of the latch is in Lean, the rows "Reversible and one-way together | 0" and "6.5 of 10", the missing names `OneLatch.lean`, `FallingLatch.lean` and `one_way_needed` on `subtheorems.md`, and the two-picture construction that was mentioned without a description. The new count "7.5 of 10, about 75 percent" gives "Reversible and one-way together" a full point. That is fair only with the latch and the resting switches as rules, which the page says above the table.

Not a mistake but worth one line in the write-up: the box of `one_latch` leaves the switches, the latch and the reading to the player. Before the falling latch is joined, "the box is the puzzle" means "a player who keeps two rules plays exactly the puzzle".
