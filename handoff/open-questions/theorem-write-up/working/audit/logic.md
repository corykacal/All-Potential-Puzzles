# Audit: the logic core

Repository at commit 912ffad. The proof files of this group did not change since 42ab2cd. I read the statements and the definitions they rest on, printed the types of the main theorems in one Lean run (`logic/checks.lean`, `logic/checks.log`: no error, no `sorry`), and recomputed every size formula with exact integers (`logic/numbers.py`). I did not re-verify proofs.

Words used below. **Reversible** means: whenever p to q is a move, q to p is one (`Undoable` in Lean). N is a number of positions, n a number of bits, g a number of NAND gates. "Pieces" never includes the switches. Sizes are for lists of rules on at most three pieces. Where I write "my deduction", nobody has written the argument down in the repository.

## Short answers to the three questions

### 1. What "a circuit checks a move" means

The same condition is used in `small_machine`, `CircuitBox.circuit_box` and `SlimBox.slim_box`. It is `Right` in `UniversalPuzzle.lean`, line 868.

- **Inputs.** 2n bits. Input (false, v) is bit v of a picture x, input (true, v) is bit v of a picture y. Nothing else. The switches are inputs of the circuit inside the box, not of the move test.
- **Gates.** NAND with two wires. A wire is an input or an earlier gate, and both wires may be the same. Constants are not free. Three gates give both constants if there is at least one input.
- **Answer.** One wire, which may be an input.
- **Function.** For **all** pairs x, y in {0,1}^n with x different from y:

  > answer(x, y) = 1 if and only if pos(x) = pos(y) or pos(x) to pos(y) is a move of Z.

  At x = y nothing is asked. The machine has a separate piece `alike` for equal pictures.
- **Pictures.** `pos` is a function on all of {0,1}^n and has to reach every position. So **there are no illegal pictures**. A bit string that means nothing must be mapped to some position, and then the circuit has to recognise it as another picture of that position. Or the puzzle gets extra positions. `stickers` does the second: its positions are all colorings.
- **Symmetry.** It is not a hypothesis, and nothing is asked of the wiring. It follows: Z is reversible, so the right side is symmetric, so answer(x, y) = answer(y, x) for all x different from y. It is needed, because the circuit always reads picture 0 first and picture 1 second, and either one can be the one that is shown. A test that is right in one direction only has to be replaced by "C(x, y) or C(y, x)", which costs 2g + 3 gates. The result is then the puzzle with every move made reversible. If Z is not reversible, a `Right` circuit may exist, but `circuit_box` and `slim_box` say that the box is then not Z.

**Two different circuits have the same name in the prose.** In `CompactMachine.circuit_machine`, and so in `PlatesOnRods.circuit_box`, the circuit reads one picture of n bits and says whether that single position is legal. A move there is always "one visible piece changes its place". That circuit does not check moves.

### 2. Exact sizes

| Theorem | Switches | Other pieces | Rules | Step constant d |
|---|---|---|---|---|
| `small_machine` (one puzzle) | 0 | 4n + 3g + 4 | 10n + 7g + 3 | 4n + 6g + 6 |
| `one_box` | N² | 12N² + 28N + 4 | 28N² + 66N + 3 | 24N² + 52N + 6 |
| `pair_box` (N ≥ 1) | N(N-1)/2 | 12N² + 28N + 10 | 28N² + 66N + 17 | 24N² + 52N + 18 |
| `circuit_box` | 4gn + g² + 2n + 1 | 36gn + 9g² + 22n + 3g + 4 | 84gn + 21g² + 52n + 7g + 3 | 72gn + 18g² + 40n + 6g + 6 |
| `one_small_box`, W = 2n + g + 1 | ≤ W² | ≤ 9W² | ≤ 21W² | 18W² |
| `slim_box`, B = (d+1)2^d, 2^(d+1) ≥ 2n + 3g + 1 | 6B | 45B + 4n + 3g + 4 | 105B + 10n + 7g + 3 | 90B + 4n + 6g + 6 |
| `one_slim_box`, L = 2n + 3g + 1, M = L(⌊log₂ L⌋ + 1) | ≤ 6M | ≤ 49M | ≤ 110M | 96M |
| `sticker_box`, G = m(pc(3p+7)+3)+3 | mp² | 4pc + 3G + 4 | 10pc + 7G + 3 | 4pc + 6G + 6 |
| `cube_box` | 27648 | 783481 | 1828212 | 1566384 |
| `free_labels` (N ≥ 1) | least number: ⌈log₂ N⌉ | no size given | no size given | no size given |

The step constant d means: a walk of k moves can be played with at most (k + 3)d moves of pieces, hidden ones included.

- `one_box` has one switch for every **ordered** pair (p, q), also for p = q. The theorem itself names the switch set P × P and gives no number for it. N² is its size when the list of P has no repeats.
- One box serves all puzzles on N positions (`one_box`, `pair_box`), or all puzzles with a move test of at most g gates on n bits (the circuit boxes). There is one box for each N or for each (n, g), not one box for all sizes.
- Numbers for the cube, n = 144 and g = 12135, recomputed. `slim_box` with exponent 15 (B = 524288): 3145728 switches, 23629945 pieces, 55136628 rules. `circuit_box`: 154248274 switches, 1388271442 pieces, 3239300121 rules. `small_machine` for this one puzzle: 36985 pieces, 86388 rules.
- The written result `clique_box` (index/theorems.md, status written, N ≥ 4) has N(N-1)/2 switches, 2N - 3 other pieces and N(N-1)/2 + N - 2 rules. It is far smaller than `one_box` and `pair_box`, which are `lean`.

### 3. "One small solid box ... at most 165 M parts"

**The number is right. The theorem that is cited does not apply. The last step is a short deduction that nobody wrote down. So the sentence must not have the status `lean`.**

*Arithmetic.* The box has one plate for each piece, switches included, and one rod for each rule. 6M + 49M + 110M = 165M. The exact total of `slim_box` is 156B + 14n + 10g + 7. With the best exponent it stayed at or below 163M for all n < 80, g < 120, with the maximum at n = g = 0. The logarithm has base two and is rounded down. For the numbers of the cube the exact total is 81,912,301 and 165M is 96,872,160. Walls are not counted. `box_opens` cuts every plate in two, so before gluing there are more loose parts.

*Citation.* The page says: "`machine_box` of `PlatesOnRods.lean` turns every list of short rules into a box". `machine_box` (line 2025) has the hypothesis `Machine (Meets F) read Z`: the whole list F, with all its pieces free to move, already is the puzzle Z. This fails for the slim list, because there the switches are pieces as well and can be changed. The theorem that fits is `rules_box` (line 1713), used with `lift_same F` (line 2004). Show all plates and take as "puzzle" the set of all states that meet F. Then `box (F.map lift)` is `Same` as `Meets F`, is `Single`, is `Made`, and has (switches + pieces + rules) parts. This needs no hypothesis except that the rules are short.

*What is missing in Lean.*

1. **Everything else works while the switches rest.** Most of it exists. `OneLatch.slides_iff` (line 1525) holds for **every** box B with `B.Same R` and every house rule about shown parts that allows staying. The rule here is "no switch plate moves". It gives: slides that keep the rule join arrangements a and b with exactly k changes of the reading if and only if single moves of pieces that keep the rule do so in `Meets F`. One lemma remains:

   > Let s and t be states of switches and pieces that meet F, both with switch part σ. Single moves that meet F and never change a switch lead from s to t with exactly k changes of the reading if and only if there is an m with `Play (Setting F σ) read (pieces of s) k m (pieces of t)`.

   Proof, in both directions by induction along the walk. A step changes exactly one of switches and pieces. The rule excludes switches, so it changes one piece. Both ends meet F and have switch part σ, which is what `Setting F σ` says. The reading looks only at pieces. Then the field `same` of `Plays` from `one_slim_box` gives the walks of Z, and `shows` together with `Same.positions` shows every position. One also has to translate between the copies of `Listed`, `Meets`, `Puzzle` and `Route` in the two namespaces. My deduction. `solid.md` reaches the same conclusion independently.
2. **The switches can be set inside the closed box.** True, not written. By `settle` every legal state leads to one in which `free` is on, and `resting_fits` shows that this state is legal for every setting. Every rule that names a switch also contains the choice "`free` is on" (`gateRules`, `rules`). So there the switches can be changed one at a time. My deduction.
3. **Groups and smooth motion with resting switches.** `pushes_play` and `steps_route` are about boxes in which every part may move. The version with parts that are held is not stated.
4. **Nothing holds the switches.** While `free` is on they slide like any other plate, and then the box is another puzzle. That they rest is a rule for the player, as in `one_latch`.

*Scope.* One box for each pair (n, g). Only reversible puzzles with a `Right` circuit of at most g gates. Pure sliding in whole steps. The position is read off up to 2n + 1 plates, and then through `pos`, which depends on the puzzle.

*A stronger sentence for a single puzzle.* `small_machine` followed by `machine_box` needs no switches and has no gap of this kind. Every reversible puzzle with a `Right` circuit is a solid box with (4n + 3g + 4) + (10n + 7g + 3) = **14n + 10g + 7 parts**, lengths exact. Each theorem is `lean`. The join is one application, not stated in Lean or in prose. The page `plate_paths.md` states a neighbouring result (94n + 10g + 117 movers, from `small_exact`), which also keeps the loops and has the status written. For the numbers of the cube the smaller box has 123,373 parts.

## The theorems

### Definitions of `CompactMachine.lean` and `TwoCopy.lean`

Both files carry the same definitions under their own names (`CompactMachine` lines 57 to 127 and 403 to 430, `TwoCopy` lines 42 to 100 and 346 to 455).

- `OneMove x y`: y differs from x in exactly one piece.
- `Route R x k y`: a walk of k single changes from x to y, all positions in the set R.
- `Play L x h k y g`: from visible x, hidden h to visible y, hidden g with exactly k visible changes and any number of hidden changes, all states in L.
- `SamePuzzle R L`: (a) x is in R if and only if some hidden h has L x h. (b) For all k and all legal states (x, h), (y, g): a play with k visible changes joins them if and only if a walk of k moves joins x and y in R.
- `Listed`, `size`: a finite type with a list of its members. Repeats are allowed, so `size` can exceed the true number.
- `Rule`, `Holds`, `Meets`: a rule is a list of (piece, place), and holds if at least one entry is true.
- `Sharp`, `Clean` (412, 415): no rule names one piece in both places.
- `Readable F` (430): the visible positions for which some hidden state meets F. `Written F` (426): the states that meet F.
- `Circuit n g` (1302), `Accepts` (1320): g NAND gates on n bits, the answer on one wire.

Here "a puzzle" is a set of positions of n two-place pieces, and a move changes one piece. Such a puzzle is always reversible.

### `CompactMachine.lean` `compact_machine` (line 1286)
- Says: Let F be a list of m rules on n visible pieces and a finite set W of h hidden pieces, `Clean`, each rule with at most three entries. Then `compact F` has rules of at most three entries, `SamePuzzle (Readable F) (Written (compact F))` holds, and there are exactly 20n + 8m + 2 rules and 16n + 4h + 4m + 5 hidden pieces. The hidden pieces of F may jam. Those of `compact F` never do.
- Hypotheses easy to overlook: `Clean F`. A rule that names one piece in both places always holds, so it can be deleted first, but then m is the number of the remaining rules.
- Does not say: any bound on the number of hidden moves. Nothing about puzzles in which a move changes several pieces. Nothing about loops.
- Mismatch with prose: the file header ("Take any list of m rules"), `index/theorems.md` `compact_lean` ("A rule with h formula bits and m clauses on n switches becomes a machine") and `index/lean.csv` omit `Clean`.

### `CompactMachine.lean` `circuit_machine` (line 1433)
- Says: For every circuit C of g gates on n bits, the set of positions that C accepts is the same puzzle as a list of exactly 20n + 24g + 10 rules of at most three entries with exactly 16n + 16g + 9 hidden pieces. The set may be empty.
- Hypotheses easy to overlook: none. The circuit checks a position and not a move.
- Does not say: a bound on hidden moves.
- Mismatch with prose: the table in `research/universal/subtheorems.md` lists this file under "The size follows a circuit that checks one move". Wrong for this file.

### `CompactMachine.lean` `every_puzzle` (line 1541)
- Says: For every n and every set R of positions of n two-place pieces there are finitely many hidden pieces and a finite list of rules of at most three entries that is the same puzzle as R. The empty set is included.
- Hypotheses easy to overlook: none.
- Does not say: any size. `SwitchCount.every_set` gives one.
- Mismatch with prose: `index/known.md` `solution_graphs` says "Lemma 3.5 is `every_puzzle` of TwoCopy.lean without a size". There is no theorem of this name in `TwoCopy.lean`. It is in `CompactMachine.lean`.

### `TwoCopy.lean` `two_copies` (line 324)
- Says: Let `Good x d` be any relation between visible positions x and settings d of finitely many pieces D. Assume: (1) Good x d implies that x is in R. (2) Every x in R has some d with Good x d. (3) For every single move from x to y inside R there is **one** d with Good x d and Good y d. Then `Machine Good` is the same puzzle as R. The machine has two copies of d, two on switches, at least one of them on, and a copy that is on is good for x.
- Definitions: `Hid D` (159) = two on switches and two copies of D. `Machine` (162).
- Hypotheses easy to overlook: (3) is the strong one. In the usual circuit check x determines all gate values, so (3) fails as soon as one legal move changes the value of a gate. `CompactMachine.lean` exists to remove it.
- Does not say: that any puzzle satisfies (3).
- Mismatch with prose: `index/lean.csv`: "Two copies of a rule give a machine with the same solutions". Without the three conditions this is false. The file header states them.

### `TwoCopy.lean` `written_rules` (line 459) and `rules_iff` (line 426)
- Says: `rules_iff`: the list `rules F` is met exactly by the states of `Machine (Written F)`. `written_rules`: if F has m rules of at most w ≥ 1 entries on visible pieces and d helper pieces, and conditions (1) to (3) hold for `Written F`, then `rules F` is the same puzzle as R, has 2m + 1 rules of at most w + 1 entries and 2d + 2 hidden pieces.
- Hypotheses easy to overlook: (3) again. The rules grow by one entry, so rules on three pieces become rules on four.
- Does not say: rules on three pieces.
- Mismatch with prose: as for `two_copies`.

### `UniversalPuzzle.lean` `machine_plays` (line 873)
- Says: Let V be n bits, S any set of switches, C a circuit of g gates on two pictures and the switches, σ a fixed setting. If Z is reversible, `pos` reaches every position and C is `Right` for Z with this σ, then the states `Fits C out σ` with the reading pos(shown picture) play Z with step constant 4n + 6g + 6.
- Definitions it rests on:
  - `Puzzle P` (51): a relation `move` on P in which no position moves to itself. P may be infinite.
  - `Undoable` (56): reversible. `Route` (59): a walk of exactly k moves.
  - `OneMove` (66), `Play L read s k m t` (70): m single changes of pieces from s to t, all states in L, with exactly k changes of the reading.
  - `Plays L read Z d` (82): every position is read in some legal state. For all k and all legal s, t: a play with exactly k changes of the reading exists if and only if Z has a walk of exactly k moves from read(s) to read(t). If there is one, there is one with m ≤ (k + 3)d.
  - `Gates` (220), `Input` (312), `Says` (361), `Right` (868): see question 1.
  - `Piece` (318): for each bit two sides with a twin each, a pointer with a twin, `free`, `alike`, three pieces for each gate. Together 4n + 3g + 4 (`size_piece`, 1281).
  - `Fits` (343): the legal states in words.
  - `Listed`, `size` (143, 148): as above, repeats allowed.
- Hypotheses easy to overlook: `pos` is total and onto.
- Does not say: no idle loops. How to find the circuit.
- Mismatch with prose: none.

### `UniversalPuzzle.lean` `small_machine` (line 1409)
- Says: Under the same hypotheses without switches there is a list of exactly 10n + 7g + 3 rules of at most three entries on exactly 4n + 3g + 4 pieces that plays Z with step constant 4n + 6g + 6.
- Definitions: `Rule`, `Holds`, `Meets` (981 to 987), `Short` (1201): at most three entries. `rules` (1087).
- Hypotheses easy to overlook: see question 1. Z is reversible. P need not be given by a list.
- Does not say: one box for several puzzles.
- Mismatch with prose: none in the header or in `universal_puzzle_lean`.

### `UniversalPuzzle.lean` `one_box` (line 1455)
- Says: For every finite nonempty P there are K, a list F on P × P and K, and a reading of K, with the sizes in the table above, such that for every reversible Z on P there is a setting σ of the switches P × P with which the box plays Z.
- Definitions: `Setting F σ` (1399): the states of K that meet F together with σ. `table` (1355), `lead` (1330): a picture of N bits shows the first position whose bit is on.
- Hypotheses easy to overlook: `start : P`. The reading is the same for all puzzles.
- Does not say: that fewer switches or pieces are impossible. `pair_box` has half the switches, `clique_box` (written) far fewer pieces.
- Mismatch with prose: `index/theorems.md` `universal_puzzle_lean`: "One box with a switch per pair". Here it is a switch for every ordered pair, N² of them.

### `UniversalPuzzle.lean` `machine_iff_undoable` (line 1493)
- Says: Let P be finite and nonempty and Z a puzzle on P. Z is reversible if and only if there are a finite K, a list F of rules of at most three entries on K, a reading and a number d with `Plays (Meets F) read Z d`.
- Hypotheses easy to overlook: P finite and nonempty. The reading is an arbitrary function of all pieces.
- Does not say: any size. The stronger negative half is `undoable_of_plays` (124): with any set of legal states and any reading, a puzzle that is played is reversible.
- Mismatch with prose: none that matters. The table in `subtheorems.md` leaves out "nonempty".

### `CircuitBox.lean` `universal` (line 336)
- Says: For every finite J with j members and every g there is one circuit with 6gj + 3g² + 3j + g gates whose inputs are those of J and 2gj + g² + j + 1 switches. For every circuit with at most g gates on J there is a setting with which both give the same answer on all inputs.
- Definitions: `Wiring` (176), `Switch` (325), `size_switch` (327).
- Hypotheses easy to overlook: none.
- Does not say: that the size is best. It is quadratic.
- Mismatch with prose: item 5 of `subtheorems.md` uses this circuit for a size of (n + g) log (n + g). See the list of mistakes.

### `CircuitBox.lean` `circuit_box` (line 431)
- Says: For all n and g there is one list F of rules of at most three entries with the sizes in the table. For every circuit C with at most g gates there is a setting σ such that, for **every** puzzle Z and every `pos` for which C is `Right`: (Z is reversible and `pos` is onto) if and only if the box with setting σ plays Z with step constant 72gn + 18g² + 40n + 6g + 6.
- Hypotheses easy to overlook: σ depends on the circuit only.
- Does not say: for a circuit that is `Right` for no puzzle, nothing.
- Mismatch with prose: none. Not the same theorem as `PlatesOnRods.circuit_box`, which is about a circuit that checks positions.

### `CircuitBox.lean` `one_small_box` (line 488)
- Says: For each (n, g) there is one box with the bounds in the table. For every puzzle with `Simple n g Z pos` there is a setting σ with which every position is shown, and for all legal s, t and all k: a play with k changes of the reading exists if and only if Z has a walk of k moves, and then one with m ≤ 18(k + 3)W².
- Definitions: `Simple n g Z pos` (476): Z reversible, `pos` from {0,1}^n onto P, and some circuit with g' ≤ g gates is `Right`.
- Hypotheses easy to overlook: reversibility sits inside `Simple`.
- Does not say: anything for one-way puzzles.
- Mismatch with prose: none.

### `CircuitBox.lean` `undoable_simple` (line 554)
- Says: Every reversible puzzle on a finite nonempty P with N positions is `Simple` with n = N and g = 4N² + 8N + 3, for some `pos`.
- Hypotheses easy to overlook: N is the length of the list of P.
- Does not say: that pictures of log₂ N bits suffice with few gates.
- Mismatch with prose: none.

### `CircuitBox.lean` `stickers_simple` (line 658)
- Says: Let n ≥ 1 and let T be a list of m maps from n places to n places such that each t in T has a u in T with t(u(v)) = v for all v. Then the sticker puzzle of T on all 2^n pictures, with `pos` the identity, is `Simple` with g = m(7n + 3) + 3.
- Definitions: `stickers T` (584): x to y is a move if x ≠ y and some t in T gives y(v) = x(t(v)) for all v.
- Hypotheses easy to overlook: the inverse has to be in the list. A quarter turn and its inverse are two entries. A turn that changes nothing on the picture is no move. Positions are all pictures, not only those that can be reached.
- Does not say: that turns of a real object give such a list.
- Mismatch with prose: none.

### `CircuitBox.lean` `sticker_box` (line 698) and `cube_box` (line 842)
- Says: `sticker_box`: for p ≥ 1 places, c ≥ 1 bits of color and m there is one box with the sizes in the table that plays, after setting its switches, every sticker puzzle with at most m turns that are closed under inverses. `cube_box`: the case p = 48, c = 3, m = 12, and in addition the turns in the table `rubik` have a setting.
- Definitions: `turn` (689), `turnGates` (692), `rubik` (818).
- Hypotheses easy to overlook: as for `stickers_simple`. A move is a quarter turn, so k counts quarter turns. Positions are all 8^48 colorings. The real cube is the part that is joined to the solved coloring.
- Does not say: that `rubik` is the Rubik's Cube. The header says so and names a separate computation of the group order.
- Mismatch with prose: `index/lean.csv` ("sticker puzzles of the size of the Rubik's Cube") is careful and right.

### `SlimBox.lean` `slim_universal` (line 942)
- Says: If |J| + 3g + 1 ≤ 2^(d+1), one circuit with 15(d+1)2^d + g gates and 6(d+1)2^d switches does for circuits with at most g gates what `universal` does.
- Definitions: `Knobs` (272), `size_knobs` (293).
- Hypotheses easy to overlook: the room condition.
- Does not say: best constants.
- Mismatch with prose: none.

### `SlimBox.lean` `slim_box` (line 985) and `one_slim_box` (line 1030)
- Says: `slim_box`: the same statement as `CircuitBox.circuit_box`, with the sizes in the table, for every d with 2n + 3g + 1 ≤ 2^(d+1). `one_slim_box`: for all n and g one box with at most 6M switches, 49M pieces and 110M rules that plays, after setting its switches, every Z with `Simple n g Z pos`, with step constant 96M.
- Hypotheses easy to overlook: reversible puzzles only. The reading gives a picture, and `pos` is applied afterwards, so the "label" depends on the puzzle.
- Does not say: solids.
- Mismatch with prose: see question 3.

### `SlimBox.lean` `switches_needed` (line 1327)
- Says: Take any legal states that may depend on the switches S, and one fixed reading into pictures of 2m bits. If for every map t of the 2m places with t(t(v)) = v some setting plays the sticker puzzle with the single turn t, then m! ≤ 2^|S|.
- Definitions: `plays_unique` (1308): the same states with the same reading play at most one puzzle.
- Hypotheses easy to overlook: the reading does not depend on the setting. In `SwitchCount.switches_needed` it may.
- Does not say: anything about pieces or rules.
- Mismatch with prose: see the next one.

### `SlimBox.lean` `order_of_switches` (line 1390)
- Says: For every e ≥ 0 put m = 2^(e+1), n = 2m, g = 14m + 6. There is a box for all `Simple n g` puzzles with exactly 384(e + 7)2^e switches. Every box for them, with any legal states and a fixed reading into pictures, has at least e·2^e switches.
- Definitions: `Box` (1373).
- Hypotheses easy to overlook: one family only. n is a power of two and g = 7n + 6. At e = 0 the lower bound is 0.
- Does not say: the order for other relations between n and g.
- Mismatch with prose: `index/lean.csv`: "The box for all puzzles with a move test of g gates on n bits needs about N log N switches and pieces and rules for N=2n+3g+1; the order of the number of switches cannot be improved". "Needs" is wrong for pieces and rules, for which there is no lower bound in this file. For switches it is proved for the family only, and fails in general if g is much smaller than n. See the list of mistakes.

### `FreeLabels.lean` `merge` (line 110)
- Says: Suppose a machine plays W on X with constant d. Let ρ map X to P with a right inverse `lift`. Assume: a move of W either keeps ρ or is a move of Z between the images. Every move p to q of Z is a move lift(p) to lift(q) of W. From every u in X a walk of at most D moves of W that keeps ρ leads to lift(ρ(u)). Then the same machine with the reading ρ ∘ read plays Z with constant (2D + 2)·4d.
- Definitions: `Quiet` (69).
- Hypotheses easy to overlook: the joining walks are bounded by one D for all u.
- Does not say: anything about size.
- Mismatch with prose: none.

### `FreeLabels.lean` `one_machine` (line 509)
- Says: For each N ≥ 1 there is one finite list of rules of at most three entries, without switches, such that every reversible connected puzzle Z on N positions has a reading `label` and a number d with `Plays (Meets F) label Z d`.
- Definitions: `Connected` (503): any two positions are joined by some walk.
- Hypotheses easy to overlook: label and d depend on Z.
- Does not say: any size. The header says that the atlas has N·2^(N(N-1)/2) places.
- Mismatch with prose: none. In plain words the puzzle sits in the label here. This should not be told as "one machine is every puzzle" without that remark.

### `FreeLabels.lean` `labels_need_switches` (line 609) and `free_labels` (line 634)
- Says: `labels_need_switches`: if every reversible puzzle on N positions is played with some setting of the switches S and some reading, both chosen for the puzzle, then N ≤ 2^|S|, for any legal states. `free_labels`: for N ≥ 1, a box with short rules, n switches, and setting and label free exists if and only if N ≤ 2^n.
- Hypotheses easy to overlook: N ≥ 1. The label reads the pieces without the switches.
- Does not say: any size.
- Mismatch with prose: none.

### `SwitchCount.lean` `switches_needed` (line 446), `pair_box` (line 542), `least_switches` (line 564)
- Says: `switches_needed`: for any legal states L(σ) and readings read(σ), both given by the setting, if every reversible puzzle on N positions is played with some setting, then N(N-1)/2 ≤ |S|. `pair_box`: for N ≥ 1 a box with exactly N(N-1)/2 switches and the sizes in the table. Every setting plays some puzzle, and every reversible puzzle has exactly one setting. `least_switches`: for N ≥ 1 a box with n switches and one fixed reading exists if and only if n ≥ N(N-1)/2.
- Definitions: `pairs` (229), `wired N σ` (329): the puzzle in which the chosen pairs are joined.
- Hypotheses easy to overlook: each setting comes with one reading. `FreeLabels` shows what happens without this.
- Does not say: anything for classes smaller than "all reversible puzzles on N positions".
- Mismatch with prose: none in the header.

### `SwitchCount.lean` `switches_for_collection` (line 705)
- Says: Let P be finite and nonempty and let M different reversible puzzles on P be given. A box with n switches, short rules and one fixed reading that plays all of them exists if and only if M ≤ 2^n.
- Hypotheses easy to overlook: "different" means different as relations on P.
- Does not say: any size for the rest of the box.
- Mismatch with prose: none.

### `SwitchCount.lean` `sets_need_rules` (line 926), `some_set_needs_many_rules` (line 1215), `some_set_needs_heavy_rules` (line 1332)
- Says: `sets_need_rules`: let n + K ≥ 1. If every set of positions of n visible pieces is given by at most m short rules with K hidden pieces, then 2^(2^n) ≤ (2(n + K) + 1)^(3m). `some_set_needs_many_rules`: for every n ≥ 1 there is one set R such that every list F of short rules with any hidden pieces and `Allows F` = R has 2^n < 3n|F|. `some_set_needs_heavy_rules`: for every n there is an R such that every list with rules of any length has 2^n < (n + 2)·weight F.
- Definitions: `Allows F x` (885): some hidden state fits x. `weight` (1250): the entries of all rules plus one for each rule.
- Hypotheses easy to overlook: only "the same visible positions" is asked. Connections are not. So the bounds hold all the more for machines.
- Does not say: which set. That most sets are like this, although the same count gives it.
- Mismatch with prose: `subtheorems.md` has the headline "Most puzzles are not small." The sentence after it says "Some puzzles", which is what Lean has.

### `SwitchCount.lean` `every_set` (line 1905), `some_set_needs_many_pieces` (line 2104), `third_root` (line 2134)
- Says: `every_set`: for n ≥ 1, n ≤ 3t and every R there are short rules with exactly 6·2^t - 3 hidden pieces, at most 2^n + 6·2^t rules and `Allows F` = R. If R is not empty, they play the puzzle `onePiece R` with step constant 12·2^t - 5. `some_set_needs_many_pieces`: for every n some R has 2^n ≤ (2(n + k) + 1)³ for every machine with k hidden pieces. `third_root`: for n = 3t, t ≥ 1, 6·2^t - 3 hidden pieces are enough for every R, and some R needs k with 2^t ≤ 2(3t + k) + 1.
- Definitions: `onePiece R` (1722): positions are the members of R, a move changes one visible piece. `window` (1731).
- Hypotheses easy to overlook: the lower bound allows any number of rules.
- Does not say: the number of rules for a typical set up to a constant. The header names the gap.
- Mismatch with prose: none. This is a second proof of `CompactMachine.every_puzzle`, with sizes, in the language of `Plays`. The prose does not say so.

### `SwitchCount.lean` `puzzles_need_rules` (line 2162), `some_puzzle_needs_many_rules` (line 2203), `puzzles_need_pieces` (line 2229)
- Says: Fix k pieces and one reading into N positions. If every reversible puzzle on N positions is played by at most m short rules on these pieces with this reading, then 2^(N(N-1)/2) ≤ (2k + 1)^(3m). If 2k + 1 ≤ 2^b, b ≥ 1, some reversible puzzle needs at least N(N-1)/2 / (3b) rules. If all are played at all, N(N-1)/2 ≤ (2k + 1)³.
- Hypotheses easy to overlook: the reading is fixed before the puzzle.
- Does not say: a bound when the reading may be chosen for the puzzle.
- Mismatch with prose: none.

## How the theorems of this group fit together

**In Lean, without extra hypotheses**

- `machine_plays` + `rules_iff` + `rules_count` + `size_piece` give `small_machine`.
- `table` + `machine_plays` give `one_box`. `table` + `small_machine`, and `undoable_of_plays` for the other direction, give `machine_iff_undoable`.
- `universal` + `box_plays` give `circuit_box`, then `one_small_box`. `slim_universal` + `box_plays` give `slim_box`, then `one_slim_box`.
- `any_gates`, `all_gates` + `machine_plays` give `sticker_box`, then `cube_box`.
- `stickers_simple` + `slim_box` + `SlimBox.switches_needed` give `order_of_switches`.
- `UniversalPuzzle` + `SwitchCount` are used in `FreeLabels` (`machine_iff_undoable` on the atlas, then `merge`).
- Inside `CompactMachine`: its own stronger `two_copies` (line 383, it gives `Faithful`) + the split of long rules give `compact_machine`, then `circuit_machine` and `every_puzzle`.

**In Lean, but only in a joined run outside the repository**

- `CompactMachine` with `PlatesOnRods.every_box` and `circuit_box`, and `machine_iff_undoable` with `box_iff_undoable`. In the repository these are hypotheses. `/root/out/audit/solid/Joined.lean` fills them in.

**Short deductions that are written nowhere**

- `undoable_simple` with `one_slim_box`: one box for all reversible puzzles on N positions from the circuit box. It is worse than `pair_box`.
- `undoable_simple` with `small_machine`: one reversible puzzle on N positions with 12N² + 28N + 13 pieces and 28N² + 66N + 24 rules.
- `stickers_simple` with `one_slim_box`: one slim box for all sticker puzzles on n bits with at most m turns.
- `small_machine` with `machine_box`: a solid box with 14n + 10g + 7 parts for one puzzle.
- `one_slim_box` with `rules_box`, `lift_same` and `slides_iff`: question 3.

**No theorem connects the two halves**

- `CompactMachine` (a move changes one visible piece, `SamePuzzle`) and `UniversalPuzzle` (any moves, any reading, `Plays`) have no common theorem. For a nonempty set R the two notions should agree for `onePiece R` with the reading `window`, except that `SamePuzzle` gives no bound on hidden moves. `SwitchCount.every_set` proves the `Plays` version directly and with other sizes. A paper should pick one notion and derive the other.
- `TwoCopy.lean` is used by no other file. `CompactMachine` has its own copy. It can be dropped from the main line.

**Suggested main line for the write-up.** `small_machine` is the strongest single statement of this group. With g chosen from a table it gives one direction of `machine_iff_undoable`, and with `machine_box` it gives solids. `slim_box` is the version with switches. `least_switches` and `order_of_switches` are the limits. `circuit_box`, `one_small_box`, `one_box`, `written_rules` are superseded in size but are steps of the proofs.

## Item 5 of `subtheorems.md`: one small box with one-way moves

Status: a plan. As a theorem it is `missing`. I found no error in the idea. These points have to be settled.

1. **Wrong universal circuit.** The first step says "then use the universal circuit of `CircuitBox.lean`". That circuit has about 3g² + 12gn gates, so the size would be quadratic. The stated size (n + g) log (n + g) needs `SlimBox.slim_universal`.
2. **The test has to say yes for equal pictures.** With the button in both pictures are complete and equal. `Right` says nothing at x = y. So the plan needs an extra equality test, a few gates per bit. It should be named.
3. **The direction counts.** For one-way moves the test reads "from the first picture to the second" and is not symmetric. `Right` can be used without `Undoable`. But pos(x) = pos(y) has to be accepted in both orders.
4. **Two kinds of circuits.** `PlatesOnRods.circuit_box` takes a `CompactMachine.Circuit` that judges one state of all shown parts: switches, two pictures, their copies, flags, latch and button. The universal circuits are `UniversalPuzzle.Gates`. A translation is needed. None exists.
5. **Size.** With about 6B + 4n shown parts and 15B + g + O(n) gates, 37n' + 40g' + 19 gives about 822B plus terms of order n + g, where B = (d+1)2^d. That is the right order. The constant is about five times the 156B of question 3. My estimate, not checked against a written circuit.
6. **The latch rule and the resting switches** can then be taken over by `slides_iff` as it stands.

The progress table counts "Small size from a description of the moves" and "One machine for all puzzles of a size" as 1 and "Reversible and one-way together" as 1. Each is true alone. Small size is proved for reversible puzzles only, and one-way moves are proved only at about 3N² parts. Item 5 is exactly the missing combination.

## Mistakes or stale sentences found

Most serious first.

1. `research/universal/subtheorems.md`, "One small solid box": "**This follows from the files above.** `machine_box` of `PlatesOnRods.lean` turns every list of short rules into a box". `machine_box` has a hypothesis that is false for this list. Use `rules_box` with `lift_same`. Also "`OneLatch.lean` proves a related restriction for its own construction": `slides_iff` is proved for every `Same` box and is most of the missing step. The remaining lemma is given under question 3.
2. Same file, item 5: "use the universal circuit of `CircuitBox.lean`". It has to be the one of `SlimBox.lean`, otherwise the promised size is wrong.
3. Same file, table "What is settled": "The size follows a circuit that checks one move | `UniversalPuzzle.lean` `small_machine`, `CompactMachine.lean`". The circuit of `CompactMachine.lean` checks a position.
4. `index/lean.csv`, SlimBox: "the order of the number of switches cannot be improved". Proved for n = 2m, g = 14m + 6, m a power of two. As a claim for all n and g it is false. There are at most (g + 1)(2n + g)^(2g+1) circuits with at most g gates on 2n bits. Each `Right` circuit gives one reversible puzzle on pictures, and one setting for each is enough by `switches_for_collection` and `merge`. So about (2g + 1) log₂(2n + g) + log₂(g + 1) switches suffice, which is far below n log n when g is small against n. The rest of such a box is huge. My deduction, not written. The same row says the box "needs" about N log N pieces and rules. That is only an upper bound. The header of `SlimBox.lean` has the short form as well ("it proves that this order cannot be improved"), but gives the exact family and says that the bound is about switches only.
5. `subtheorems.md`, table: "the number of switches is exact". True for all reversible puzzles on N positions with one reading for each setting (`least_switches`). Not for the boxes that follow a circuit, and not with free labels (`free_labels`: ⌈log₂ N⌉). The bullet "**Switches.** A machine that plays all puzzles with N positions needs N (N - 1) switches, and half of them if all moves are reversible" also needs "with one reading for each setting". Otherwise it contradicts `free_labels`.
6. `index/lean.csv`, TwoCopy: "Two copies of a rule give a machine with the same solutions". False without the three conditions, above all the third one.
7. `index/lean.csv` CompactMachine, `index/theorems.md` `compact_lean` and the file header leave out the hypothesis `Clean`. Harmless in substance. None of them says that hidden moves are not bounded.
8. `index/known.md`, `solution_graphs`: "`every_puzzle` of TwoCopy.lean". It is in `CompactMachine.lean`.
9. `index/known.md`, `encoding_counts`: "The bound 2^n/n of SwitchCount.lean needs rules on at most three pieces." Lean has 2^n/(3n) for the number of short rules, and 2^n/(n + 2) for the total weight of rules of any length.
10. `index/theorems.md`, `universal_puzzle_lean`: "One box with a switch per pair". In `one_box` it is every ordered pair, N². The box with one switch for each pair is `pair_box`. Its limits line says "It does not exclude idle loops". Correct for these theorems. `NoIdleLoops.lean` has versions that do.
11. `subtheorems.md`: "**Most puzzles are not small.**" Lean has "some set of positions for every n ≥ 1". In the next sentence "puzzles on n switches" means sets of positions of n visible pieces. In the same list "switches" are the switches of a box. Two meanings of one word.
12. Cube numbers in the header of `SlimBox.lean` (3145728 and 23629945) are correct values of the formulas. That the Rubik's Cube is `Simple 144 12135` is not a Lean theorem: `stickers_simple` is about `Fin n`, and `cube_box` uses `Fin 48 × Fin 3`. A renaming of the bits is missing. My remark.
13. "Finite" should be "finite and nonempty" wherever `machine_iff_undoable`, `one_box`, `undoable_simple` or `switches_for_collection` is quoted.
14. `/root/out/station.log` reports failures for SwitchCount, FreeLabels, CircuitBox, SlimBox and others. The cause is the runner, which feeds the files to Lean without the files named in "Prepend". In my run the seven files of this group passed together in that order.

`research/universal/puzzles.md` uses results of this group in four places (main theorem, 37n + 40g + 19 parts, 2^n/(3n) rules, 3N² + 4N - 8 parts for the latch box). The first three agree with Lean. It says correctly that the gates "check the rule for n sliders", so a position. The fourth belongs to another group.
