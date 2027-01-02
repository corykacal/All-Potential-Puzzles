# HiddenStarts

1. Accepted by Lean 4.12.0. Number of sorry: 0. Axioms: propext, Classical.choice, Quot.sound. About 5 seconds to compile. No imports.

2. Row for `index/lean.csv`:

```
HiddenStarts,greatest wins_iff subset memory every_keeper endless resume_iff foresight cycle_sizes equal_sizes onto whole_fibers home_smallest home_iff silent_star silent_resume second_press three_states cups_iff,"A player who sees only readings wins from a set of hidden states exactly if the set lies in the greatest winning family and has to remember only the possible states; if play may start at any reading this means one command per request for all states with the reading; for commands that never merge states whole fibers go onto whole fibers and silent moves do not help; four states are least for a delayed failure when requests fix the next reading",,B limit
```

3. Changed entry for `index/theorems.md` (status unchanged, because Theorems 3 and 4 have no Lean proof):

```
### hidden_games
- status: draft
- where: research/universal/hidden_start_games.md; proofs/HiddenStarts.lean `wins_iff` `memory` `resume_iff` `onto` `home_iff` `silent_star` `second_press` `three_states`
- says: The winning sets of hidden poses form one greatest family, and the player has to remember only the set of possible poses. If play may start at any reading, winning means that one command per request works in all poses with the reading. For reversible commands the same holds for a start at home if all readings have equally many poses. Exact hidden reset is EXPTIME-complete even when commands commute, are reversible and work from everywhere.
- limits: Finite mechanisms. Lean covers Theorems 1 and 2, silent moves, Cups, Second Press and the bound of four states. The complexity results (Theorems 3 and 4) have a written proof only. A single known start does not reduce to whole fibers. The note has the full table of cases. The polynomial-space argument for reaching a state without readings of success is published (`adaptive_synchronizing` in known.md).
- for: B limit
- needs: knowledge_sets
```

4. Sentences to change in `research/universal/hidden_start_games.md`:

* Replace "**Status: PROVED** (written proofs, no Lean) for the finite model below." by "**Status: PROVED** for the finite model below. Theorems 1 and 2, the remark on silent moves, both puzzles of section 5 and the bound of four states are checked by Lean in [HiddenStarts.lean](../../proofs/HiddenStarts.lean). Theorems 3 and 4 have written proofs only."
* In Theorem 1 replace "A prescription wins from `B` iff `B ∈ W`." by "For a nonempty `B` inside one fiber, some prescription wins from `B` iff `B ∈ W`."
* In "Silent moves" replace "For partial injections and deterministic `R`, Theorem 2(a) is unchanged." by "For partial injections and any `R`, Theorem 2(a) is unchanged."
* After the proof of Theorem 2 add "Parts (b), (c) and the remark on silent moves need only that no command takes two states of one fiber to the same result. Commands may have several results, and may merge states of different fibers."
* After the proof that four states are minimal add "The proof gives more: with deterministic `R`, no delayed failure occurs if every fiber except home has at most one state (`single_elsewhere`). A deterministic `R` is needed. Let 0 and 1 be green, 2 blue, and let every next reading be allowed. Knob `c` moves 0 to 2 and 1 to 0, knob `d` moves 0 to 1. Each known green start wins, `c` is safe for both, but the unknown green start loses (`free_reading`)."
* Replace "Theorems 3(e), 3(f) and the silent-move remark were not machine checked." by "Theorems 3(e) and 3(f) were not machine checked."

In `research/open_questions.md`, the row "Departure and hidden starts, second reading" can say that Theorems 1 and 2 of the note on hidden starts are checked by Lean.

5. Errors and gaps found:

* No false theorem in the covered part. The wording of Theorem 1 leaves out that `B` is nonempty and inside one fiber, and says "a prescription" for "some prescription".
* The old index entry said that winning from a pose set reduces to whole fibers for reversible commands. This is false without equal sizes: in `remembering` all commands are partial injections and home wins, but (★) fails. The entry above is corrected.
* Two hypotheses are stronger than needed: a deterministic `R` for silent moves, and injectivity across fibers in Theorem 2 (b) and (c).
