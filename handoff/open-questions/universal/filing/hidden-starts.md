# Filing sheet: second reading of hidden_start_games

State: complete for the files named here. Files: `research/universal/hidden_start_games_review.md`, `research/universal/hidden_starts_limits.md`, `proofs/HiddenStarts.lean`, `lab/hidden_starts.py`.

## index/theorems.md

Replace the entry `hidden_games` by:

```
### hidden_games
- status: reviewed
- where: research/universal/hidden_start_games.md; research/universal/hidden_start_games_review.md
- says: The winning sets of hidden poses form one greatest family. If play may start at any reading, one test per reading and request decides, and the same test decides for play from home when commands never join two poses and all fibers are equally large. Otherwise play from home is EXPTIME-complete. Exact hidden reset is EXPTIME-complete even when commands commute, are reversible and work from every pose with their reading.
- limits: Finite mechanisms. The note has the full table of cases. The family and the hardness of safety games without reset are published (`knowledge_sets`, `hidden_safety`).
- for: B limit
- needs: knowledge_sets hidden_starts_lean
```

Add after it:

```
### hidden_starts_lean
- status: lean
- where: proofs/HiddenStarts.lean; research/universal/hidden_start_games_review.md
- says: One strategy wins from a set of hidden states exactly when the set lies in the greatest closed family, and then a rule that looks only at the possible states wins. If requests name the next reading, the player can win with closed eyes. A machine has the same winning strategies as the puzzle and teaches the same as soon as every motion is a move and every move can be made from every pose that shows its start. Every program with registers and two players is such a puzzle, with plain winning or with exact return of all hidden states by commands that only flip bits.
- limits: Logic only. No solids, no complexity classes and no count of the size of the constructions.
- for: B limit

### hidden_starts_limits
- status: written
- where: research/universal/hidden_starts_limits.md
- says: For a hidden start with prescribed readings, two commands that never join states already give an EXPTIME-complete question and one command an easy one. With a request for home everywhere and one command that always obeys it, the step is from two commands to three. The time for ways home of k moves needs an exponent of at least about k/8. If every reading must find each hidden state where it was, the question is NP-complete.
- limits: Commands with at most one result. Small cases checked by lab/hidden_starts.py.
- for: B limit
- needs: hidden_games
```

## index/lean.csv

```
HiddenStarts,solve memory know_exact eyes_closed resume home_star onto_fiber few_sets same_strategies same_knowledge token_game exact_return four_needed,"Play from a hidden start: some strategy wins exactly when the start set lies in the greatest closed family; with prescribed readings the player needs no eyes; one command per reading and request decides play from any reading and play from home with equal fibers; a machine whose moves lift from every pose has the same strategies and teaches the same; programs with registers and two players become such puzzles, also with exact return by bit flips",,B limit
```

## index/known.md

Add after `knowledge_sets`:

```
### hidden_safety
- cite: Berwanger, Doyen, On the power of imperfect information, FSTTCS 2008, https://lsv.ens-paris-saclay.fr/~doyen/papers/On_the_Power_of_Imperfect_Information.pdf
- says: Solving safety games with imperfect information is EXPTIME-complete (Corollary 8). Winning may need exponentially much memory (Corollary 7).
- read: theorems
- gives: The complexity of endless play from a hidden start, the kind of game in `hidden_games`. Hardness with a reset, with commands that never join states and with few commands is not in it.
- for: B limit
- where: research/universal/hidden_start_games_review.md

### pebble_time
- cite: Adachi, Iwata, Kasai, Some combinatorial game problems require Omega(n^k) time, J. ACM 1984, quoted as Theorem 10 in Berkholz, https://arxiv.org/abs/1204.0775
- says: The winner of the Kasai-Adachi-Iwata game with k pebbles cannot be found in time n^((k-1)/4 - e) for any e > 0.
- read: the statement in Berkholz
- gives: The pattern of the time bound in `hidden_starts_limits`, from the time hierarchy theorem.
- for: B limit bound
- where: research/universal/hidden_starts_limits.md
```

In `knowledge_sets`, old: `says: Games with partial observation reduce to games on sets of possible states and are EXPTIME-complete.` New: `says: Games with partial observation reduce to games on sets of possible states (Theorem 3.4), and reachability is EXPTIME-hard (Theorem 5.2). For safety games see hidden_safety.`

In `adaptive_synchronizing`, old: `gives: The polynomial-space argument used in `hidden_games` for commands that can jam.` New: `gives: The size bound behind the polynomial-space argument in `hidden_games` for commands that can jam.`

## index/dead_ends.md

```
### lift_from_some_pose
- tried: Show that a machine keeps hidden information by lifting every move from some pose, and by checking that each known pose can be played.
- why: Two cups with one bead pass both tests, and no strategy works for an unknown pose (`some_pose_is_not_enough` in HiddenStarts.lean).
- where: research/universal/hidden_start_games_review.md
- instead: Lift every move from every pose that shows its start. Then `same_strategies` applies.
- for: B
```

## index/plain_words.md

In the line `hidden, secret, blind, unseen, feel`, add `hidden_starts_lean hidden_starts_limits hidden_safety lift_from_some_pose` after `hidden_games`.

## research/README.md

Row "When does one command work from every hidden pose?": add `[second reading](universal/hidden_start_games_review.md)` and `[few commands and long ways home](universal/hidden_starts_limits.md)`.

## research/open_questions.md

In the row "Departure and hidden starts, second reading", hidden starts are finished. Keep the other three notes. New first and second cell:

`[Departure and hidden starts, second reading](universal/tracking_fibers.md) | The note on hidden starts has passed its second reading (entry hidden_games). The notes on [tracking fibers](universal/tracking_fibers.md), [exact travel](universal/exact_travel.md) and [limits of departure](universal/departure_limits.md) contain written arguments that only their authors have checked.`

Add to the row "Hidden information with loose parts", third cell: `In logic the goal is the condition Shows in HiddenStarts.lean: every move must lift from every pose, not from some pose.`

Add a row:

`| [Few commands with exact reset](universal/hidden_starts_limits.md) | Two or three commands decide between easy and EXPTIME-complete for plain play from a hidden start. Exact hidden reset is treated only with many commands. | (B limit) Find the fewest commands for which exact hidden reset stays EXPTIME-complete. First write the checks of Theorem 4 as chains of choices between two flips. Then read hidden_starts_limits.md a second time. |`

## Corrections to research/universal/hidden_start_games.md

1. Old: `**Status: PROVED** (written proofs, no Lean) for the finite model below.` New: `**Status: PROVED** for the finite model below. A [second reading](hidden_start_games_review.md) found every theorem correct after small repairs, which are included here. Theorems 1 and 2 and the constructions for row b and Theorem 4 are in [Lean](../../proofs/HiddenStarts.lean).`
2. Old: `A prescription wins from `B` iff `B ∈ W`.` New: `For a nonempty set `B` inside one fiber, some prescription wins from `B` iff `B ∈ W`.`
3. After `A *partial injection* is a partial function that is one-to-one on its whole domain in `Q`.` add: `Theorem 2, row d and Theorem 4 need less: two states with the same reading never have a common result.`
4. In Theorem 2(c), old: `` `R` deterministic and strongly connected.* A win requires `` New: `` `R` deterministic, every reading reachable from home.* A win requires ``
5. Old: ``Home requests `w_a`, which copies the tokens.`` New: ``Home requests `w_a`, which copies the tokens, or `h`, for which the reset fixes every token.``
6. Old: ``With exactly one command per visible move the test is polynomial: propagate `π` from `h` and compare at each reading.`` New: ``With exactly one command per visible move the test is polynomial: for each start state search all states to which the keeper can lead it, and fail at a blocked command or at home in another state. If commands are one-to-one on fibers, it is enough to propagate `π` from `h` and compare at each reading.``
7. Old: ``Run `python3 -B` in this directory (under a minute in total).`` New: ``Run `python3 -B` in `lab/unified/` (under a minute in total).``
8. Old: `The polynomial-space argument in row e is that of` New: `The size bound in the polynomial-space argument of row e is that of`
9. In section 7 add: `* Berwanger and Doyen, [On the power of imperfect information](https://lsv.ens-paris-saclay.fr/~doyen/papers/On_the_Power_of_Imperfect_Information.pdf), Corollary 8: safety games with imperfect information are EXPTIME-complete. The games here are safety games, so this covers row e'' and row b without the reset.`
10. In section 8, old: ``* Whether row d needs exponential dependence on `k`, and the complexity for a fixed number of commands, are open here.`` and the line after it that begins `* Requiring the same hidden state on every revisit`. New: `* [Few commands, long ways home, and the same state at every return](hidden_starts_limits.md) answers how row d depends on `k`, what happens with two or three commands, and what it costs to find the same hidden state at every revisit to every reading.`
