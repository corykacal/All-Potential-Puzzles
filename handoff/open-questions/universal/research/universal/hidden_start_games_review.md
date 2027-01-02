# Second reading of "One prescription for a player who sees only the reading"

The note is [hidden_start_games.md](hidden_start_games.md), entry `hidden_games`. **Every theorem in it is correct after the small repairs below.** No theorem of the note is wrong, and no counterexample was found. One sentence of the index entry is wrong as it stands and is replaced in section 4. The entry deserves the status `reviewed`. Its logical core is now in [HiddenStarts.lean](../../proofs/HiddenStarts.lean).

Each statement was derived again from the definitions in section 1 of the note. Theorem 1 came first, because every other statement uses it. Names and letters are those of the note.

## 1. Verdicts

| Statement | Verdict | Lean |
|---|---|---|
| Theorem 1, greatest family and memory of one set | Correct after repair 1 | `solve`, `memory`, `know_exact` |
| Nothing is learned when `R` is deterministic | Correct | `nothing_learned`, `eyes_closed` |
| Theorem 2(a), play from any reading | Correct | `resume`, `star_rule`, `foresight` |
| Theorem 2(b), fibers are mapped onto fibers | Correct after repair 2 | `equal_fibers`, `onto_fiber`, `stays_whole` |
| Theorem 2(c), play from home | Correct, and a weaker hypothesis is enough (repair 3) | `home_star`, `home_smallest` |
| Silent moves | Correct | `silent_useless` |
| Theorem 3, row a | Correct | follows from `resume` |
| Row b | Correct after repair 4 | the construction, `token_game` |
| Row c | Correct | no |
| Row d | Correct | the main step, `few_sets` |
| Rows e, e', e'' and f | Correct | no |
| Theorem 4, exact hidden reset | Correct after repairs 2 and 5 | the construction, `exact_return` |
| Cups, Second Press | Correct | `cups_part`, `cups_all`, `second_press` |
| Four states are minimal | Correct, and the hypothesis on `R` is needed (section 3) | `four_needed`, `three_with_choice` |
| Prior work | The sources say what the note says. One important source is missing (repair 6) | |

Lean has no complexity classes here. It proves that the constructions for row b and Theorem 4 turn a program with registers and two players into a puzzle that the player wins exactly when the program can go on forever. That this question about programs is EXPTIME-complete is a published theorem on alternating machines with polynomial space.

## 2. Repairs

1. **Theorem 1, wording.** Read: "For a nonempty set `B` inside one fiber, *some* prescription wins from `B` if and only if `B ∈ W`." The note says "a prescription wins", which could mean every one. One rule that looks only at the current set and the request wins from all members of `W` at once.
2. **What "partial injection" has to mean.** Theorem 2(b,c), row d and Theorem 4 need only this: two states *with the same reading* never have a common result. The commands of Theorem 4 are of this kind and need not be one-to-one on all of `Q`, because two fibers may be sent onto the same fiber. So they are not partial injections in the sense of section 1. The proofs use injectivity on one fiber at a time and stay valid word for word. Commands with several results are allowed too.
3. **Theorem 2(c).** It is enough that every reading can be reached from home. The way back is not used. Proof: a winning set can be carried along any path of requests without getting smaller. With equal fibers it arrives as a whole fiber, so one command is safe on the whole fiber for each request there.
4. **Row b.** The row says that the one-command reset is requested at every reading, but the construction gives home the single request `w_a`. Add the request `h` at home and let the reset command fix every token of `F_h`. Nothing else changes.
5. **Section 4, last paragraph.** "With exactly one command per visible move the test is polynomial: propagate `π` from `h` and compare at each reading." The conclusion is right for all commands. The method is right only when commands are one-to-one on fibers. Counterexample to the method: `F_h = {0}`, one more fiber `{1,2}`, two requests at home that lead to `1` and to `2`, and one way back from both. The player always returns, but `π` takes two values at the second reading. Use this test in general: for each start state search all states that the keeper can lead it to, and fail if it meets a blocked command or stands at home in another state.
6. **Prior work.** Add Berwanger and Doyen, *On the power of imperfect information* (2008), Corollary 8: solving **safety** games with imperfect information is EXPTIME-complete. The note quotes the theorem for reachability, while its own games are safety games. So EXPTIME-completeness of row e'' and of row b without the reset is an instance of published theory. What rows b and c add is that hardness survives a reset and commands that never join states.
7. **Row e, credit.** Larsen, Laursen and Srba use that all sets of a position together never have more members than the start. The note uses the same inequality at each split and then recurses. Their form also works here and is shorter: guess one long path of whole positions.
8. **Section 6, place.** The three programs are in `lab/unified/`, not beside the note.

## 3. Attempts to break the statements

* **Nondeterministic reference and minimality.** "Four states are minimal" fails without the hypothesis that `R` is deterministic. Let `0` and `1` be home and `2` a dead end with another reading, and allow both readings always. Command 0 fixes state `0`, command 1 fixes state `1`, and command 2 sends `0` to `2` and fixes `1`. All are partial injections. Each home state wins when known, command 2 is safe first for both, and no prescription wins for an unknown home state. So three states are enough there.
* **The collapse.** Winning from one known state does not imply (★). In Second Press the start `G1` wins and (★) fails. So the collapse holds for whole fibers only, and with unequal fibers it fails for home as well, as the note's memory example shows.
* **Row f.** Could a silent word gain something by merging twice, or by using the last command early? Merging twice restarts the simulated machine. The last command is blocked on the full fiber because of one rejecting head token.
* **Theorem 4.** Could the player mark one transition and make another, or clear two bits at once? A second mark stays in the register and the check at `w` cannot remove it. A wrong symbol leaves two bits in one cell, and a check may flip one bit per cell. Lean confirms the whole argument for any number of registers and values. Its checks treat the head like the other registers, which changes the number of steps by a constant.

## 4. Index entry

The sentence "for reversible commands winning from a pose set reduces to whole fibers" is false for a single known pose, and row c of the note shows that play from home is EXPTIME-complete for such commands. It should say: if play may start at any reading, or if all fibers are equally large, one test for each reading and request decides. The full replacement is in the filing sheet `hidden-starts.md` that came with this review.

## 5. How it was checked

* All proofs were worked out by hand. The statements with a name in the last column of the table are accepted by Lean 4.12 with the standard axioms only.
* The three programs in `lab/unified/` were run again. Every count printed in section 6 of the note was reproduced.
* [hidden_starts.py](../../lab/hidden_starts.py) has a separate solver. It covers what the note had not tested by machine: row e with a nondeterministic reference (4,000 random games), row f (300 small machines), silent moves (11,163 requests), row d with ways home of up to three requests (1,500 games), Theorem 2(c) when readings can only be reached from home (3,013 games), and Theorem 4 for 400 random programs with up to three registers. No disagreement was found. Random games of this size say nothing about large ones.
* Abstracts and theorem statements of the cited papers were compared with the note: Chatterjee, Doyen, Henzinger and Raskin (Theorem 3.4 and Theorem 5.2), Rintanen (Theorems 12 to 17), Bonet (section 5), Martyugin (abstract, which includes the case of two letters), Birget, Margolis, Meakin and Weil (abstract), and Larsen, Laursen and Srba (Theorem 4). Their proofs were not read again.
* Not checked: the comparisons with `hidden_control.md` and with alternating simulation in the note. They are remarks and no proof uses them.

## 6. What the universal theorem can use

Step B of [the map](../../INDEX.md) asks a mechanism to keep what the player can work out. In logic the condition is this. Every motion of the mechanism must be a move of the puzzle, and every move must be possible from **every** pose that shows its start. Then both have the same winning strategies, and after every past the player knows the same (`same_strategies`, `same_knowledge`). It is not enough that every move works from *some* pose and that each known pose can be played (`some_pose_is_not_enough`). A proof that loose parts keep hidden information has to establish the word "every".

Points that the note lists as open, the dependence on `k` in row d and the number of commands, are answered in [hidden_starts_limits.md](hidden_starts_limits.md), together with the same state at every return to every reading. Those proofs are written and have no second reading.
