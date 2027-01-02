# Puzzles with hidden parts

Trick boxes, hidden mazes, and puzzles solved by feel, sound or tilt. What can a player do who cannot see everything?

**The main finding: hiding costs only time, unless the puzzle has a trap.** A trap is a push that leads from a state that can still be solved to one that can't. A reversible puzzle has none. If there is no trap and the goal can be seen, the hidden puzzle can surely be won exactly when every possible start can be solved in the open. One fixed list of pushes does it. One covered box of sliding solids can hide every such puzzle with N positions, and one-way puzzles too.

Status words: **Lean-accepted** passes Lean 4.12.0 without `sorry` and with the standard axioms only. **Written** is a full proof with no second reading. **Draft** is a sketch or plan. **Computed** is a finite search. **Unchecked** has not been verified. No result here has had a second reading, and the search for earlier work was short. Where nothing was found, that means no earlier result found.

To check a Lean file, join it with the files named in its header, for example `cat proofs/HiddenDefs.lean proofs/Windows.lean > x.lean` and then `lean x.lean`. `HiddenBox.lean` needs `HiddenDefs`, `PlatesOnRods` and `OneLatch` in front, in this order, and takes about 40 seconds.

## Finished

| Item | Status | What it says |
|---|---|---|
| [PriceOfHiding.lean](proofs/PriceOfHiding.lean) | Lean-accepted | The main finding above. If n unsolved states are each at most D pushes from the goal, one list of min 1 D + ... + min n D pushes serves all of them. Trees have a matching kind of lower bound |
| [LearnLayout.lean](proofs/LearnLayout.lean) | Lean-accepted | If blocked pushes are felt, one list of polynomial length works out every reversible box with at most N states. If they are silent, a fixed list can need 2^n pushes for 8n + 8 states. So feeling a block is what makes a closed box easy to learn |
| [BlindLists.lean](proofs/BlindLists.lean) | Lean-accepted | When one list ends at the goal without seeing or feeling anything. If every state can be reached from every other and the number of states is prime, one stop anywhere is enough |
| [HiddenBox.lean](proofs/HiddenBox.lean) | Lean-accepted | One box with covered switches hides every set of rules on N positions, if nothing jams. Also what leaks when inner plates can be touched |
| [FairBoxes.lean](proofs/FairBoxes.lean), [note](research/observation/fair_boxes.md) | Lean-accepted. Parts marked in the note are written | How to keep a trick box fair when it has traps: an exact test, warnings, windows, and boxes whose finds are never lost |
| [ShakenBox.lean](proofs/ShakenBox.lean) | Lean-accepted | When careful play wins although loose parts shift by themselves, and how long aimless fiddling takes to open a box |
| [WallsByTouch.lean](proofs/WallsByTouch.lean) | Lean-accepted | A maze with E passages, N rooms and invisible walls costs at most E + N - 3 pushes for three rooms or more, and some mazes need that many |
| [Windows.lean](proofs/Windows.lean) | Lean-accepted | What can ever be found out about a reversible box, and when a player can stop in a goal that cannot be seen |
| [hidden_box.py](lab/hidden_box.py) | Tests pass | Tells whether a small trick box is fair, and where to put a window if it is not |
| [shaken_box.py](lab/shaken_box.py), [learn_layout.py](lab/learn_layout.py) | Tests pass | Fiddling times, and learning a box by pushing |
| [trap_free_list.py](lab/trap_free_list.py) | Runs and agrees | Checks the list bound for up to 10 states and on 20,000 random puzzles |

## Partial work

| Item | Status | Next step |
|---|---|---|
| A trap can always be hidden unfairly | Draft, not in Lean. Idea: let hidden labels say which push makes which move. Lead the player along a shortest way to the trap by labelling each first push as the next step | Prove it in Lean. With `one_list` it gives: a puzzle can be hidden in every way and stay winnable exactly when no trap can be reached |
| [A box that may be touched](partial/hidden_parts/onebox/HiddenBoxOpen.lean) | Does not pass Lean. Three theorems fail: `covered_full`, `open_same`, `open_copies`. `open_parts` and `openBox_same` rest on `open_same` | Repair `open_same` first. Then a solid box of 3 N^2 + 6 N + 2 parts hides the rules with only the switches covered |
| [Unseen tilt mazes](research/tilt/unseen_maze.md), [program](lab/unseen_maze.py) | Computed tables and a draft proof. For 2 by n mazes one list for all of them has length of order n log n | Write the proof in full and check it in Lean |
| The list for all 3 by 3 and 2 by 5 mazes | Stopped search. The raw output is in [partial/hidden_parts/tilt](partial/hidden_parts/tilt/) | Lower bounds only. Check in `uni.cpp` and `uni2.cpp` which board each line belongs to before using them |
| Sealed tilt toys and smallest tilt traps | Computed, unchecked. Lists in the same folder (`toy*.txt`, `trap*.txt`, `t3*.txt`) | Check the best mazes with a second program |
| [Finding your position](research/observation/finding_the_position.md), [program](lab/find_position.py) | Draft. The claimed worst case is N(N-1)/2 also for reversible boxes. The program runs and has no test | Prove the lower bound in Lean |
| [Price of hiding, part B](research/observation/price_of_hiding.md) | Draft table of how hard it is to decide whether a hidden puzzle can be won | Write out the reductions one at a time. The row for boxes with a latch is open |
| [Turning puzzles seen through windows](research/observation/windows_on_turns.md), [program](lab/windows_on_turns.py) | Results 2 to 7 draft. Small tables computed. For a closed 3 by 3 by 3 turning cube the program finds that an edge window leaves 44,089,920 states open and a corner window 490,497,638,400, so one window is not enough, and it gives a list of turns that serves one window of each kind. The program has no test, and its modes `cube2` and `cube3` take longer than 75 seconds | Prove the law for places and orbits |
| [Walls by touch](research/observation/walls_by_touch.md), [program](lab/walls_by_touch.cpp) | Exact values for small boards computed. Complete graphs, ladders and plane maps draft | Write the ladder proof, which gives 4n - 3 for 2 by n |
| [Blind lists](research/observation/blind_lists.md), [program](lab/blind_lists.py) | Growth of the longest list and hardness are draft. Four of five tests pass. `test_hardness_box` did not finish in 100 seconds, so the hardness example is unchecked | Make that test smaller |
| [Loose parts](research/observation/loose_hidden_parts.md) | Hardness, fair drift and tilting are draft | Write the tilting criterion |
| [Learning a layout](research/observation/learning_the_layout.md), [one box](research/universal/hidden_universal_box.md) | Working notes that still have to become proper notes | Rewrite them from the headers of the Lean files |
| [Published work](research/observation/hidden_puzzles_prior.md) | Unchecked first pass over eight questions | Read the sources. Most important: Rystsov 1997, and Ron and Rubinfeld 1997 |
| Other search programs and raw output | Unchecked, in [partial/hidden_parts](partial/hidden_parts/). Kept as they were written, without comments or tests | Use only as a start |

## Failed attempts

- **A lower bound of N^2/8 for blind lists from one turn, one swap and one far merge.** Wrong: this family only grows linearly. A family of Szykula and Vorel (arXiv 1604.02879) is reported to need (N^2 - 3)/2 pushes for N = 4m + 1.
- **Judging a trick box by pairs of states.** `FairBoxes.all_or_nothing` shows that all starts together can be lost although every smaller group is safe.
- **Keeping the player from touching the switches only.** In the box of `OneLatch.lean` both rows of inner plates give switches away (`right_tells`, `left_tells`). They have to be covered too, or the rods have to change.

## Filing

Rows for the index are in [filing/hidden_parts.md](filing/hidden_parts.md) and [filing/fair_boxes.md](filing/fair_boxes.md). Programs and notes lie at the paths they should have in the repository.
