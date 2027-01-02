# The raw algorithms under all puzzles

**Question.** Is there a finite list of raw algorithms under all puzzles, which only take different physical forms and can be turned into each other?

**Where it stands.** The short answer with links to everything is [raw_algorithms.md](research/universal/raw_algorithms.md). In one sentence: a very short list of parts builds every puzzle when the parts can react to each other, and there is no finite list of finished puzzles to which all others are equal as long as the number of moves matters.

This folder uses the paths of the library. `research/`, `proofs/` and `lab/` go to the same paths in the library. `filing/` holds ready entries for the index, one file per note, and can be deleted once they are filed. `partial/` holds unfinished programs and raw output.

Checked on January 2, 2027: all nine files in `proofs/` are accepted by Lean 4.12.0 without `sorry` and with no axioms beyond propext, Classical.choice and Quot.sound. All eight test programs in `lab/` pass. All written proofs have had one reading only, by their author, unless the table says otherwise.

## Finished results

| Note | Accepted by Lean | Written proofs, not in Lean | Next step |
|---|---|---|---|
| [fair_transformations](research/universal/fair_transformations.md): what "the same puzzle" can mean | `FairMoves.lean`. A puzzle that stays solved is one number under stretched moves. All solvable reversible puzzles are one kind. Two raw parts, a walk and a trap, build every kind. No finite list works when one move answers one move | The readings in between, and the exact counts beyond the computed range | Read the written proofs a second time |
| [layers_of_puzzles](research/universal/layers_of_puzzles.md): parts that look only at earlier parts | `LayeredWheels.lean`. No finite list of layers is enough. Exact part counts for wheels and ratchets | Reversible puzzles need only toggles and latches (read twice, rests on the theorem of Krohn and Rhodes). When layers need a latch. The widest layer of the Rubik's Cube | Put the toggle and latch proof into Lean |
| [kinds_of_moves](research/universal/kinds_of_moves.md): parts that look at each other in circles | `WiredParts.lean`. Exact tests for when a list of parts is enough. One two-sided coin is enough, with 2^d - 1 coins for 2^d positions, and this is the least number | Two neighbours suffice. One lever per passage. Three Alike | Read chapter 5 of the book of Dömösi and Nehaniv |
| [kinds_of_rules](research/universal/kinds_of_rules.md): lists of rules on two-position pieces | `RuleKinds.lean`. Two endless chains of kinds | Building is transitive and keeps three properties | Settle the doubt under "Partial work" below |
| [travellers](research/universal/travellers.md), [earlier work](research/universal/travellers_prior.md): one ring or ball among devices | `Travellers.lean`. The exact law for turnstiles. Endlessly many devices that cannot replace each other. Lanes that do not affect each other never make a switch at a distance | A door without traps, its price, flat boards, and the exchange between one traveller and switches | Order the devices whose lanes affect each other only later |
| [exchange_rates](research/universal/exchange_rates.md), [proofs](research/universal/exchange_rates_proofs.md): one physical family in place of another | `ExchangeRates.lean`. The exact number of buttons for a maze. Which one-way puzzles buttons can play. The exact price of a reset | The law of parts, places and rules. Free dials. Two laws of tilting trays, which Lean takes as given | Read the proofs of the law and of free dials a second time |
| [raw_type_census](research/universal/raw_type_census.md): 128 real puzzles compared by program | `CorridorForm.lean`. The exact test for a corridor in disguise. Wolf, goat and cabbage match three Chinese rings | Rings that snap on need n²/2 moves, rounded up, and have one solution | Enter the missing families, above all disentanglement |
| [solving_methods](research/universal/solving_methods.md): is the list of methods finite | `SolvingMethods.lean`. No list of methods is complete. One method replaces a list. Exact counts for search from one end and from both | No finite list of fast methods unless P = PSPACE. Greedy play, parts, linear algebra, layers and landmarks are one scheme | Open the sources quoted from memory (Schaefer, Bulatov, Zhuk) |
| [kept_features](research/universal/kept_features.md): what no transformation removes | `KeptFeatures.lean`, only steps 1, 2, 3 and 5 of unique factoring | Unique splitting into prime puzzles. Chinese rings are 2^n - 1 switches. The Tower of Hanoi is prime | See below |

## Partial work

Nothing here is established. Each note has its own "Partial work" section with more items.

| Item | State | Next step |
|---|---|---|
| Unique prime parts in Lean | Half done. Steps 4, 6, 7, 8 and existence are missing in `proofs/KeptFeatures.lean`. The full proof is written in the note | Define the token game and show that a position matches its tokens |
| Does a list of rules without the three weak properties build everything? | **In doubt.** The theorem of Gopalan, Kolaitis, Maneva and Papadimitriou (2006) is cited in `index/known.md` as `solution_graphs`. If each copy of a rule must sit on different switches, a fourth property, "each connected part is a median graph", was kept in every case tried (20,000 random lists and one closure with 90 rules). If it is always kept, the theorem fails in this reading. The library's own Lean proofs do not use the theorem | Write out the five-switch gadget of the paper and test it with `faithful` in `lab/rule_kinds.py`. Test on four switches whether two median sets can meet in a set that is not median. Files: `partial/rules/mg.py`, `mg2.py`, `t1.py` to `t6.py` |
| General bound for search from one end | `partial/methods/NeedleSearch.lean` is accepted by Lean. It is more general than the theorem in `SolvingMethods.lean` but uses other definitions | Restate it with the definitions of `SolvingMethods.lean` |
| Six positions on six coins | Open. A random search never came below 16 unmet needs in 27,000 restarts, and an exhaustive search was stopped after ten minutes. Neither proves anything. Seven coins are enough | Run `lab/fewest_coins.cpp` once for each pattern of unused settings. Files: `partial/moves/` |
| Does a counting device with two lanes build the 2-toggle? | Open. A search was written and not evaluated | Run `partial/travellers/two_lane_search.cpp` for small networks |
| Reversible puzzles searched from one end, random players, hidden names | Drafts without proofs, in `solving_methods.md` | Write the exact counts |
| `lab/solving_methods.py` | Never written. Nothing in `solving_methods.md` was checked by program | Compute the best strategy for very small trees and compare with the formulas |
| The three most promising new puzzles of the census, and Three Alike | Pictures in words only. Not designed, printed or judged | Judge a rough picture of each before any design |

## Attempts that failed

- **Ten solving methods, each of which beats the nine others.** Impossible as stated, because linear algebra and independent parts are special cases of layers.
- **Two puzzles that go into each other are the same.** False. They can imitate each other move by move while only one can be lost.
- **Lights Out as the example of linear moves.** Wrong. Its buttons ignore the lights, so it is the simplest kind, plain switches.
- **Nested rules mean deep work.** False under fair transformations. The Chinese rings are a pile of independent switches.

## What is in `partial/`

| Folder | Content |
|---|---|
| `rules/` | Searches for kinds of rules on three switches, and the test of the fourth property. The two `.pkl` files are saved results that `t4.py`, `t6.py` and the `mg` programs read. Run them with `lab/` on the Python path |
| `features/` | Searches for a second splitting into primes, and an early sketch of the proof |
| `census/` | `fam.py` is the only record of the check of the rings that snap on. `holes.txt` is the full search for empty combinations. `stats.py` gives the counts in the note |
| `layers/` | One-off checks behind the table of tilting boards, sliders and two-colour wheels |
| `moves/` | The random search for six coins and its output |
| `travellers/` | Attacks on the theorems about turnstiles and lanes, and the search with two lanes |
| `exchange_rates/` | A search for the largest weight of a one-way puzzle |
| `transformations/` | First counts of fair types and the kinds of two peg boards |
| `methods/` | The Lean file named above |
