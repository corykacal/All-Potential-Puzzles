# Filing: AssemblyBudget

1. Accepted by Lean 4.12.0. Number of sorry: 0. Axioms: propext, Classical.choice, Quot.sound. About 6 seconds to compile, no warnings. Imports: StepGraphs.

2. Row for `index/lean.csv`

```csv
AssemblyBudget,exchange_iff five_not_enough six_enough three_enough two_not_enough loop_stays score_same sweeps_legal sweeps_exchange square_is_exchange,"Eight two-sided plaques on two rows and four columns can be turned with three free seats and not with two, but the left-to-right script can be changed into the right-to-left one by exchanges and detours exactly if six seats may be free; on m rows m+1 free seats are enough for both sweeps and 2m+2 to change one into the other",StepGraphs,M word example
```

3. Entry for `index/theorems.md`

There is no entry for this claim. `index/theorems.md` lists theorems that serve the universal theorem, so the row in `index/lean.csv` may be enough. If an entry is wanted, put it under "Lengths and examples":

```markdown
### sweeps_apart
- status: lean
- where: proofs/AssemblyBudget.lean `exchange_iff` `three_enough` `two_not_enough` `loop_stays` `sweeps_legal` `sweeps_exchange`; research/puzzles/assembly_budget.md
- says: Eight two-sided plaques lie on two rows and four columns, and seated neighbors must show the same face. Three free seats are necessary and sufficient to turn all plaques from light to dark. The script from left to right deforms into the one from right to left exactly if six seats may be free at the same time. With five the closed play made of both has infinitely many different repetitions. On m rows both sweeps need at most m+1 free seats, and 2m+2 are enough to deform one into the other.
- limits: Scripts and exchanges only. The shape of the plaques, continuous motions, the lower bound 2m+2 for long panels, boards with missing seats and several panels together are not in Lean.
- for: M word example
```

Row `assembly_budget` of `research/families.csv`: the field `proof` becomes `lean`. The row speaks of "declared unseated criterion and commuting operations", and this is the model in Lean. `assembly_census` and `assembly_loops` keep their status.

4. Sentences of `research/puzzles/assembly_budget.md` to change

* The note has no line about Lean. At the end of its second paragraph, after "Several panels can carry overlapping lifetimes on one shared allowance.", add "Lean checks the statements about the intact board, for scripts and their exchanges ([AssemblyBudget.lean](../../proofs/AssemblyBudget.lean), `exchange_iff`, `three_enough`, `two_not_enough`, `loop_stays`). The smaller boards, the motion of rigid plaques and the long panels below are proved or computed here without Lean, except for the upper bounds on long panels (`sweeps_legal`, `sweeps_exchange`)."
* In "Long rectangular panels", after "The two-ended order argument therefore gives all three upper bounds." add "Lean checks the bounds $m+1$ and $2m+2$, and they hold for every number of columns."

5. Errors or gaps in the note

None in the parts that Lean covers. Two remarks.

* The connection of the two-ended orders has a shorter form, which Lean uses. Turn the interval of remaining seats around by induction on its length: place the lower end, turn the rest, exchange the two ends, turn the rest back, and turn the interval without its upper end. So exchanges are needed only between the two ends of an interval. At that moment the free seats lie in two windows of $m+1$ seats in the numbering by columns, which gives $2m+2$ at once.
* "Replace each number $i$ by $9-i$ for the opposing sweep" gives a script whose first three lifts are 8, 7, 6. Lean uses exactly this script.
