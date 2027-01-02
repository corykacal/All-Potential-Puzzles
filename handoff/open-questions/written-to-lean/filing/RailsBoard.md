# Filing: RailsBoard

Accepted by Lean 4.12.0. Number of sorry: 0. Axioms: propext, Classical.choice, Quot.sound. About 40 seconds to compile. Imports: PairGates, StepGraphs.

File: `proofs/RailsBoard.lean`, 0 warnings. It covers Theorem 1 and Theorem 2 of the note. The corollary (rulers cut into short bars, 26n) is not covered.

## Row for index/lean.csv

```csv
RailsBoard,rails_board crossings one_table reading reading_sharp rails_law bars_times_places law_numbered three_bars_every,"Two rulers with 3n-1 and 4n-1 places and a latch with three are any simple graph on n states and no two moves can be exchanged; every family of bars that does this by a change of contacts has bars times places at least 0.4n for n from 4000 on, with an exact inequality from n=6 on",PairGates StepGraphs,M bound
```

## New entry for index/theorems.md, before `bars_without_names`

```markdown
### rails_board
- status: lean
- where: proofs/RailsBoard.lean `rails_board` `crossings` `one_table` `reading_sharp`; research/bars/on_rails.md
- says: Two rulers with 3n-1 and 4n-1 places and a latch with three are any simple graph on n states by a change of one contact table. No two moves can be exchanged, every station is a tree of poses, every corridor is a single pose between one pose of each of its two stations, and a play can enter exactly the states of a list in this order if and only if the list is a walk.
- limits: Loops and a third parallel move need an extra state. Two parallel moves need both arcs and are covered by `reading_sharp`. Shapes are not treated.
- for: M bound
```

## Changed entry for index/theorems.md

```markdown
### bars_without_names
- status: written
- where: research/bars/on_rails.md; proofs/RailsBoard.lean `rails_law` `bars_times_places`
- says: Without assuming how states are read the same product is at least 0.4n for large n when no two moves commute, and 26n suffices.
- limits: Lean proves the lower bound, as an exact inequality for n at least 6 and as 0.4n for n at least 4000. That 26n suffices for every number of bars from 3 to 6n-1 is proved on paper only. Machines in which two moves can be exchanged are not covered.
- for: M bound
- needs: rails_board
```

If an entry should have one status, split off the sufficient size 26n. The lower bound alone is `lean`.

## Sentences to change in research/bars/on_rails.md

1. Replace "**Theorem 1.** This machine runs on rails" by "**Theorem 1** (`rails_board`). This machine runs on rails".
2. Replace "**Theorem 2.** Let $n\ge6$." by "**Theorem 2** (`rails_law`). Let $n\ge6$."
3. Replace "For $n\ge4000$ it is true." by "For $n\ge4000$ it is true (`bars_times_places`)."
4. At the end of Reproduce add "[RailsBoard.lean](../../proofs/RailsBoard.lean) proves Theorems 1 and 2 in Lean. Theorem 2 stands there without logarithms, as $9^M\le2^{N(N-1)\ell^2/2}\,n!\,8^{2n-9+M}$ with $M=n(n-1)/2-3(n-3)$, which is the first inequality above. Lean starts from stations and corridors that are connected and simply connected, with one slide at each end of a corridor. That a machine on rails with the homotopy type of $G$ has this form, the second inequality and the corollary are proved here in words only."

`research/families.csv`: in the rows `rails_board` and `rails_law` the field `proof` becomes `lean`. In `rails_law` add to the limit "26n is on paper".

## Errors or gaps in the note

None. Three remarks.

* The proof of Theorem 2 does not need to know which slides are contracted exactly. It is enough that the poses have at most as many independent loops as the puzzle.
* In the example board of the note (three towns) Lean's contact table gives the same squares as the printed one, and 102 legal poses.
* The number 4000 holds even with the rough estimate $n!\le n^n$ and with the number of binary digits of $n$ instead of its logarithm.
