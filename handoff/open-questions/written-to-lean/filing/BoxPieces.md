# Filing: BoxPieces

Accepted by Lean 4.12.0. Number of sorry: 0. Axioms: propext, Classical.choice, Quot.sound. About 20 seconds to compile. Imports: PairGates.

File: `proofs/BoxPieces.lean`, 0 warnings.

## Row for index/lean.csv

```csv
BoxPieces,box_pieces apart_bound pieces_unique box_pieces_better never_reached one_bar_limited two_places three_places free_pieces largest_two largest_three largest_one_bar largest_four_two four_places_bound four_places_many reach_mul,"A box cuts a region of a pair machine with n bars of at most k places into at most ceil(k/2)(k-1)^(n-1) pieces; the largest number is 1 for two places, 2^n for three places, ceil(k/2) for one bar and 5 for two bars with four places; with four places 4a bars can give 28^a pieces",PairGates,M bound
```

## Changed entry for index/theorems.md

```markdown
### box_pieces
- status: lean
- where: research/bars/long_plays.md; proofs/BoxPieces.lean `box_pieces`, `box_pieces_better`, `two_places`, `three_places`, `free_pieces`, `largest_three`, `largest_one_bar`, `largest_four_two`, `one_bar_limited`, `four_places_many`, `four_places_bound`; lab/test_long_plays.py
- says: A connected region of a machine with n bars of at most k places and rules on pairs, cut by a box, falls into at most ceil(k/2)(k-1)^(n-1) pieces for k at least 2. For two places it stays connected and for three places 2^n is the largest number. For one bar the largest number is ceil(k/2), for two bars with four places it is 5. If the box limits only one bar there are at most floor(2k/3)(k-1)^(n-1) pieces. The free machine cut to its even places has exactly ceil(k/2)^n.
- limits: For four or more places (k-1)^n is never reached, and the largest number is known only in the cases named. For four places it is at least 12 for three bars and 28 for four bars, at least 28^a for 4a bars, and at most 5*3^(n-2) for n bars. So it is not ceil(k/2)^n.
- for: M bound
- needs: 
```

If the style wants no empty `needs`, leave that line out, as the old entry does.

## Sentences to change in research/bars/long_plays.md

1. Replace the statement
   "**Theorem 5.** Cut a region of a machine with $k$ places per bar by a box that excludes at least one place. It falls into at most $(k-1)^n$ pieces. For $k=2$ this is one piece. For $k=3$ the number $2^n$ is reached by the free machine with every bar kept off its middle place."
   by
   "**Theorem 5 (Lean, `box_pieces_better`, `two_places`, `largest_three`, `largest_four_two`).** Cut a region of a machine with $n\ge1$ bars and $k\ge2$ places per bar by a box. It falls into at most $\lceil k/2\rceil(k-1)^{n-1}$ pieces. For $k=2$ this is one piece. For $k=3$ the number $2^n$ is reached by the free machine with every bar kept off its middle place. For $k\ge4$ the number $(k-1)^n$ is never reached. For two bars with four places the largest number is 5."
2. Replace
   "So $c(n)\le(k-1)c(n-1)$. $\square$"
   by
   "So $c(n)\le(k-1)c(n-1)$. On one bar two different pieces have a gap between them, so $c(1)\le\lceil k/2\rceil$. $\square$

   *Four places.* Let both bars have the places 0 to 3 and forbid the pairs $(0,1)$, $(2,1)$, $(2,3)$ and $(3,0)$. The twelve legal poses form one region. Keep bar 1 off place 1 and bar 2 off place 2. The five poses $(0,0)$, $(0,3)$, $(2,0)$, $(3,1)$ and $(3,3)$ are left, and no two of them are neighbors. More than five is not possible. If both bars are limited, the nine pairs of places that are left at most are covered by five sets of one pose or two neighboring poses. If only one bar is limited, every piece touches a place next to an excluded one, and at most $\lfloor2k/3\rfloor$ places are of this kind. So there are at most $\lfloor2k/3\rfloor\,c(n-1)$ pieces, here four (`one_bar_limited`). Machines side by side multiply their pieces (`reach_mul`). There are machines with four places per bar that reach 12 pieces with three bars and 28 with four bars (`reach_twelve`, `reach_twenty_eight`). So for four places the largest number grows at least like $28^{n/4}>2.3^n$ and at most like $3^n$. Its exact growth is open."
3. In Reproduce, replace
   "Lean checks Theorems 1 and 2 in `proofs/LongPlays.lean` and Theorem 6 in `proofs/ContactChain.lean`, both on top of `proofs/PairGates.lean`."
   by
   "Lean checks Theorems 1 and 2 in `proofs/LongPlays.lean`, Theorem 5 in `proofs/BoxPieces.lean` and Theorem 6 in `proofs/ContactChain.lean`, all on top of `proofs/PairGates.lean`."
4. In Limits, replace
   "Theorems 3, 4, 5, 7 and 8 are written proofs without a second reading."
   by
   "Theorems 3, 4, 7 and 8 are written proofs without a second reading."
   If Theorem 4 has been changed by the filing of the longest plays, only the number 5 has to go.

## Errors or gaps in the note

No error. The bound $(k-1)^n$ is true but not sharp for $k\ge4$. The assumption that the box excludes a place is not needed for $k\ge2$, because an unlimited box leaves one piece.

Lean contains the steps "Cutting" (`Apart.at_place` with `length_le_sum`) and "Forgetting" (`Walk.forget`, `Walk.unhold`) only for the number of pieces. The weights $W$ and $w$ of Theorem 4, which also count the length of plays inside the pieces, are not in this file.

The machines with 12 and 28 pieces came from a random search. It found nothing larger for three and four bars with four places, and it is not complete. The same search gave 9 for two bars with five places and 11 for two bars with six places.
