# Filing: FourContacts

Accepted by Lean 4.12.0. Number of sorry: 0. Axioms: propext, Classical.choice, Quot.sound. About 36 seconds to compile. Imports: LongPlays (which imports PairGates).

File: `proofs/FourContacts.lean`, no warnings.

## Row for index/lean.csv

```csv
FourContacts,four_contacts witnessed_path one_more_bar longest_exists longest_step longest_steps longest_lower combing branching,"Three places and at most four contacts per bar with 2n-2 bars give one track and a shortest play of exactly 3*2^n-2n-2 moves; one more bar with k places multiplies the longest play plus two by at least ceil(k/2); two machines whose poses form a tree with many dead ends",PairGates LongPlays,M cost bound
```

## Changed entry `four_contacts` for index/theorems.md

```markdown
### four_contacts
- status: lean
- where: proofs/FourContacts.lean `four_contacts` `witnessed_path`; research/bars/long_plays.md; lab/test_long_plays.py
- says: With at most three places per bar and at most four contacts per bar, 2n-2 bars have a shortest play of exactly 3*2^n-2n-2 moves for every n from 2 on. The legal poses form one track of 3*2^n-5 poses.
- limits: Ideal guided bars and whole steps. No layout in space is given. Whether three contacts per bar allow exponential length is not treated.
- for: M cost bound
- needs: PairGates rings_length
```

## Changed entry `long_play_bound`

Lean covers only the lower half, so the status stays.

```markdown
### long_play_bound
- status: written
- where: research/bars/long_plays.md; proofs/FourContacts.lean `one_more_bar` `longest_exists` `longest_step` `longest_steps` `longest_lower`; lab/test_long_plays.py
- says: With k at least 3 places per bar and rules on pairs, every shortest play has at most 3(k(k-1))^(n/2) moves, and 2*ceil(k/2)^n-2 moves do occur. For three places the growth rate lies between 2 and 2.31.
- limits: Lean covers the lower bound: 2*ceil(k/2)^n-2 moves occur for every k from 1 on and every n, and D_k(n+1)+2 is at least ceil(k/2)(D_k(n)+2). From above Lean has only D_k(n) < k^n here. The exact rate is open. Complete searches give the largest distances 2, 6, 14, 30 for one to four bars of three places, which the rings reach.
- for: M cost bound
- needs: rings_length
```

## New entry `wrong_turns`, after `contact_chain` or `four_contacts`

Theorem 8 has a row in `research/families.csv` but no entry in `index/theorems.md`.

```markdown
### wrong_turns
- status: lean
- where: proofs/FourContacts.lean `combing` `branching`; research/bars/long_plays.md; lab/test_long_plays.py
- says: (a) For n at least 2 a machine with n bars of three places has poses that form a tree, a shortest play of exactly 2(2^(n-1)-1) moves and a dead end of two steps at every second pose of it, 2^(n-1) in all. (b) For any m chosen poses on the track of n rings a machine with n+m bars of three places has poses that form a tree: the track, and at each chosen pose a passage of two moves into a further copy of the whole track. The goal still takes exactly 2(2^n-1) moves.
- limits: In the Lean statement of (a) the letter n counts the rings, which is one less than the bars. The theorem counts poses and says nothing about how people play.
- for: M cost example
- needs: PairGates rings_length
```

## Rows of research/families.csv

In the rows `four_contacts` and `wrong_turns` replace the claim `proof` by `lean`. The row `long_play_bound` stays `proof`.

## Sentences to change in research/bars/long_plays.md

1. Replace "**Theorem 3.** $D_k(n+1)+2" by "**Theorem 3 (Lean, `one_more_bar`, `longest_step`, `longest_steps`, `longest_lower`).** $D_k(n+1)+2".
2. Replace "**Theorem 7.** This machine has" by "**Theorem 7 (Lean, `four_contacts`).** This machine has".
3. After the proof of Theorem 7 add "More is true (Lean, `witnessed_path`). The legal poses form a single track of $3\cdot2^n-5$ poses. The start and the goal lie $n-2$ moves before its two ends. To see this, add the bars in the order ring, ring, witness, ring, witness, ring and so on. A new witness may be up only at the two ends of the track so far, so the track grows by one pose at each end. A new ring may be half only at the last pose, so the track is run through, then one pose with the ring half, then the track backward. So the detours of the witnesses are forced, and a player can only go on or turn back."
4. Replace "**Theorem 8.** (a) There is" by "**Theorem 8 (Lean, `combing`, `branching`).** (a) There is".
5. In Reproduce replace "Lean checks Theorems 1 and 2 in `proofs/LongPlays.lean` and Theorem 6 in `proofs/ContactChain.lean`, both on top of `proofs/PairGates.lean`." by "Lean checks Theorems 1 and 2 in `proofs/LongPlays.lean`, Theorem 6 in `proofs/ContactChain.lean` and Theorems 3, 7 and 8 in `proofs/FourContacts.lean`, all on top of `proofs/PairGates.lean`."
6. In Limits replace "Theorems 3, 4, 5, 7 and 8 are written proofs without a second reading." by "Theorems 4 and 5 are written proofs without a second reading."
7. In the first paragraph "In both families the legal poses form one single track" may become "In both families, and in the one with at most four contacts per bar below, the legal poses form one single track".

In `research/README.md`, in the row of this note, add "[Lean for few contacts and dead ends](../proofs/FourContacts.lean)".

## Errors or gaps in the note

None. Three remarks.

* Theorem 7 follows from a stronger and simpler fact, the single track in item 3. The argument about plays that walk back and forth is then not needed.
* In Theorem 3 the new machine has two poses at distance exactly ceil(k/2)(D+2)-2. Lean proves this equality. It holds for old bars with any numbers of places.
* In Theorem 8 (b) the chosen poses need not be different.

## How the small cases were checked

A search through all poses for n = 2, 3, 4, 5, from the list of forbidden pairs of the Lean definition, gives distances 6, 16, 38, 84, numbers of legal poses 7, 19, 43, 91 and at most 1, 2, 3, 4 contacts. These are the values of the formulas 3*2^n-2n-2 and 3*2^n-5.
