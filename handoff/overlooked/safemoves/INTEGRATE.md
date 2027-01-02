# Filing safemoves

**The changes to existing files are now part of `../merged.patch`.** The older patch that this page calls `changes.patch` is kept as `../raw/old_patches/safemoves.patch`. It was made for an older commit.

What is left after comparing with `handoff/puzzle-motion-3/corner_contacts/`. That folder keeps the theorem on corner contacts, its converse and its correction. The file `handoff/overlooked/safemoves/proofs/CornerContacts.lean` in the repository is a second proof of the same theorem. Delete it.

| File here | Place | Status |
|---|---|---|
| `proofs/TwoDecks.lean` | `proofs/` | Lean 4.12 accepts it, no `sorry`, axioms propext, Classical.choice, Quot.sound. It imports `LongPlays.lean` (and so `PairGates.lean`), not `CornerContacts.lean`, which it does not need. |
| `lab/two_decks.py`, `lab/test_two_decks.py` | `lab/` | computed, tests pass |
| `lab/greedy_warning.py`, `lab/test_greedy_warning.py` | `lab/` | computed, tests pass. A contact list in, a warning out. The program in the other folder does not read a list. |
| `changes.patch` | `git apply changes.patch` | New section "Two decks are enough" in `research/bars/relay_bars.md` (parts 1 and 2 in Lean, part 3, the solid layout and the hardness are written proofs without a second reading), new section "Check a contact list" in `research/bars/three_positions.md`, one sentence in `research/universal/crossbar.md`, all index rows below, one id in `index/plain_words.md`. |

The patch is made against commit 7311f26. It does not touch the section "Corner contacts, greedy play", which the other folder replaces. If that folder is filed first, apply with `git apply --3way`.

**One line to add by hand.** When the entry `three_position_hardness` is replaced, its limits say that the bars are not laid out in space. Add: "`two_decks` lays them out as a crossbar."

## Rows

`index/theorems.md`, before `three_position_hardness`

~~~
### two_decks
- status: lean
- where: proofs/TwoDecks.lean `two_decks` `decks_exact` `two_decks_count` `two_decks_steps` `two_decks_fewest` `two_decks_cost`; research/bars/relay_bars.md; lab/two_decks.py; lab/test_two_decks.py
- says: Every machine of straight bars with rules between pairs can be rebuilt in two decks. Its bars lie side by side and never touch. Across them lies one bar with two positions for each place of each bar, which reserves that place. The old bars keep their poses, their plays move for move and their fewest moves. A play of m moves becomes one of 3m.
- limits: Lean treats the rules and the plays. That the filled cubes keep their homotopy type, that the crossbar realizes the two decks in ideal solid parts and that such crossbars are PSPACE-complete is written. Nothing is printed.
- for: M cost limit

~~~

`index/lean.csv`, after `TwoCopy`

~~~
TwoDecks,two_decks decks_exact two_decks_count two_decks_steps two_decks_fewest two_decks_cost,Every machine of straight bars with rules between pairs is exact for two decks: the old bars side by side without contact and across them one bar with two places for each old place; the fewest moves of old bars stay the same and m moves become 3m,PairGates LongPlays,M cost limit
~~~

`research/families.csv`, after `relay_law`

~~~
two_decks,Every pair machine of bars in two decks,../proofs/TwoDecks.lean,theorem two_decks,motion,parallel bars and crossing bars with two positions that reserve places,move one bar by one position,positions of the old bars,keep poses and plays of any machine with rules between pairs,moves of old bars and of all bars,lean,one crossing bar for each place is enough and the fewest moves of the old bars stay and m moves become at most 3m,rules and plays only and the layout in solid parts is a written construction,crossbar relay_bars two_decks_shape three_position_hard
two_decks_shape,Shape and hardness of two decks,bars/relay_bars.md,Two decks are enough,motion,filled cubes of the two decks,step or move continuously,positions of the old bars,keep the homotopy type and the hardness,homotopy type,proof,the two decks have the homotopy type of the old machine and crossbars with three places below and two above are PSPACE-complete,ideal crossbar and cited constraint logic,two_decks crossbar contact_cube three_position_hard
~~~

`research/README.md`

~~~
| Can every machine of bars that collide in pairs be laid out in two directions? | [Two decks are enough](bars/relay_bars.md#two-decks-are-enough) · [Build the decks](../lab/two_decks.py) · [Lean](../proofs/TwoDecks.lean) |
| Is my bar puzzle too easy? | [Check a contact list](bars/three_positions.md#check-a-contact-list) · [Program](../lab/greedy_warning.py) |
~~~

`index/known.md` needs nothing new.

## Checks

~~~console
python -B lab/check_station.py --quiet --only TwoDecks
python -B lab/test_two_decks.py
python -B lab/test_greedy_warning.py
python -B lab/index.py --check
python -B lab/catalog.py --check
~~~
