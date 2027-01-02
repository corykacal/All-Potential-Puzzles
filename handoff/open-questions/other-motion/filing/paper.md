# Filing for folded paper

## index/theorems.md

### paper_layers
- status: lean
- where: proofs/PaperLayers.lean `folded_iff` `two_not_enough` `shown_iff` `held_shows` `alone_iff` `end_squares` `every_direction` `band_frozen`; research/motion/paper_layers.md
- says: The flat folded states of a fixed crease pattern are exactly the settings of pairs of faces that obey rules about at most three pairs, and rules about two are not enough. Lists of folded layers enforce a rule on n pairs exactly when it stays true after all pairs are turned, and every rule when one more pair is held. Exactly when two faces can change places alone is known.
- limits: Places are names and need not fit in the plane. Several sheets are used. Thickness and the motion between folded states are not modelled.
- for: M limit
- needs: Motion

## index/lean.csv
PaperLayers,folded_iff two_not_enough shown_iff held_shows alone_iff end_squares every_direction band_frozen,Flat folded layer orders are exactly the settings that obey rules on at most three pairs of faces and layers enforce exactly the rules that stay true when all pairs are turned,Motion,M limit

## index/known.md

### facewise_folding
- cite: Akitaya, Demaine, Ku, Computing flat-folded states, https://erikdemaine.org/papers/FlatFolder_OSME2024/paper.pdf
- says: Layer orders of a flat folding are given by conditions on two, three and four faces.
- read: statements
- gives: The conditions. Which rules layers can enforce is left.
- use: `paper_layers` splits the condition on four pairs into rules on three.
- for: M
- where: research/motion/paper_layers.md

## research/open_questions.md
| [A folded strip that counts](motion/paper_layers.md) | Draft: a strip with two long ends folds exactly when mountains and valleys are as equal as possible. The Lean parts are in proofs/unfinished and not accepted. | (M) Repair the arithmetic in `bend_eq` of PaperStripsBend.lean, then check PaperStripsCount.lean. |

## index/plain_words.md
Add `paper_layers` to the line for fold.
