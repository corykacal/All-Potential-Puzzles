# Entries for index/theorems.md

### one_weight
- status: lean
- where: proofs/OneWeight.lean `one_weight` `two_heights` `weight_is_latch` `solid`; research/motion/one_weight.md
- says: Parts whose moves can be taken back, one weight that the hand never touches and a box that may be turned over play every finite puzzle, also with one-way moves. The weight needs three heights, and the other parts have 3N arrangements for N positions. With two heights every play can be taken back. For any parts with a latch and a button, the weight replaces the rule that the latch comes out only while the button is in. Latch, button and weight can be three solid parts in a hollow of eighteen cubes.
- limits: The weight comes to rest before the next push. The box stands on its feet or on its head and never lies on its side. Friction and momentum are left out. The hollow is not joined to the plates of `OneLatch.lean` in Lean.
- for: M limit
- needs: falling_latch

### only_falling
- status: lean
- where: proofs/OneWeight.lean `only_falling` `no_lift`; research/motion/one_weight.md
- says: If weights only fall and nothing lifts them or turns the box, then a finite puzzle can be played exactly when every move that lies on a round trip can be reversed. This holds for any number of weights, and one weight is enough.
- limits: One weight may need as many heights as the puzzle has positions, plus one. Parts that move by themselves for ever are not covered.
- for: M limit

# Rows for index/lean.csv

OneWeight,one_weight two_heights only_falling weight_is_latch solid,"One weight with three heights that the hand never touches, in a box that may be turned over, makes every finite puzzle from parts whose moves can be taken back; two heights give reversible puzzles only, and without turning over exactly those puzzles are played in which every move on a round trip can be reversed",Motion,M limit

# Entries for index/dead_ends.md

### weight_with_two_heights
- tried: Make a one-way move with one weight that has two heights, in a box that may be turned over, without lifting it by hand.
- why: Both heights are ends of a fall, so turning the box over brings the weight back to where it was.
- where: proofs/OneWeight.lean `two_heights`
- instead: Three heights with a part that holds the weight in the middle (`one_weight`), or a button that lifts the weight (`falling_latch`).
- for: M limit

# Rows for research/open_questions.md

| [A weight latch for six poses](motion/one_weight.md) | One weight with three heights is a latch in a box that stands on its feet or on its head (`one_weight`). On its side the weight is loose and the latch can be taken back. | (M limit) Give the weight two directions of motion and search small tables for a one-way move that survives all six poses. |

# Words for index/plain_words.md

- weight, heavy, fall, gravity, turn over, upside down: one_weight only_falling falling_latch
