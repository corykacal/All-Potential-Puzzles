# Filing: springs and hands

## index/theorems.md

### hands_and_springs
- status: lean
- where: proofs/SpringHands.lean `hands_and_springs` `one_hand` `few_springs` `enough_springs` `loads_is` `loads_both`
- says: A box of sliding solids has n sprung plates that the hands can touch and no other latch. A sprung plate jumps out unless a hand holds it or a solid part keeps it in. With fewer springs than hands the player can play exactly the puzzles in which every move can be reversed. With one hand exactly those in which no solution uses more than n one-way moves. With two hands or more and at least as many springs as hands all puzzles. One box is a given puzzle for two to n hands and the same puzzle with every move made reversible for more than n hands.
- limits: A hand is anything that holds one plate, so a player who uses several fingers counts as several hands. Arrangements only, no shapes, force, friction or time. A spring is faster than a hand. No part pushes a sprung plate in. If several springs can jump, a play may use any order.
- for: M limit
- needs: plates_on_rods

### hands_row
- status: lean
- where: proofs/SpringHands.lean `hands_row` `more_hands` `spare_hands` `enough_hands`
- says: Give one puzzle for every number of hands from 1 on. One box with n touchable sprung plates, one-way slides of the other parts allowed, is all of them at once exactly when more hands can always do at least as much and more than n+1 hands add nothing. So the fewest springs is the last number of hands at which one more hand helps.
- limits: As in `hands_and_springs`. Without a latch the exact rows are open.
- for: M limit

### settling
- status: lean
- where: proofs/SpringHands.lean `settling` `stays_small`
- says: Parts that move by themselves as soon as they can, always come to rest, have one outcome and are not seen doing it add nothing. The mechanism plays like the one with only the states at rest. A box with sprung plates and finitely many arrangements of its other parts has finitely many states for every number of hands.
- limits: Several outcomes are not covered.
- for: M limit

### sprung_pawl
- status: lean
- where: proofs/SpringLatch.lean `pawl_is` `pawl_latch` `lift_run`; proofs/OneWayParts.lean `pawl_keeps`; research/motion/one_way_parts.md
- says: In the box with one latch for every puzzle with at most N positions (N at least 3) the rule of the latch can be left to one hidden pawl that jumps down by itself as soon as it can. The box is still the puzzle, one-way moves included, with the same numbers of moves from every state.
- limits: The pawl and the plates are joined by rules and not yet in one list of cubes. The button has to lift the pawl with a slope.
- for: M limit
- needs: falling_latch plates_on_rods

## index/lean.csv

SpringHands,hands_and_springs one_hand few_springs enough_springs loads_is loads_both hands_row more_hands spare_hands enough_hands stays_small settling,"A box of sliding solids with n touchable sprung plates and no latch lets a player with h hands play exactly the reversible puzzles if n < h, exactly the puzzles whose solutions use at most n one-way moves if h = 1, and all puzzles if 2 <= h <= n; with a latch one box is a whole row of puzzles, one for each number of hands, exactly when the row grows and stops growing at n+1 hands; parts that settle by themselves with one unseen outcome add nothing",Motion,M limit
SpringLatch,pawl_is pawl_latch lift_run,"The box with one latch for every finite puzzle still is the puzzle when the rule of the latch is replaced by one hidden sprung pawl that moves by itself as soon as it can",Motion PlatesOnRods OneLatch,M limit

## index/known.md

No new entry. The note uses `two_hands_fail`, `two_handed_assembly` and `door_gadgets`. Add `research/motion/spring_and_hands.md` to their `where` lines.

## index/dead_ends.md

### one_hand_ratchet
- tried: Make a one-way ring of moves for a player with one hand from solids and springs that the hand can touch.
- why: One hand can't load a spring without losing another one. Every one-way move uses up a spring for good, however many springs there are.
- where: proofs/SpringHands.lean `one_hand` `Kit.load_step`
- instead: A hidden spring that the button loads with a slope (`sprung_pawl`), or two hands.
- for: M limit

## research/open_questions.md

| [Rows of puzzles for 1, 2, 3 hands without a latch](motion/spring_and_hands.md) | With a latch the possible rows are known exactly (`hands_row`), and for one fixed number of hands also without a latch (`hands_and_springs`). If a move needs a hands and its way back b hands, a + b - 2 unseen springs seem to be needed (draft). | (M limit) Prove this bound, then test rows with two moves and two springs by a program. |

The row "Moves that cannot be undone": add that `sprung_pawl` joins the self-moving pawl to the rules of the box. The common list of cubes is still missing.

## index/plain_words.md

- spring, hand, hands, hold, button, press, snap, click, two players: hands_and_springs hands_row sprung_pawl settling falling_latch many_hands
- one-way, oneway, ratchet, irreversible, return: add hands_and_springs sprung_pawl
- lock, latch, unlock: add sprung_pawl hands_row
