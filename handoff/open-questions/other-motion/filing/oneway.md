# Filing rows for one_way_parts

## index/theorems.md

### one_way_part
- status: lean
- where: research/motion/one_way_parts.md; proofs/OneWayParts.lean `one_way_part` `weight_box` `pawl_box` `magnet_box` `snap_box` `no_keeper`
- says: Take the box of 3N^2+4N-8 sliding solids of `OneLatch.lean` for a puzzle with N positions, N at least 3. Add anything that keeps one rule, the latch does not come out while the button is out, and that does not get in the way. Then the box is the puzzle, one-way moves included, with exact move counts from every state at rest. A notched weight in a box that is turned over, a hidden sprung pawl, a hidden magnet and a snap against a weak hand are examples. If the rule is not kept, the box is the puzzle with every move made reversible.
- limits: The added part is joined to the solids by rules and not in one list of cubes. Strength, speed, friction and shaking are not treated. Parts that work in another way, such as a loose plate or a ratchet, have their own proofs.
- for: M A limit
- needs: OneLatch one_weight sprung_pawl magnet_latch snap_latch

### round_trip_limit
- status: lean
- where: research/motion/one_way_parts.md; proofs/OneWayParts.lean `round_trips` `falling_trips` `wearing_trips` `same_class` `endless_fails`
- says: Suppose that one part of a mechanism has all the one-way steps, that it can take back each of its steps that lies on a round trip of the part, and that it has finitely many places. Then every move of the puzzle that lies on a round trip can be reversed. So weights that only fall and parts that work once play the same finite puzzles. With endlessly many places the statement is false.
- limits: The player sees only the shown position. The right behavior is asked from every state.
- for: M limit
- needs: Motion

## index/lean.csv

OneWayParts,one_way_part weight_box pawl_box magnet_box snap_box no_keeper round_trips falling_trips wearing_trips same_class endless_fails,"Anything that keeps the latch in while the button is out and does not get in the way turns one box of sliding solids into every finite puzzle; weight, pawl, magnet and snap are four examples; a part that can't come back after a one-way step gives no one-way move on a round trip, and falling weights and single-use parts play the same finite puzzles",PlatesOnRods OneLatch Motion OneWeight SpringHands SpringLatch MagnetLatch LimitedPush PushLatch SingleUse,M A limit

## index/known.md

The entry `motion_gadgets` already names the paper on gadgets and gizmos. Add to its `says`: reversible devices build only reversible ones (Corollary 4.15), devices with a bounded number of uses build only such devices (Theorems 4.17 and 4.19), and one door builds all regular ones (Theorem 5.8). Read: machine summary of parts of the paper. Add research/motion/one_way_parts.md and research/motion/single_use.md to its `where`.

## index/dead_ends.md

No new row. `weight_with_two_heights`, `one_hand_ratchet`, `push_only_is_one_way`, `work_ratchet` and `unfelt_uses` are the failures in the table of the page.

## research/open_questions.md

| [One list of cubes for a box and the part that keeps its rule](motion/one_way_parts.md) | One added part that keeps the rule of the latch is enough (`one_way_part`). It is joined to the solids by rules. | (M A) Finish `ChamberWorks` in proofs/LatchBox.lean, then put the hollow of eighteen cubes of `OneWeight.lean` in the same chamber. |
| [Which hidden parts are enough?](motion/one_way_parts.md) | If the other parts feel every place of a part, it is enough exactly when one of its steps has no direct way back but a way round (`enough_iff` in OneRatchet.lean). If some places are hidden, a weight with two heights fails. | (M limit) List all hidden parts with at most three places and one button by a program and sort them by the two failures. |

## index/plain_words.md

- one-way, oneway, ratchet, irreversible, return: one_way_part round_trip_limit
- lock, latch, unlock, pawl, bolt: one_way_part
- weight, spring, magnet, snap, compare, which, choose: one_way_part
