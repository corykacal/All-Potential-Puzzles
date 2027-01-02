# Rows for the index: magnets

## index/theorems.md

### magnets_settle
- status: lean
- where: proofs/Magnets.lean `comes_to_rest` `settling_ends` `no_loop` `attract_iff` `forgets` `forgets_in` `no_count` `clicks` `latch_iff` `Board.small`
- says: Plates moved by hand push hidden two-place magnets, which push each other equally both ways. The magnets always come to rest. Two magnets repel when one that is on pushes the other one off. The result of a move that changes all pushes in one direction is the same for every order of the flips, for all plates and thresholds, exactly when no two magnets repel. If all pushes are at least zero, then after one sweep of all plates in and out the magnets are in the same home state whenever all plates are out. So one plate can't be counted. One plate and six magnets that also repel do count modulo two.
- limits: Pushes are fixed numbers. Distance, friction, weight and halfway places are not treated. Plates are never blocked. Six magnets may not be the fewest.
- for: M limit example
- needs: Motion

### magnet_latch
- status: lean
- where: proofs/MagnetLatch.lean `Solids.same` `one_magnet`; proofs/OneWayParts.lean `magnet_keeps`; research/motion/one_way_parts.md
- says: The latch of `OneLatch.lean` can be one hidden magnet that no hand touches, pushed in strongly by a driver outside and out weakly by the button plate. With it one closed box of sliding solids plays every puzzle with at most N positions, one-way moves included, with exact move counts between states in which the magnet rests.
- limits: One magnet is hidden. The driver is a second one, and the button needs a weak one. The driver runs in its own track and can't be turned over. Pushes do not depend on distance. The pull on other parts and friction are not treated. The switches rest by a house rule.
- for: M A
- needs: OneLatch

### magnet_count
- status: lean
- where: proofs/MagnetCount.lean `Chain.rest_iff` `Chain.settles` `odd_iff` `odd_board`
- says: A chain of K hidden magnets shows whether an odd number of n plates is in exactly when n is below 2^K. Every chain is a board with equal pushes both ways when each magnet is much stronger than the later ones, and it settles to one result from every state in any order.
- limits: The lower bound is for chains, not for magnets that feel each other in a circle. Strengths differ by large factors.
- for: M bound
- needs: magnets_settle

## index/lean.csv

Magnets,comes_to_rest attract_iff forgets no_count clicks latch_iff,Hidden magnets with equal pushes both ways settle; the result is independent of the order exactly when none repel; with attraction only one sweep makes the board forget and presses can't be counted; six magnets that also repel count modulo two,Motion,M limit example
MagnetCount,Chain.rest_iff Chain.settles odd_iff odd_board,A chain of K hidden magnets tells odd from even for n plates exactly when n is below 2^K,Motion Magnets,M bound
MagnetLatch,Solids.same one_magnet,One hidden magnet moved by a driver outside replaces the latch in the box of sliding solids that plays every puzzle with at most N positions,PlatesOnRods OneLatch,M A

## index/known.md

### return_point_memory
- cite: Sethna, Dahmen, Kartha, Krumhansl, Roberts, Shore, Hysteresis and hierarchies, Phys. Rev. Lett. 70, 1993, https://arxiv.org/abs/cond-mat/9210018
- says: In a ferromagnet under one shared field that stays between its first and its last value, the last state depends only on the last value. The proof compares histories (no passing, Middleton).
- read: summary of the statement and the proof
- gives: The comparison used in `forgets` of Magnets.lean.
- use: Attracting magnets forget small excursions.
- for: M limit
- where: research/motion/magnets.md

### order_of_flips
- cite: Dhar, Shukla, Sethna, Zero-temperature hysteresis in the random-field Ising model on a Bethe lattice, 1997, https://arxiv.org/abs/cond-mat/9611028
- says: If a ferromagnet at rest gets a higher shared field, the final state is the same whatever the order of the flips.
- read: machine summary of the passage
- gives: One half of `attract_iff` in Magnets.lean, for one shared field and equal thresholds.
- use: Attracting magnets give sure results.
- for: M limit
- where: research/motion/magnets.md

### multiperiodic_elements
- cite: Keim, Paulsen, Multiperiodic orbits from interacting soft spots in cyclically sheared amorphous solids, 2021, https://arxiv.org/abs/2101.01240
- says: Random samples of three elements with two thresholds and equal pushes both ways never need two rounds of a shared drive to repeat. With one unequal pair of pushes some do.
- read: machine summary of most of the paper
- gives: A start for the smallest clicker.
- use: Compare with `clicks` in Magnets.lean, which needs six magnets and works in every order of the flips.
- for: M
- where: research/motion/magnets.md

### settling_loops
- cite: Dynamic self-loops in networks of passive and active binary elements, https://arxiv.org/abs/2412.12658
- says: Elements with two thresholds never flip endlessly when their pushes are equal both ways, or when all pushes are at least zero.
- read: summary of most of the paper
- gives: The energy for magnets with two thresholds.
- use: A test for boards that might never settle.
- for: M limit
- where: research/motion/magnets.md

### kautz_parity
- cite: Kautz, The realization of symmetric switching functions with linear-input logical elements, 1961, https://scilit.com/publications/a2c74f14c75cc5f8cda040e47935f32f
- says: Odd or even of n inputs needs about log2(n) threshold elements.
- read: abstract
- gives: The construction behind `odd_iff` in MagnetCount.lean.
- use: Few hidden magnets read many plates.
- for: M bound
- where: research/motion/magnets.md

## index/dead_ends.md

### attracting_counter
- tried: Count presses of one plate with hidden magnets that only attract.
- why: Every press after the first one changes nothing.
- where: proofs/Magnets.lean `no_count`
- instead: Let some magnets repel, as in `clicks`.
- for: M limit

## research/open_questions.md

| [Odd or even with magnets in a circle](motion/magnets.md) | A chain of K hidden magnets tells odd from even for n plates exactly when n is below 2^K (`magnet_count`). | (M bound) Decide whether three magnets that all feel each other can do it for eight plates. |
| [The smallest clicker](motion/magnets.md) | One plate and six magnets count presses modulo two in every order of the flips (`magnets_settle`). Related work on elements with two thresholds: `multiperiodic_elements`. | (M) List all behaviors of three magnets and one plate, then look for a clicker with four or five. |

## index/plain_words.md

- magnet, magnets, attract, repel, force: magnets_settle magnet_latch magnet_count
- lock, latch: magnet_latch
- click, press, count, button: magnets_settle
- reset, forget, remember: magnets_settle
