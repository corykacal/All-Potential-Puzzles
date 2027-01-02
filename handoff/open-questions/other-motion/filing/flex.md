# Index rows for the flexible part

## index/theorems.md

### strip_square
- status: lean
- where: proofs/FlexiblePart.lean `square_plays` `share_shows` `square_needed` `square_least`; research/motion/flexible_part.md
- says: If a bendy strip with w bends at each site fits exactly the legal settings of a row of plates, then a strip with w^2 bends plays the rule with every legal move possible from every shape of the strip. For every w some rule on two plates needs all w^2 bends.
- limits: A change between any two bends at one site is one step, a gate is any relation between two bends and a place, and no shape is given. In the lower bound a plate may go from each place to each other one.
- for: M O bound
- needs: Motion

### strip_rules
- status: lean
- where: proofs/FlexiblePart.lean `playable` `few_pasts` `pasts_enough` `Strip.small` `Strip.fair`; research/motion/flexible_part.md
- says: A family of rules on rows of any length is played by strips with a bounded number of bends at each site exactly when the number of kinds of pasts is bounded at every cut. A strip plays like a finite mechanism and every step can be taken back, so with `soft_parts_bridge` it adds no puzzle to sliding blocks.
- limits: The number of bends depends on the order of the plates along the strip. Same ideal bends as in strip_square. The fixed length of a strip and its spring force are left out.
- for: M limit
- needs: strip_square

### strip_saves_parts
- status: lean
- where: proofs/FlexiblePart.lean `groups_plays` `rigid_price` `rigid_price_apart`; research/motion/flexible_part.md
- says: One strip with four bends at each site plays "at least one of r in each of k groups" for every k. If m hidden rigid parts with q places each enforce this rule then r^k is at most 2^k q^m, and at most q^m when the plates don't touch each other.
- limits: The bounds need at most q places for each rigid part, and the first one says nothing for r = 2. The rigid parts exclude each other in pairs. The sites of the strip grow in number with the row. That k dials with r places reach the second bound is a written remark.
- for: M bound
- needs: strip_square

### hidden_part_price
- status: lean
- where: proofs/FlexiblePart.lean `hidden_price` `fewest_states` `twins_of_still`; research/motion/flexible_part.md
- says: For every mechanism, m hidden parts with q places each need q^m to be at least the number of states that look the same and that some play can tell apart. A mechanism that plays like a finite one has a double whose number of states is the number of states that some play can tell apart, and no double has fewer.
- limits: It bounds the product of the places. It says nothing about contacts or shapes.
- for: M B bound
- needs: Motion

### strip_against_bodies
- status: written
- where: research/motion/flexible_part.md
- says: Rigid polyhedra with at most c faces each that replace n hidden snaps of one strip number at least a constant times n / log(nc), also when they turn and move freely.
- limits: Plays have to be reversible and the look has to be decided by boundedly many polynomial tests for each body. No constant is computed.
- for: M bound
- needs: hidden_part_price sign_condition_pieces

## index/lean.csv

FlexiblePart,square_plays square_needed square_least playable Strip.small Strip.fair groups_plays rigid_price rigid_price_apart hidden_price fewest_states,"A bendy strip that fits exactly the legal settings of a row of plates with w bends at each site needs at most w^2 bends to play the rule and sometimes needs all of them; strips with boundedly many bends play exactly the families of rules with boundedly many kinds of pasts; a strip adds no puzzle to sliding blocks but one strip replaces a growing number of hidden rigid parts; the number of hidden parts is bounded below by the states that look the same and can be told apart",Motion,M O bound

## index/known.md

### sign_condition_pieces
- cite: Basu, Pollack, Roy, An asymptotically tight bound on the number of semi-algebraically connected components of realizable sign conditions, https://arxiv.org/abs/math/0603256
- says: For s real polynomials of degree at most d in k variables the pieces of all sign conditions together number at most (2d)^k s^k / k! plus lower terms in s.
- read: abstract
- gives: A few rigid bodies with few faces have few separate regions of arrangements, so they hold few hidden states.
- use: Lower bounds on the number of real solids with turning.
- for: M bound
- where: research/motion/flexible_part.md

### walk_reconfiguration
- cite: Wrochna, Reconfiguration in bounded bandwidth and treedepth, https://arxiv.org/abs/1405.0847
- says: For some fixed directed graph it is PSPACE-complete to decide whether two walks of equal length are joined by changing one vertex at a time (Theorem 3).
- read: one theorem
- gives: Two shapes of one strip may be hard to connect. The squared strip has no such trouble. This belongs to the entry `narrow_reconfiguration`.
- for: M cost
- where: research/motion/flexible_part.md

### corrugated_sheet
- cite: Bense and van Hecke, Complex pathways and memory in compressed corrugated sheets, https://arxiv.org/abs/2106.14441
- says: The states of a compressed corrugated rubber sheet are described by bits that snap and influence each other.
- read: abstract
- gives: A real flexible part with a row of hidden two-place snaps.
- for: T example
- where: research/motion/flexible_part.md

## index/dead_ends.md

### strip_as_it_is
- tried: Take any strip that fits exactly the legal settings and expect it to play the rule.
- why: Its shapes before and after a legal move need not connect. The rule "not all three alike" is shown with two bends and needs three to be played.
- where: research/motion/flexible_part.md
- instead: strip_square
- for: M

## research/open_questions.md

| [Bends of a strip behind two-place plates](motion/flexible_part.md) | w^2 bends are always enough to play a rule that w bends show, and some rule on two plates with many places needs them (`strip_square`). | (M bound) Compute the least number of bends for w = 2 and all rules on four plates with two places each. Then look for a family that needs w^2. |

## index/plain_words.md

- bend, bendy, flexible, rubber, strip, elastic: strip_square strip_rules strip_saves_parts corrugated_sheet
- hidden, secret (add): hidden_part_price
