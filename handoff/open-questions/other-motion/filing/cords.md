# Filing for one_cord

## index/theorems.md

### cords_are_wedges
- status: lean
- where: proofs/OneCord.lean `wedges_are` `cords_alike` `wedges_fair`; research/motion/one_cord.md
- says: A cord is a limit on a sum of used lengths here. Any number of such cords around n parts with any places is the same puzzle as a box in which each cord is replaced by a channel of the same length with a row of wedges that touch only their neighbors. Numbers of visible moves are kept. One cord needs no hidden part if the parts have side play.
- limits: Ideal cords without friction that run through fixed guides, so the used lengths add up. A cord that remembers its way is `thread_unfolds`. Contacts are given by places, not by shapes. Hidden shifts are free.
- for: M
- needs: Motion

### cord_against_solids
- status: lean
- where: proofs/OneCord.lean `solids_need` `one_solid` `count_need` `count_one`; research/motion/one_cord.md
- says: Let plates have two places and let any two be allowed in together. If m hidden parts of q places enforce a rule that pulling out never breaks, q^m is at least the number of largest legal settings, and for m = 1 this is enough. For at most k of n plates, k at least 2, the number is n choose k, while one cord does it.
- limits: It bounds places. One hidden part with enough places does what the cord does. No side play. Contacts between two parts at a time. In the converse the hidden part may go between any two places that fit. That about n/g parts with (k+1)2^g places are enough is written only.
- for: M bound
- needs: Motion

### fewest_cords
- status: lean
- where: proofs/OneCord.lean `fewest_cords` `pairs_cords` `cords_iff_closed` `Cord.trade`; research/motion/one_cord.md
- says: If some pairs of plates may not be in together and no three are forbidden pairwise, the fewest cords are the fewest plates that meet all forbidden pairs. So k separate pairs need exactly k cords. Cords that plates only pull on make exactly the rules that pulling a plate out never breaks.
- limits: The count is a known theorem (`threshold_cover` in known.md). Graphs with triangles are not covered.
- for: M bound
- needs: Motion

## index/lean.csv

OneCord,wedges_are cords_alike solids_need one_solid count_need count_one cords_iff_closed fewest_cords pairs_cords,Cords of fixed length are the same puzzle as rows of wedges in channels; one hidden part needs exactly one place for every largest legal setting of plates without side play; the fewest cords for forbidden pairs without triangles are the fewest plates that meet them all,Motion,M bound

## index/known.md

### threshold_cover
- cite: Chvatal and Hammer, Aggregation of inequalities in integer programming, Annals of Discrete Mathematics 1, 1977, 145-162, report STAN-CS-75-518, https://ftpmirror1.infania.net/sites/bitsavers/pdf/stanford/Stanford_CS_TR_Collection_2025-12-12/OCR/CS-TR-75-518-ocr.pdf
- says: The fewest linear inequalities whose solutions in zeros and ones are the sets without an edge of a graph are at most its number of vertices minus its largest set without an edge, with equality if it has no triangle (Theorem 3). Finding the number is NP-hard (Corollary 3B).
- read: statements in a summary of the report
- gives: The fewest cords for rules about pairs. A Lean proof of the case without triangles is in proofs/OneCord.lean.
- use: Count cords, or show that a rule needs many.
- for: M bound
- where: research/motion/one_cord.md

### drawer_band
- cite: Westwinkel, Flexible anti-tipping mechanism, US patent 5062678, 1991, https://patents.google.com/patent/US5062678
- says: A band of fixed length runs past all drawers of a cabinet. Its slack is enough for one open drawer.
- read: summary of the patent
- gives: A built cord that counts to one.
- use: A model for printing one cord through many plates.
- for: M example
- where: research/motion/one_cord.md

## index/dead_ends.md

### plain_blocks_count
- tried: Count to k with plain blocks in a channel of total gap k and plates that push between them at fixed spots.
- why: For k at least 2, if every two plates fit together then all of them fit. The blocks between never refuse a third plate because two others are in.
- where: research/motion/one_cord.md
- instead: Give the tips side play along the channel, or use hidden parts that carry the count.
- for: M

## research/open_questions.md

| [Hidden parts that replace a cord](motion/one_cord.md) | For at most k of n plates, m hidden parts with q places need q^m at least n choose k. One part reaches this. Groups come within a factor of about two for half of the plates and large q. | (M bound) Find the fewest hidden parts with three places for two of four plates. |

## index/plain_words.md

- cord, string, band, slack, count, at most, drawers: cords_are_wedges cord_against_solids fewest_cords threshold_cover drawer_band plain_blocks_count
