# Filing for frame_exact

Files: research/travel/frame_exact.md, research/travel/frame_exact_review.md, proofs/DiscPieces.lean, lab/frame_exact.py, lab/test_frame_exact.py, lab/frame_exact_interval.py, lab/test_frame_exact_interval.py. Nothing for index/theorems.md.

The partial/globe_review folder holds numerical tests that no proof uses. The review links to it. If research/travel/arc_number.md is filed too, its text on single tours goes beyond the open question row below, so merge the two rows.

## research/open_questions.md, replace the row "Cost of steering a globe"

| [Arcs needed to force the price of a globe](travel/frame_exact.md) | The worst total travel factor for repeatable rotation with [advance notice](departure/advance_control.md) is exactly 1.32269..., attained by a polar frame. For every smaller factor some closed tour of finitely many circular arcs costs more, but the proof passes through a limit and bounds no number of arcs. | (cost) Give an explicit finite collection of arcs with a certified factor above 1.18, then bound the number of arcs as a function of the gap to 1.32269. The disc-growing proof would have to be run on a finite arrangement of circles. |

## research/families.csv, new row

frame_exact,The exact price of steering a globe,travel/frame_exact.md,Step 4. Three cases,motion,ordinary frames on the two-sphere,follow a path known in advance,repeat poses on returns,minimize uniform worst case length,travel factor,proof,the worst total factor is exactly 1.32269 and equals the mean speed of a polar frame,reviewed proof using a theorem of Ignat with Lean for the disc counting only and no bound on the number of arcs,frame_price globe_control advance_control

## index/lean.csv, new row

DiscPieces,paid_least two_live paid_two jumps,Discs that grow in whole steps around charges and merge have together paid at least full pieces of the current size and one remainder when the payment is concave in the radius; two charged discs then pay at least twice the value at half the total radius,,cost

## research/families.csv, row frame_price

In the result field replace "globe cost between 1.1815 and 1.3228" by "globe cost between 1.1815 and 1.3228 which frame_exact makes exact".

## research/travel/frame_price.md, sentence to add after the table

The globe interval is closed in [The exact price of steering a globe](frame_exact.md): the upper bound is the exact value.

## research/README.md, replace the answer in the row "How tight is the price of steering a frame?"

[The globe costs exactly 1.32269](travel/frame_exact.md) ([review](travel/frame_exact_review.md)) and [quaternionic bounds within 0.65 percent](travel/frame_price.md)

## index/known.md, new entry

### minimal_connection
- cite: Ignat, The space BV(S²,S¹): minimal connection and optimal lifting, https://www.numdam.org/item/10.1016/j.anihpc.2004.07.003.pdf
- says: For a map of bounded variation from the sphere to the circle, the curl of its angular derivative, with shortest signed angles on the jump set, is 2π times a countable sum of differences of point masses whose distances have a finite sum (Theorem 1).
- read: definitions and statement of Theorem 1 and the outline of its proof, from the text of the paper
- gives: Frame fields with jumps still have integer defects. This is the one special outside theorem in the exact globe price, and the review derives it from standard facts.
- for: cost
- where: research/travel/frame_exact_review.md

## index/dead_ends.md, new entry

### rerouting_defects
- tried: Remove extra pairs of opposite defects from a frame field on the sphere by rerouting the flow along existing flow lines without raising its size anywhere.
- why: It works when the routing graph is a forest, up to one exceptional shape with three sinks around one source. With cycles, random small graphs with two or three sources already admit no such rerouting.
- where: research/travel/frame_exact.md
- instead: Grow and merge discs around the defects. Concavity of the disc cost makes every merge free.
- for: cost
