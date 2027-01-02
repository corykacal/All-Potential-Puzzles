# Filing text for the number of arcs and for the second reading of the exact price

Files: research/travel/arc_number.md, research/travel/polar_average_review.md, lab/arc_number.py, lab/test_arc_number.py, proofs/PlaneLabels.lean. They belong together with the files of polar_average.

## research/open_questions.md, section "Exact departure and affordable paths"

One row in place of both "Price of repeatable quaternionic frames" and "Cost of steering a globe":

| [Arcs needed to force the price of a frame](travel/arc_number.md) | With advance notice the worst factors are exactly [15π/32 for the quaternionic frame](travel/polar_average.md) and [1.32269... for the globe](travel/frame_exact.md). No single route attains them and the number of arcs that forces a factor within ε tends to infinity. No rate is known. | (cost) Give an explicit finite collection of arcs with a certified factor above 1.18 for the globe or above √2 for the quaternionic frame. Then bound the number of arcs from above and below as a function of ε. |

If research/travel/frame_exact.md is not filed, keep the globe row and name only the quaternionic price here.

## research/families.csv

arc_number,No fixed number of arcs forces the price of a frame,travel/arc_number.md,Balance,motion,quaternionic and complex frames and the globe,follow a path known in advance,repeat poses on returns,find the routes that force the worst factor,travel factor and number of circular arcs,proof,every single route and every family of tours with boundedly many arcs stays strictly below the average cost of polar frames,no rate for the gap and no second reading,polar_average frame_exact frame_price

## index/lean.csv

PlaneLabels,turn lap one_label,Over any ring without zero divisors a frame vector that comes back over a reversed plane vector has the opposite label so any choice of frames along a closed loop costs at least half a turn,,cost

## research/travel/frame_exact.md, section "What remains open"

Replace "It is not shown whether a single finite tour can cost exactly $V$." by:

No single tour costs the full factor $V$, and the number of arcs tends to infinity as the forced factor approaches $V$, see [No fixed number of arcs forces the full price of a frame](arc_number.md).

## index/theorems.md, index/known.md, index/dead_ends.md

No entry from this note.
