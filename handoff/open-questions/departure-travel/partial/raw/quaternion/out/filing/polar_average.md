# Filing text for the exact price of quaternionic frames

## research/open_questions.md, section "Exact departure and affordable paths"

Delete the row "Price of repeatable quaternionic frames". Reason: the exact factor is 15π/32, so the average over polar frames is sharp, and no single request attains it. Proof in research/travel/polar_average.md. What remains is the number of arcs, which the replacement row for the globe in filing/frame_exact.md already asks. That row can name both prices if its first two cells end with "and, for the [quaternionic frame](travel/polar_average.md), exactly 15π/32".

## research/travel/frame_price.md, table at the top

Replace the second row of the table by:

| Unit four-sphere, quaternionic frame in $\mathrm{Sp}(2)$ | $15\pi/32$, [proved later](polar_average.md) | $15\pi/32<1.4727$ |

## research/README.md, row "How tight is the price of steering a frame?"

| How tight is the price of steering a frame? | [Exactly 15π/32 for the quaternionic frame](travel/polar_average.md) and [exactly 1.32269 for the globe](travel/frame_exact.md) |

If research/travel/frame_exact.md is not filed, link [the globe estimates](travel/frame_price.md) in the second half.

## research/families.csv

polar_average,Exact travel price of a quaternionic frame,travel/polar_average.md,One real plane for a whole circle,motion,quaternionic frames over the four sphere,follow a path known in advance,repeat poses on returns,minimize uniform worst case length,travel factor,proof,the worst factor is exactly fifteen pi over thirty two and pi over two for an SU(2) frame over the two sphere,rectifiable paths in normalized metrics and never attained by one request but no bound on the number of arcs,frame_price spine_travel globe_control

In the row frame_price the limit field can end with "exact constants in polar_average and frame_exact".

## index/lean.csv

HalfTurnLoop,loop average,A labelled loop that returns to the opposite label costs at least half a turn and so does the average over copies of the loop,,cost

## index/known.md

No entry.

## index/dead_ends.md

### great_circles_only
- tried: Prove the exact travel price of a quaternionic frame from great circles alone, with the known law of the discrepancy between antipodes.
- why: The polar labels are not stationary among labellings with the same antipodal law, so the relaxed minimum lies strictly below 15π/32.
- where: research/travel/polar_average.md
- instead: Use circles of every size. One real plane of the quaternionic plane serves each circle and gives half a turn per lap.
- for: cost
