# Filing text for the exact price of quaternionic frames

## research/open_questions.md, section "Exact departure and affordable paths"

Delete the row "Price of repeatable quaternionic frames". Reason: the exact factor is 15π/32, so the average over polar frames is sharp. Proof in research/travel/polar_average.md.

If a remaining question is wanted in its place:

| [A single hardest route for a quaternionic frame](travel/polar_average.md) | The worst travel factor with advance notice over the four-sphere is exactly 15π/32. Finite tours of circular arcs approach it. | (cost) Does one request attain the value? Bound the number of arcs needed to force a factor within ε of it. |

## research/travel/frame_price.md, table at the top

Replace the second row of the table by:

| Unit four-sphere, quaternionic frame in $\mathrm{Sp}(2)$ | $15\pi/32$, [proved later](polar_average.md) | $15\pi/32<1.4727$ |

## research/README.md, row "How tight is the price of steering a frame?"

| How tight is the price of steering a frame? | [Exactly 15π/32 for the quaternionic frame](travel/polar_average.md) and [estimates for the globe](travel/frame_price.md) |

## research/families.csv

polar_average,Exact travel price of a quaternionic frame,travel/polar_average.md,One real plane for a whole circle,motion,quaternionic frames over the four sphere,follow a path known in advance,repeat poses on returns,minimize uniform worst case length,travel factor,proof,the worst factor is exactly fifteen pi over thirty two and pi over two for an SU(2) frame over the two sphere,rectifiable paths in normalized metrics with no bound on the number of arcs and attainment by one request open,frame_price spine_travel globe_control

In the row frame_price the limit field can end with "quaternionic constant settled in polar_average and globe constant still unknown".

## index/lean.csv

HalfTurnLoop,loop average,A labelled loop that returns to the opposite label costs at least half a turn and so does the average over copies of the loop,,

## index/known.md

No entry.

## index/dead_ends.md

### great_circles_only
- tried: Prove the exact travel price of a quaternionic frame from great circles alone, with the known law of the discrepancy between antipodes.
- why: The polar frame is not stationary for that relaxed problem. On a great circle at inclination e the sum of the slopes at opposite points would have to be constant, and it is not. So those tests alone stop strictly below 15π/32.
- where: research/travel/polar_average.md
- instead: Use circles of every size. One real plane of the quaternionic plane serves each circle and gives half a turn per lap.
- for: M
