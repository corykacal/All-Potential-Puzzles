# Filing for research/travel/two_sliders.md

Files: research/travel/two_sliders.md, proofs/TwoSliders.lean (about 45 seconds), lab/test_two_sliders.py (about 10 seconds, needs lab/route_rates.py and lab/convex_words.py).

## research/open_questions.md

The question is settled: two sliders per device suffice. Replace the row "Handles for an unattained rate" in "Travel meters and infinite tests" by

| [Smallest devices with an unattained rate](travel/two_sliders.md) | Two sliders per device and six integral triangles at unit prices have an irrational optimal difference that no periodic route attains. Lean checks the strict bound and its approach for a version with optimum exactly 100 on all laps. The device with the larger bill needs two sliders. With [three sliders](travel/price_handles.md) three openings suffice, and [fewer than three never do](travel/price_gap.md). | (cost) Can the cheaper device have one slider? Its price is then a sum of local charges at the visits. Let the dearer device carry the irrational rotation and minimize it separately. Then look for fewer than six openings with two sliders. |

## research/travel/price_handles.md

In the paragraph after the theorem replace "The general minimum is now **two or three**." by

The general minimum is **two**, by a [different planar design with six openings](two_sliders.md).

At the end of the section "Why the same orbit cannot simply be flattened" add

The [six-opening design](two_sliders.md) evades it with segments that grow from six different points, the corners of two squares with a common side.

## index/theorems.md

Nothing. The result does not serve the universal goal.

## research/families.csv

two_sliders,An unattained rate with two sliders,travel/two_sliders.md,Proof of theorem 1,motion,six integral triangular openings per device,cross in reduced order,limiting travel difference,force all periodic streams to be suboptimal,two sliders at unit prices,proof,optimum 100 or 100 plus log 2 over 2 log 6 is approached but attained by no periodic route and the rational version is checked in Lean on all laps,six openings are not claimed minimal and no mechanism or trial,price_handles price_gap route_rates
fold_dearer,One slider on the dearer device forces a short optimal lap,travel/two_sliders.md,One slider is not enough for the dearer device,motion,disjoint intervals against any convex openings,cross in reduced order,limiting travel difference,find an optimal lap,length of the lap,proof,some lap that walks up through at most k openings and back is optimal so its length is at most 2(k-1),says nothing if the cheaper device has one slider,two_sliders price_handles

## index/lean.csv

TwoSliders,never nearly dear_apart cheap_apart,On two planar devices with six triangular openings every lap has price difference below 100 per crossing and arbitrarily long laps come within 20 in total of it,,cost

## index/known.md

Nothing.

## index/dead_ends.md

### one_slider_dearer
- tried: Realize an irrational or unattained best price difference with one slider on the device that has the larger bill.
- why: On a line that bill is a sum over the monotone pieces between turns. Walking the best piece forth and back is at least as good, so a lap of length at most 2(k-1) is optimal for k openings.
- where: research/travel/two_sliders.md, theorem 2
- instead: Two sliders on the dearer device. They suffice by theorem 1 of the same note.
- for: cost
