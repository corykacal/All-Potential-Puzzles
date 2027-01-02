# Filing for research/departure/shared_bounds.md

Files: research/departure/shared_bounds.md, proofs/SharedBounds.lean (a few seconds), lab/slider_pool.py, lab/test_slider_pool.py (about half a minute).

## research/open_questions.md

The bound drops from twelve to ten and both suggestions in the row are answered. Replace the row "How many hidden sliders for all short paths?" in "Exact departure and affordable paths" by

| [How many hidden sliders for all short paths?](departure/shared_bounds.md) | One fixed device traces every path of total coordinate variation at most one in the unit square with ten hidden sliders, preserving order up to timing changes. The two outputs share one bound on each side, and the same pattern of readers and bounds cannot do with fewer. The [diagonal family](departure/slider_pause.md) needs at least six. Six suffice when horizontal and vertical plateaus are placed independently but stay apart. | (D bound) Do corners force a seventh hidden slider? Take paths with one corner at an arbitrary point between two diagonal pieces. By theorem 2 of the note, plateaus that keep common progress between them cannot help. |

## research/departure/escape_gap.md

In the section "Allowing arbitrary coordinate pauses" replace "The bound here is an upper bound." by

The bound here is an upper bound. [Sharing one bound per side](shared_bounds.md) lowers twelve to ten, and $6p$ to $5p$ for even $p$.

## index/theorems.md

Nothing. The result does not serve the universal goal.

## research/families.csv

shared_bounds,All short paths with ten hidden sliders,departure/shared_bounds.md,No legal pose shows a wrong reading,motion,one pin and two direct readings with four readers and six bounds,move sliders with pauses,visible path,trace every path of variation at most one,hidden sliders,proof,ten suffice because one bound per side serves both outputs in opposite directions and 5p suffice for an even number p of outputs,between six and ten for two outputs and Lean covers only the soundness of the pair tests,escape_gap slider_pause
plateau_clock,Independent plateaus with six hidden sliders,departure/shared_bounds.md,Proof of theorem 2,motion,compact family of plane curves with a clock that stops on every plateau,move sliders with pauses,visible path,trace every curve of the family,hidden sliders,proof,exactly six for horizontal and vertical plateaus of independent places and lengths kept apart by common progress,corners and plateaus without common progress between them are excluded,shared_bounds escape_gap slider_pause
bound_patterns,Readers and bounds stop at ten,departure/shared_bounds.md,Theorem 3: this pattern of parts stops at ten,motion,two readers per output and any pattern of at most five bounds,open bounds during pauses,pinned curve,find a legal pose with a wrong reading,bounds,proof,every such pattern has a finite system with a false legal pose,says nothing about devices with other parts or extra relations between settings,shared_bounds escape_gap

## index/lean.csv

SharedBounds,sound complete,Two outputs with ten hidden sliders tested only in pairs always show one time of the pinned setting when each own bound leaves first and the shared bound moves opposite ways for the two outputs,,D bound

## index/known.md

Nothing. No earlier result on the number of hidden coordinates for tracing a family of curves was found.

## index/dead_ends.md

### fewer_shared_bounds
- tried: Save more hidden sliders in the device for all short paths by letting readers share bounds in some other way, with two readers for each output.
- why: With at most five bounds some reader has no bound of its own, or has at most one bound that stays shut while the other reader of its output pauses. Either way a finite system of settings has a legal pose with a wrong reading. Sharing with both outputs moving the bound the same way, or with the shared bound leaving first, also fails.
- where: research/departure/shared_bounds.md, theorem 3; lab/test_slider_pool.py
- instead: The pattern with six bounds of the same note. Below ten hidden sliders another kind of part is needed.
- for: D bound

### plateaus_raise_six
- tried: Force a seventh hidden slider with horizontal and vertical plateaus of independent places and lengths.
- why: If some common progress of both outputs separates the plateaus, a clock that stands still on every plateau lets six hidden sliders trace the whole family.
- where: research/departure/shared_bounds.md, theorem 2
- instead: Test paths with corners, where a horizontal and a vertical piece meet.
- for: D bound
