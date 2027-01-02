# Lines for the index files

`rows/four_labels.md` holds the complete set for that question. The lines below cover the others. Rows for `research/families.csv` and links in `research/README.md` still have to be written for them.

## index/lean.csv

HiddenBar,remove_hidden one_other_bar hold_off fewer_bars no_longer_lock,A hidden bar with two positions can be taken out of an exact machine with at least two other bars,PairGates,M
IdleLoop,meet three_regions idle_loop idle_bars idle_or,A rule that allows seven of the eight settings of three switches forces a closed play that cannot be shrunk in every pairwise machine,PairGates StepGraphs Unwind UnwindBars,M
SafeMoves,greedy corner_moves two_place_moves same_kind no_lock,With medians every helpful move starts a shortest play and this covers corner contacts and two-position bars,PairGates LongPlays StepGraphs Unwind UnwindBars,M
StudBounds,hall stud_bound lock_studs alike_studs,Lower bounds on the number of colliding pairs of positions in locks without hidden bars,PairGates,M bound
SubdivisionSafe,subdivision_adds_nothing peeks_add_nothing,Cutting every band of tracks into shorter steps never separates a family of mechanisms from a track,,O
SubdivisionFirst,stacks_iff first_arrival_subdivision,Two stacks of tracks compare the same before and after every band is cut and first arrivals are enough for strict stacks,SubdivisionSafe,O
ComparableStarts,smallest_has_no_blocks exception_has_no_parts exception_pad,A smallest order that forces comparable starts has no proper block,,bound
SixSliders,six_and_four,Two five-opening boxes that first differ at seven crossings need six and four sliders,BoxReadings,cost
DelayedPair,early late differ,Six and four sliders are enough for such a pair,BoxReadings,cost
RankLift,lift_iff no_lift,Profiles on at most five labels lift exactly when the counts fit and regular levels alone do not suffice,,cost
RoundPrice,certified price_le,A script with enough repeated rounds fixes the price of a blind tilt board for all larger budgets,CornerSlope,cost
TiltCube,lift park staged half_sum win_needs_wall one_home_before deep_is_two_tips,How three balls on one cube are coupled by common tips,,example

## index/dead_ends.md

### unequal_rounds_for_tilt_price
- tried: Lower the constant C of a three-dimensional blind tilt board by repeating a list that uses one axis twice.
- why: Such a list costs four calls for each further loss instead of three. An experimental search reported savings on five boards. They were an error of that search, and replaying the scripts and a separate breadth-first search refute them.
- where: research/tilt/round_price.md
- instead: Repeat rounds that use each axis once. `certified` in RoundPrice.lean then fixes the price.
- for: cost

### lifting_by_averaging
- tried: Prove that rank profiles always lift from regular levels and averaging over chains alone.
- why: A ten-element order with regular levels and the same symmetry between chains has a list that passes every count and does not lift (`no_lift`).
- where: research/spaces/profile_lifting.md
- instead: Use more of the structure of sets, such as connected levels.
- for: cost
