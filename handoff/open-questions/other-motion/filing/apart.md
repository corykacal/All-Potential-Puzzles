# Filing for take-apart puzzles

Two things to settle when this is filed together with `handoff/open-questions/take-apart/`. That folder has another `proofs/TakeApart.lean`, so one of the two needs a new name, for example `BarTakeApart.lean` for the file described here. And `take_out_families` and `never_back` are also proved in its `OutSets.lean` (`families_iff`, `single_families_iff`, `no_dead_end`). Make one entry of each and name both files in it.

## For index/theorems.md

### never_back
- status: lean
- where: proofs/TakeApart.lean `never_back` `only_in` `Kit.blocks` `must_go_back`; research/motion/take_apart.md
- says: In a puzzle of loose parts that only block each other, whatever could come out from the start can come out from every reached position without any part that is out going back in. If everything comes apart, every reachable position is built by only putting parts in. This holds for any shapes and motions, for turns, groups, inner places and hidden parts.
- limits: Every step must be reversible and a part that is out is taken away. A part that helps by being in, such as a pusher, a weight or a latch, breaks it, and `must_go_back` is an example.
- for: M limit

### take_apart
- status: lean
- where: proofs/TakeApart.lean `take_apart_iff` `leaves_iff` `out_first` `short` `no_wrong_move`; research/motion/take_apart.md; lab/bar_box.py
- says: A puzzle on the sets of n parts that are out, where a move takes one part out or puts one back, is shown by loose parts exactly when moves can be reversed and stay possible when more parts are out. Each one is a box with n straight bars, all connected unit-cube solids that slide. A shortest solution may first take out and then put back, and it has fewer than 2n moves. Some puzzles with n parts need 2n-1 (written).
- limits: In the box one bar moves at a time, all the way out or all the way home. Free play is proved in Lean only for parts that block in pairs in an abstract space. With hidden bars it has a written proof in research/apart/universal_take_apart.md. The proof uses 2^n lanes for each bar, and one for each way to become free is enough.
- for: M limit
- needs: never_back

### take_out_families
- status: lean
- where: proofs/TakeApart.lean `single_families` `union_families`; research/motion/take_apart.md
- says: The sets of parts that can come out without putting anything back are exactly the antimatroids when parts leave one by one, and exactly the families with the empty set and all unions when groups may leave together.
- limits: For groups the converse gives rules and no solids. `OutSets.lean` gives rules about pairs of parts.
- for: M
- needs: take_apart

## For index/lean.csv

TakeApart,take_apart_iff never_back only_in leaves_iff no_wrong_move out_first short single_families union_families pair_is must_go_back,"Parts that only block never have to go back in; the puzzles of n parts that leave one at a time are exactly those whose moves are reversible and stay possible when more parts are out; each is a box of n straight sliding bars with a house rule of one bar at a time; shortest solutions have fewer than 2n moves; the sets that come out without a return are exactly the antimatroids, or with groups the families closed under union; a part that pushes can force a return",Motion,M limit

## For index/known.md

### assembly_and_or
- cite: Goldwasser, Motwani, Complexity measures for assembly sequences, International Journal of Computational Geometry and Applications 9 (1999), https://cs.slu.edu/~goldwasser/publications/IJCGA1999.pdf
- says: When parts leave one after the other by given motions, a removal never invalidates another one and no removal is a mistake for finishing (Observations 2 and 3). Removing a key part in few steps is scheduling where a task waits for all or for one of several others (Theorems 6 and 7), and cheapest orders are hard to find.
- read: theorem statements through a summary of the full text
- gives: The one-by-one case of `never_back`. Which rule systems real parts can have is left open there.
- use: Cite for hardness of the shortest take-apart order.
- for: limit cost
- where: research/motion/take_apart.md

### burr_antimatroid
- cite: Eppstein, Parts assembly and the burr puzzle antimatroid (2008), https://11011110.github.io/blog/2008/12/02/parts-assembly-and.html
- says: The 24 states of a burr with six pieces form an antimatroid and no partial order describes them.
- read: a summary of the full post
- gives: An example of `take_out_families`. It does not say which antimatroids parts can make.
- use: A real burr for testing a program.
- for: example
- where: research/motion/take_apart.md

### antimatroid_rules
- cite: Dietrich, A circuit set characterization of antimatroids, Journal of Combinatorial Theory B 43 (1987), https://research.ibm.com/publications/a-circuit-set-characterization-of-antimatroids
- says: Antimatroids are described by their minimal blocking rules. The standard book is Korte, Lovász, Schrader, Greedoids (1991).
- read: secondary
- gives: The combinatorial side of `take_out_families`.
- use: The shortest list of rules for a given family.
- for: M
- where: research/motion/take_apart.md

## For index/dead_ends.md

### burr_forced_return
- tried: Find a burr in which a part that is out must go back in before the rest comes apart.
- why: Parts that only block never need this. The old moves can be played backward without the parts that are out.
- where: research/motion/take_apart.md
- instead: Add a part that helps while it is in, such as a pusher or a latch.
- for: M limit

## For research/open_questions.md

| [Take-apart bars in free play](motion/take_apart.md) | Every lawful take-apart puzzle is a box of straight bars when one bar moves at a time. Parts that block in pairs need no such rule, but they are not solids (`take_apart`). With hidden bars a written proof exists (research/apart/universal_take_apart.md). | (M) Without hidden bars: build two bars with two lanes each, where a bar blocks from every place inside the box. |

## For index/plain_words.md

- apart, take apart, burr, disassemble, remove, out: never_back take_apart take_out_families burr_antimatroid assembly_and_or
- dead, end, mistake, trap, undo, safe: add never_back burr_forced_return
