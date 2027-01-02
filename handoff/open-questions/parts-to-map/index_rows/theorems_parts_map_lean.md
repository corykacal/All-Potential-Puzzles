### parts_map_exact
- status: lean
- where: proofs/PartsMap.lean `joined_iff_chain` `search_exact` `search_finishes` `outer_blocks` `trust_region` `trust_blocks` `solids_apart` `legal_iff_map` `box_puzzle_decided`
- says: Cut the legal positions of every pair of parts into finitely many closed convex cells and call a choice of one cell for every pair a room. Two legal positions are joined by a continuous motion exactly when a chain of rooms with shared positions joins them. A search that changes one pair at a time stops and finds exactly the positions that can be reached. If the map only contains the legal space, a finished list of rooms without the goal still proves that no motion reaches the goal. If that is only known for small tilts, it is still a proof as long as all rooms in the list stay strictly below the tilt limit. For any finite number of parts made of boxes with whole corners that slide, in any number of axes, the legal space is exactly such a map of difference constraints, and a program written in the file answers exactly whether the goal can be reached.
- limits: Cells for parts that tilt or turn have to be supplied, with a reason why they contain the legal space or lie inside it. One system of coordinates, so large turns need several maps. The program is a slow reference. Loops, the number of moves and travel are not covered. The change of one pair has to be tested on the common part of two rooms, because two nonempty rooms need not touch.
- for: M T

### gap_steps_lean
- status: lean
- where: proofs/PartsMap.lean `joined_more` `joined_same` `critical_gap` `box_critical_gap` `steps_are_cycles` `worn_down`
- says: Move every face of every box of a sliding puzzle inward by a multiple of e. When e grows, ways only open, and they open at finitely many values. If two positions are legal at a small gap and joined only at a larger one, there is an exact smallest gap at which they are joined. It solves the equation gap + slack * e = 0, where gap and slack are the sums along one cycle of constraints of at most two rooms. If every box inside a part lies in a listed box, this is the same as wearing down the whole part with a cube.
- limits: Sliding boxes only, and every box has to keep a positive size. Start and goal are the same positions at every gap. The program in the file tests whole gaps and does not compute the smallest gap. No bound on the denominator.
- for: T
- needs: parts_map_exact
