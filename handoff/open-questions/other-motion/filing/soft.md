# Filing for string, wire, bending parts, hinges and paper together

## index/theorems.md

### soft_parts_bridge
- status: written
- where: research/motion/soft_parts.md; proofs/FlexiblePart.lean `merged_alike` `fewest_states`; proofs/PlatesOnRods.lean `box_iff_undoable`; proofs/UniversalPuzzle.lean `machine_iff_undoable`
- says: A mechanism that plays like one with finitely many states and in which each step can be taken back plays like a closed box of sliding blocks without a latch, with equal numbers of visible changes. So cords, threads and bendy strips of finite length, closed rings on a bar, hinged parts and the pinch flexes of a hexaflexagon add no new kind of puzzle.
- limits: The step between the Lean files is written only. It holds for the stated models and gives no good bound on the number of blocks. For a thick rope it holds for a finite mechanism next to the rope.
- for: M limit
- needs: plates_on_rods hidden_part_price universal_puzzle_lean

## index/plain_words.md

- string, rope, cord, wire, bend, hinge, lever, paper, fold, soft: soft_parts_bridge
