# A puzzle needs hollow space

**If the assembled parts fill a cube or a block, the first group that comes off comes off in one move.** So a puzzle that asks for more than one move before anything comes off has hollow space inside, or a shape with dents. One hollow cube is enough for a long wait once there are three parts.

A move slides a group of parts any distance in one direction. The level is the least number of moves until the first group is off.

## No hollow, one pull

**Theorem 1 (Lean, `one_pull` and `level_one` in [NoHollow.lean](../../proofs/NoHollow.lean)).** Suppose that the assembled shape has no gap on any line along an axis. If a group can step by one cube, it can slide on in the same direction until it is off. If the puzzle can be taken apart at all, its level is one.

*Proof.* Take a line along the axis of the step. Its filled cubes follow each other without a gap. If a cube of the group had a cube of another part in front of it, the step would push one into the other. So on every line the cubes of the group are the last ones, and nothing is in front of them. If the shape is filled and some play takes a group off, the first step of this play that changes anything is a step from home. $\square$

This is about the first stage only. When a group is gone, the rest has dents, and later levels can be large.

Chen and others remark this for convex shapes made of cubes ([Computational design of high-level interlocking puzzles](https://history.siggraph.org/?p=128475), 2022). No numbered proof was found.

**Check.** In the census of small puzzles ([README](../../lab/apart/README.md)) every filled shape with a part that can come off has level one.

## One hollow cube

**Theorem 2 (Lean, `two_parts_one_hole`).** Two parts fill a block except for one cube. If they come apart at all, they come apart in at most three moves.

**Three parts: no limit seen (computed).** `lab/apart/one_hole.py` builds a slider, a base and a lid that fill a block of 4m by 6 by 4 cubes except for one. The slider has m teeth, which zigzag through two rows. For m = 1, 2, 3, 4, 5 the exact level is 3, 5, 7, 9, 11, so 2m + 1. Without the hollow cube and with a flat lid the same design has level one for the lid, and the slider then needs 2m moves. A Lean proof for all m is half done (`partial/lean/ThreePartsOneHole.lean`).

## Plain blocks

Rectangular blocks without a frame never lock. They leave one at a time, each with one straight pull, all in the same direction. The proof and its history are in [Loose blocks](take_apart_prior.md#6-loose-blocks). It is written and not in Lean.

## Open

- How long can the level be for v hollow cubes in a block of fixed size?
- How long can the later stages of a filled block be? The design above gives 2m.
- Is there a class of shapes wider than blocks that always comes apart one part at a time?
