# Certified motion for parts that slide and turn

**Draft. The statements below describe what [turns.py](../../lab/parts_map/turns.py) does. The proofs are short sketches and have had no second reading.**

Given solid parts with real gaps and two arrangements, the program answers *solved* with a motion, *blocked* with a proof, or *undecided* with the passage that stays open.

## Coordinates

The rotation of a loose part is a quaternion with one entry set to 1 and the three others between -1 and 1. Four such charts cover all rotations. They meet where two entries have size 1. Shifts are ordinary coordinates. A *cell* is a box of these six numbers for every loose part, together with a list of chosen separating features.

Two convex pieces have disjoint insides exactly when a face plane of one, or a plane along one edge of each, has them on opposite sides. This is the usual separating axis test for convex polyhedra. Multiplied by the squared lengths of the quaternions, each such condition is a polynomial. It is quadratic in the rotation of each part and linear in the shifts, and it has no rounding and no square root.

## The three answers

- **Outer map.** In a cell each condition is replaced by a linear one that every position with the condition satisfies, with an error allowance for the curved terms. If the linear program has no solution, the cell holds no legal position with these features. Splitting a pair into all its possible features keeps every legal position.
- **Blocked.** The leaves of the tree of cells that are joined to the start touch neither the goal nor the watched borders of the search box. Then no motion reaches the goal. The limit on tilt is proved this way and not assumed. See "The limit on tilt" in [the limits note](parts_to_map_limits.md) and `trust_region` in [PartsMap.lean](../../proofs/PartsMap.lean).
- **Solved.** A chain of straight pieces in these coordinates. Along a piece every condition is a polynomial in one variable. If all its Bernstein coefficients are at least zero, it is at least zero on the whole piece. So nothing is skipped between two samples.

The search uses floating point numbers. The checker in `turns.py` repeats every step of both answers with whole numbers.

## A bound for small tilts

For a tilt vector w with length t, a corner v moves to v + w × v + error, and the error is at most t²|v|/2 for every t. *Sketch.* Across the axis the rotation is multiplication by exp(it), and |exp(it) - 1 - it| ≤ t²/2. For a corner against a face that both turn, with tilts a and b, corner y₀ in the face's frame, change d of the shift and corner v in its own frame, the error is at most

|b|²|v|/2 + |a|(|d| + |b||v|) + |a|²(|y₀| + |d| + |b||v|)/2.

In 200,000 random cases it was never exceeded ([tilt_check.py](../../lit_shared/tilt_check.py)). With a tilt limit of 0.05 and a reach of 50 mm the first bound gives 0.06 mm, which is below the gaps of printed parts.

## What was measured

| Puzzle | Known on paper | Program |
|---|---|---|
| Bar 40 × 6 × 4 between plates 4.6 apart | Largest pitch a has 4 cos a + 40 sin a = 4.6 | solved at 0.98 of it, blocked at 1.02 of it, both checked |
| Double pyramid with tips 10 from its middle turns round in a box 15 × 8 × H, half sizes | needs H ≥ 6 | solved at 6.01, 6.1, 6.5 and 8, checked. Undecided after 45 s at 5.9 and at 5.0 |

## Open

- Below the threshold the double pyramid is not blocked in 45 s. Blocking needs many cells, because a diagonal pose is excluded only by a few hundredths of the size.
- Only one loose part has been tried. The program can be compiled for more.
- The bar of the [punched card](punched_card.md), a part that passes a hole only by tilting, and a plate in a groove were planned and not run.
- `--gap` in the help text of `turns.py` is not written yet.
