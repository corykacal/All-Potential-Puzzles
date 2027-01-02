# Second reading of the first change beyond one pose, part one

This is a reading of Theorem 1 and Proposition 2 of [the first change beyond one pose](fold_beyond.md), from the definitions in [the low bridge](fold_budget.md). Both hold. Theorems 3 and 4 and the computation on three passes were not checked.

Status:

- Theorem 1, including the full turn at half-budget $\pi$: reviewed, no repair needed.
- Proposition 2: reviewed, no repair needed.
- Theorem 3, Theorem 4, the section on higher families and the Lean file: unchecked here.

## Theorem 1, step by step

| Step | Verdict | What was checked |
|---|---|---|
| Inequality (1), the cheapest bend | Holds | The identity, and that merging bends one pair at a time needs only partial sums at most $\pi$. |
| Final angles are zero below $\pi$, and $\lvert\theta(t)\rvert\le b$ | Holds | A nonzero final angle alone costs $2\pi$. |
| Backward drop at most $b-\alpha<2C$, then the rail argument | Holds | The same constant works for all budgets up to a fixed bound, so the maps commute with inclusions. |
| From poses to directions | Holds | The radial derivative is $\sum\lvert y_i\rvert\ell_i\sin(r\lvert y_i\rvert)>0$ for $0<r<\pi$. |
| The flow leaves each face at once at its boundary and raises the lowering | Holds | $\sum g_i(g_i-\bar g)=\sum(g_i-\bar g)^2$, and $\bar g>0$ since some bend lies strictly between $0$ and $\pi$. |
| At most one rest point | Holds | If one link is past horizontal it is strictly the shortest. The tangent is superadditive below $\pi/2$, so $S$ falls wherever it is below $\pi$. The same uniqueness follows from the bordered second derivative: the rest point is a strict local minimum because $\sum\tan u_i<0$. |
| Strict growth of $m_I$ in $b$ and strict decrease in $I$ | Holds | Scaling the minimizer, and a transfer to a zero coordinate. |
| Pushing failing faces to the boundary | Holds | The exit time is continuous because facets are met at nonzero speed. Passing faces contain no failing face. |
| Persistence formula on the longer range | Holds | It needs only closed faces, strict thresholds and replacement by a longer link. Lowering grows with length for every bend between $0$ and $\pi$. |
| The full turn | Holds | The two linear conditions on the curve were derived again. The set is a product of two convex sets. |

What Theorem 1 does not say is what happens at $b=\pi$ to the solutions with final angles zero. Proposition 3 of [the note on short last links](fold_tip_over.md) shows that they keep their type if no set of links is admitted exactly at $\pi$.

## Proposition 2

Holds. All bar directions and the upward direction lie strictly inside one half-plane, so no nonnegative combination vanishes. At most one link is past horizontal, so the highest joint is the tip or the joint just before that link, which is at least $\ell_n\ge a$ below the full height. The condition $\ell_n\ge a$ cannot be dropped for a statement about the whole arm. [The note on short last links](fold_tip_over.md) treats $\ell_n<a$ and finds additional changes below $\pi$.

## Checks by program

[test_fold_tip_over.py](../../lab/test_fold_tip_over.py) lists all timed lattice plays of two-link arms, with reversals, and counts components at the half-budgets $\pi/4$, $\pi/2$, $3\pi/4$ and $\pi$. The counts agree with Theorem 1 in three examples, including exactly one additional component for each link and direction of a full turn at $\pi$. For three links the ranks predicted by the complexes agree with those on a triangulated sphere of directions for at least 25 random arms. The unique lowest point was compared with a grid for 200 random pairs and triples of links and budgets up to just below $\pi$.

## Not checked

- Theorem 3 (one link at every budget), including the use of CAT(0) geometry.
- Theorem 4 (any number of links, going back), all three parts.
- The collapses on a grid for two links and three passes.
- The statements and proofs in the Lean file.
