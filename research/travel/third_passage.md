# A third passage turns a tiny price change into an integer signal

A [two-opening comparison](../gates/two_passages.md) can hide a real difference from every whole-number budget. Add a third passage with **the same shape** as the other two. A player can now repeat exactly the part of the motion where a difference occurs.

**Result.** For three congruent full-dimensional rational polytope openings in each device, even eventual agreement of anonymous solution counts at integer budgets is undecidable. Corresponding shapes are nested by adding one inequality in each opening. The number of sliders may grow. We use the same unit travel prices and the same unrestricted reversible crossing model. An integer budget rounds only the final acceptance decision.

## A reset obtained by translation

Let $A,B$ be the two openings of the counter construction, in either device. The vector $v=(3,\ldots,3,2)$ is the coordinatewise maximum of $A$, attained there by taking $x=p=0$ and tag two. Use the three openings

$$
R=A,\qquad A'=v+A,\qquad B'=v+B.
$$

Enlarge the common slider box to $[0,7]^{2m+1}$. Both shifted openings are strictly above $v$ in every coordinate. They are separated from each other by their tags. Shape congruence and inclusion of the smaller version in the larger survive. In what follows denote the shifted labels by A and B.

Separate any reduced word $w$ at its R visits into nonempty runs $b$ over A and B. Let $s(b)$ be the old minimum **slider** bill from and back to zero. Except for R alone, the exact bill is

$$
T(w)=|w|+2+2\|v\|_1+\sum_b s(b).
$$

Indeed an internal R visit at $z\le v$ costs $\|x\|_1+\|y\|_1+2\|v-z\|_1$ between $v+x$ and $v+y$. It is cheapest at $z=v$. Going from global zero to the first shifted pose costs $\|v\|_1+\|x\|_1$, even with an initial R visit. The other end is identical. Within a run translation preserves distances. Hence the run minima are independent and can be attained simultaneously. R alone has the old singleton A bill.

## Amplifying either parity

If the machine never halts, the two orbits coincide. The [odd and even pricing formulas](../gates/two_passages.md#even-blocks-between-two-resets) give equality on **every run**, including internal even runs. The singleton R bills also agree. This check matters because players may use R anywhere.

On a halt there exists a run $b$ with a strict increase $\delta>0$. Nesting prevents any compensating decrease on any route. With $2j$ copies of $b$ separated by single R visits, the length is $2j(|b|+1)-1$, always odd. The increase is exactly $2j\delta$. Thus for any requested number of consecutive integer budgets, take $j$ so large that the gap exceeds that number plus one. Starting just above the cheaper bill, the same route distinguishes the devices on the entire interval. These intervals start arbitrarily late since the rail charge tends to infinity.

At each such budget only finitely many words fit. The cheaper device has every affordable word of the other and at least one more. By the [component theorem](../gates/convex_words.md), the counts differ, even for an observer unable to name the routes. An algorithm for eventual equality would decide whether the machine halts. The argument also rules out a decision procedure for a bounded absolute gap across all routes.

The same construction works after putting all openings inside a unit cube by a common positive rational scaling of the sliders. This changes the number of repetitions required. The [extra labels in the simplex construction](../gates/orbit_gate.md) serve a different purpose, allowing a fixed shape and changes of position alone.

## Lean scope

[ResetPrice](../../proofs/ResetPrice.lean) checks splitting at R, validity of nonempty runs, price comparison with a common extra charge, reduced repetition of either parity, and the odd length and growing gap. It proves separate lower and attainment lemmas for travel in one coordinate by splitting the variation into layers above and below the reset level. Integer arithmetic applies after clearing denominators for a fixed rational witness. There is no uniform denominator assumption in the geometric argument. The singleton R comparison, passage from coordinate estimates to a simultaneous optimum, compiler and continuous model are mathematical steps outside this file. The [conditional transfer](../gates/orbit_formal.md) treats the counting and computability implications separately.

The third opening supplies an explicit reset. A [different two-opening construction](../gates/two_integer.md) proves integer-budget hardness by retaining a penalty from a failed step instead. The rapid decay in the original two-opening proof is specific to that construction. No tolerance or measurement accuracy for real parts is claimed.
