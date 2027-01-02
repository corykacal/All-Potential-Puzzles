# Filing for "Explicit hard menus" (cube_dial)

## (a) Replacement row for research/open_questions.md, section "Extremal constructions"

| [Explicit hard menus](spaces/cube_dial.md) | A numerical menu of D orders takes order D^(1/3) stages. Almost all permutations need order √D stages plus permanent rows even at arbitrary precision. With few permanent rows almost all need order D^(2/3) stages ([trade-off](spaces/rearranged_dial.md#a-stagerow-trade-off-in-the-count)). [Bit reversal and every digit-rearranged or additive-order list](spaces/rearranged_dial.md) cost 3·2^⌈L/3⌉ + 21 stages and 739 rows, so these explicit candidates fail. Forster-type sign rank is useless: every comparison matrix has sign rank two. With free order labels every list costs order D^(1/3). | (bound) Test multiplication by a unit modulo D with carry copies of one line, and inner-product swap lists against nilpotent-group gadgets. A proof must bound which exponents a presentation on n stages can attach to optional faces. |

Add to "Avoid reopening these narrower cases":

- [Bit reversal and digit-rearranged cube dials](spaces/rearranged_dial.md) are interval dials with 21 + r_A + r_B + r_C stages and 739 permanent rows. Comparison matrices of lists have sign rank two, so spectral sign-rank bounds cannot give an explicit hard list.

## (b) Rows

index/lean.csv: none (no Lean file).

research/families.csv:

rearranged_dial,Rearranged digits stay cheap,spaces/rearranged_dial.md,Rearranged cube dials,motion,finite stage housing,change two travel caps,order of a marked lap,offer a prescribed explicit list,stages plus fixed rows,proof and finite check,bit reversal and every digit-rearranged or additive-order list costs 21+rA+rB+rC stages and 739 rows and comparison matrices have sign rank two,no explicit list above exponent one third and no reduction to a standard open problem,cube_dial dial_permutation
dial_tradeoff,Stages against permanent rows in the permutation count,spaces/rearranged_dial.md,A stage–row trade-off in the count,motion,finite stage housing,move two caps with the first nondecreasing,order of a marked triangular lap,realize a prescribed permutation,stages and fixed rows separately,proof,almost every list needs cD^(2/3) stages unless it has cD^(1/3)/log D permanent rows,no matching upper bound with bounded rows,dial_permutation cube_dial

## (c) index/known.md and index/dead_ends.md

known.md:

### forster_sign_rank
- cite: Forster, A linear lower bound on the unbounded error probabilistic communication complexity, J. Comput. Syst. Sci. 65 (2002), https://doi.org/10.1016/S0022-0000(02)00019-3
- says: An N x N sign matrix has sign rank at least N divided by its spectral norm. Hadamard matrices have sign rank at least sqrt N.
- gives: Nothing for prescribed dial lists: every comparison matrix of a list has sign rank two. Would need a matrix with two independent index sets, which a device does not supply.
- for: bound
- read: standard statement, not reread
- where: research/spaces/rearranged_dial.md

### sumset_orders
- cite: Fredman, How good is the information theory bound in sorting?, Theoret. Comput. Sci. 1 (1976); summary at https://en.wikipedia.org/wiki/X_%2B_Y_sorting
- says: The number of sorted orders of X+Y is small (polynomial to the power n), far below (n^2)!.
- gives: The additive-order lists offered cheaply by rearranged cube dials form a tiny family; they cannot be the whole story of the count.
- for: bound
- read: secondary
- where: research/spaces/rearranged_dial.md

dead_ends.md:

### forster_comparison_matrix
- tried: Lower-bound the cost of an explicit prescribed dial list (bit reversal, Paley or inner-product orders) by Forster's spectral bound on its comparison matrix.
- why: sign(pi(a) - pi(b) + 1/2) is the sign of a rank-two matrix for every list, so the bound is a constant. Order dimension of a single list is at most two for the same reason.
- where: research/spaces/rearranged_dial.md
- instead: An explicit bound must analyze which exponents a presentation on n stages attaches to optional faces.
- for: bound

### bit_reversal_hard_list
- tried: Use bit reversal (or any digit rearrangement) as an explicit list needing more than D^(1/3) stages.
- why: Permuting each line's digit weights and the stride assignment in the cube dial offers it with 21 + rA + rB + rC stages and 739 rows.
- where: research/spaces/rearranged_dial.md; lab/test_rearranged_dial.py
- instead: Candidates must defeat all additive-order lists, e.g. modular multiplication or inner-product swaps (unchecked).
- for: bound

### label_only_argument
- tried: Prove an explicit dial bound from inclusions of supports, antichains and divisibility alone.
- why: With any divisibility-antitone labelling of complexes, the cube dial realizes every list at cost 3r + 21 + 739.
- where: research/spaces/rearranged_dial.md#routes-that-give-nothing
- for: bound

## (d) Out-of-date sentences

research/spaces/cube_dial.md, last line: "The counting argument does not give an explicit permutation family requiring the worst-case size."
Still true; add: "Bit reversal and all digit-rearranged cube dials are cheap; see rearranged_dial.md."

research/open_questions.md row "Explicit hard menus", next test: "Find a polynomial-time explicit family attaining the square root lower bound. Try to force many independently specified upper-half orders, which cannot share a forward rank." Replace by the row in (a).
