# One translated opening and an undecidable comparison

**Question.** Given two explicit devices and exact rational coordinates, can an algorithm always decide whether the same named crossing sequences are affordable at every travel budget?

**Result.** For the ideal gate model below the answer is no. This holds for **five disjoint full-dimensional rational simplex openings**, 174 nonnegative sliders, one rail, one meter and unit prices throughout. All five shapes are fixed. Four openings have fixed positions. Between the two devices only the fifth opening moves by a fixed translation. The variable input is its initial position. The same impossibility holds if the observer only counts connected families of solutions at integer budgets.

Every particular route remains a finite linear optimization problem. Every particular budget admits finite enumeration. The obstruction is to a terminating decision procedure for *all* routes and budgets across this input class.

This is a proposed mathematical reduction with independently tested small instances. [Lean checks](orbit_formal.md) cover separate parts of the argument. The complete reduction has not been mechanized or independently published. We make no priority claim. Later variations use [four translations of a single simplex](orbit_review.md) or [two openings with more general facets](two_integer.md).

## Motion and observation

Use the [convex crossing model](convex_words.md#model-and-test). A rail moves from zero to three. Other sliders start and finish at zero. All handles adjust freely in a sufficiently large closed nonnegative box except in the open strip between rail readings one and two, where their tuple must belong to one of the openings. Charge the total variation of every coordinate, including rail, switches and resets. Allow contact, simultaneous motion, pauses and arbitrary reversals. Each traversal of the strip is recorded by the opening it uses. Reduce by cancelling consecutive equal letters in pairs.

For a reduced odd word $w=i_1\ldots i_N$, its first affordable budget is

$$
 T(w)=N+2+\min_{p_t\in C_{i_t}}\sum_{t=0}^N\|p_{t+1}-p_t\|_1,\qquad p_0=p_{N+1}=0.
$$

This formula alone follows by sampling surviving traversals for the lower bound and changing settings on the strip boundaries for the upper bound. Each opening is compact and convex. The [continuous theorem](convex_words.md#reduction-to-the-convex-table) additionally identifies one contractible component per affordable reduced word. The labelled cost result uses only the minimum formula. The anonymous component result also uses the continuous theorem.

## Source problem and construction

Take a finite probabilistic automaton with $n$ states, $k$ symbols, rational initial probability row $\pi$, row-stochastic rational matrices $M_b$, output column $0\le f\le1$ and rational cutpoint $0<\lambda<1$. A string $b_1\ldots b_m$ passes when $\pi M_{b_1}\cdots M_{b_m}f>\lambda$. We test nonempty strings. If this were decidable we could handle the empty string separately by evaluating $\pi f$.

By [Rote, MFCS 2025, Table 1 and Theorem 1(d)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/LIPIcs.MFCS.2025.86/LIPIcs.MFCS.2025.86.pdf#page=2), emptiness is undecidable even with two fixed positive 28-state matrices, one accepting state, cutpoint $1/28$, and only the initial distribution variable. Our device uses these numbers as coefficients. Its motion is deterministic.

Use labels $S,A,D$ and one $X_b$ per symbol. In the first construction $S$ is a single pose. At each visit to any other opening choose a local row $x\ge0$ with $|x|=\sum_h x_h\le1$. Every visit has its own variable. Put $\alpha=1/8$ and $K=k+4$. There is one block of $n$ sliders per arrow in the table. The arrow specifies shared coordinates of two openings. The player can cross in either order.

| Arrow | Coordinates at tail | Coordinates at head |
|---|---|---|
| $S\to A$ | $\alpha\pi$ | $x_A$ |
| $A\to X_b$ | $\alpha x_A$ | $x_{X_b}$ |
| $X_b\to D$ | $\alpha x_{X_b}M_b$ | $x_D$ |
| $D\to A$ | $\alpha x_D$ | $x_A$ |

Each other opening is zero in that block. All outgoing blocks at an occurrence use its same local variable, as do all its incoming blocks. Use one more slider with reading

$$
 z_D=1+\alpha x_D(f-\lambda\mathbf1),\qquad
 z_S=1\ \text{in device 0},\quad z_S=1+\alpha\ \text{in device 1}.
$$

This slider is zero elsewhere. Finally give every label its own private slider, zero for all other labels. Set it to make the sum of all handle readings $K+|x|/2$ on each variable opening and $K$ on $S$. This private reading exceeds one. Indeed the other readings sum to at most $k+1+\alpha$ at $D$, $2+k\alpha$ at $A$, $1+\alpha$ at an $X_b$ and $1+2\alpha$ at $S$.

The poses are affine images of simplexes with rational vertices. Each variable appears unmodified in at least one input block, making that image injective. Private sliders separate the openings and exclude reset. The handle dimension is $(2k+2)n+k+4$, equal to 174 in the binary case. A common outer box $[0,K+3]$ per coordinate suffices throughout.

## Why arbitrary routes cannot cheat

In a reduced word join consecutive occurrences by the arrow of their labels when one exists, **regardless of temporal order**. Every $D,S$ adjacency is a test instead, and every other pair without an arrow contributes no shared coordinates. The dependency graph is a directed subgraph of an undirected path with no antiparallel pair. It has no directed cycle even when the same label appears many times.

Write $h(x,v)=\sum_j\min(x_j,v_j)$. By expanding every absolute difference of nonnegative numbers, half the handle bill minus $NK$ is exactly

$$
 \sum_{\text{variable visits }t}|x_t|/2
 -\sum_{\text{arrows }i\to j}h(x_j,v_i)
 -\sum_{\text{tests}}\min(z_D,z_S),
$$

where $v_i$ is the tail value in the arrow table. Each visit is charged on both sides, including resets. No private coordinate is shared across adjacent visits.

**Forcing lemma.** In any optimum a variable visit with just one incoming arrow has $x=v$ for its incoming value $v$. With no incoming arrow it has $x=0$.

Indeed use $v=0$ in the latter case. Replacing $x$ by $v$ is feasible since $|v|\le\alpha$. With all neighbors fixed, the excess before considering outgoing and test terms is

$$
 |x|/2-h(x,v)-(|v|/2-h(v,v))=\|x-v\|_1/2.
$$

Each remaining incident term changes by at most $\alpha\|x-v\|_1$. Taking a minimum with a constant cannot expand differences, multiplication by a row-stochastic matrix contracts the row $\ell^1$ norm weakly, and every entry of $f-\lambda\mathbf1$ has magnitude at most one. There are at most two such terms. Thus changing to $v$ saves at least $\|x-v\|_1/4$ in the displayed objective.

A visit receiving two arrows has no other incident term. It is a sink. For incoming values $v,u$ its unique optimum is the coordinatewise maximum, feasible since its mass is at most $2\alpha$. In each coordinate the function $s/2-\min(s,v_j)-\min(s,u_j)$ falls strictly until the larger input and rises strictly afterwards. These rules determine the entire optimum in dependency order. In particular the two designs optimize at the same local variables.

**Reading the test.** A $D$ touching $S$ has at most one incoming arrow. Trace it backwards. Every predecessor has an outgoing arrow on this path, hence at most one incoming arrow as well. Two-input sinks cannot feed a test. The trace ends at a zero variable or at $S$. From $S$ to the test it must spell
$$
 S\ (A\,X_{b_1}\,D)\cdots(A\,X_{b_m}\,D)\ S,\qquad m\ge1,
$$
in one direction along the word. Thus $x_D$ is zero or $\alpha^{3m}\pi M_{b_1}\cdots M_{b_m}$. This handles unfinished encodings, arbitrary reversals, two equal neighbors and multiple tests. No external filter restricts what the player can try.

## Equivalence and integer budgets

Raising $z_S$ while reducing its private slider by the same amount leaves every row sum unchanged. Since $z_D\le1+\alpha$, the exact savings are

$$
 T_0(w)-T_1(w)=2\alpha\sum_{D,S\ \text{contacts}}\max(0,x_D(f-\lambda\mathbf1)).
$$

All terms are nonnegative. If no nonempty string passes the cutpoint, every word has identical cost in both devices. Conversely any passing string of length $m$ gives the displayed route with a strict saving of $2\alpha^{3m+1}(\pi M_{b_1}\cdots M_{b_m}f-\lambda)$. If the length is even append $A$ after the last $S$. This preserves reduction and the test. Therefore a decision procedure would solve the source problem.

For a stronger witness concatenate copies at their common $S$, writing the meeting label only once. An even number of copies always gives an odd reduced word. The same positive saving occurs once per copy. Hence **the uniform additive discrepancy is either zero or unbounded**. Make the gap greater than one, then round the cheaper bill up to an integer. Device 1 admits the word at that limit and device 0 does not. No other word can disappear because the inequality always goes in the same direction. The rail bounds the number of affordable words at any fixed budget. Thus the anonymous component counts also differ at that integer budget.

Every proposed differing word can be checked exactly by rational linear programming. Consequently there can be no computable upper bound on the first distinguishing length in terms of the entire binary input size. The same applies to the first distinguishing integer budget for the anonymous problem. This strengthens the earlier [trial-only obstruction](long_returns.md#a-sharp-bound-when-the-tilt-is-known), which left explicit geometry available to a decision algorithm.

## Giving every opening interior

Write $d$ for the handle dimension. At each variable opening take the anchor $v$ at zero local input, along with the $n$ vertices from the coordinate unit rows. At $S$ use just its fixed point as anchor. Write $p$ for this label's private coordinate. At a variable opening reserve the $n$ coordinates of any one incoming block. At $S$ reserve none. For every unreserved coordinate $j$ add the vertex

$$
 v+e_p+\tfrac14 e_j.
$$

The original vertex differences are independent on the reserved coordinates. The new ones vanish there and are independent on the remainder, since $\tfrac14 I+e_p\mathbf1^\top$ is invertible. This gives a full-dimensional simplex at every opening. They remain disjoint since a label's private coordinate exceeds one on its own simplex and is at most $1/4$ elsewhere.

In an arbitrary new visit, let $s$ be the sum of the added barycentric weights. Move all these weights back to $v$, obtaining an old pose $y$. The new pose equals $y+s e_p+\eta$ with $\|\eta\|_1\le s/4$. Before adding the perturbations $\eta$, every edge between consecutive different labels has gained exactly the sum of its two $s$ values in distance, because the two private coordinates were zero on the opposite side. This also holds against reset, with $s=0$ at reset. The perturbations can save at most one quarter of this gain. Thus any positive added mass strictly increases the travel over the projected pose list. All old word minima survive exactly.

Only the anchor of $S$ depends on $\pi$ for the fixed automata above. Changing it translates its whole simplex. The two versions differ by $\alpha(e_{\rm test}-e_{p_S})$. All prices, changes of coordinates and geometry are rational.

## Reproducible small challenge

The [constructor](../../lab/orbit_gate.py) uses row-stochastic matrices and a binary demonstration with two states. Symbol zero preserves the state, one swaps it. Start in the first state, score one for the second and use cutpoint one half. Thus an odd number of ones triggers a saving. The small example illustrates the reduction. It has a decidable language.

~~~console
python -B lab/orbit_gate.py 1
python -B lab/orbit_gate.py 11
python -B lab/orbit_gate.py 1 --repeat 2
python -B lab/test_orbit_gate.py
~~~

The five crossings S, A, X₁, D, S cost 33207/512 and 265655/4096, respectively. The cheaper device wins by 1/4096. Two ones give a tie. Repeating the successful block twice while sharing the middle S doubles the gap. The optional argument `--show windows` prints the exact vertex lists for the two-state example.

The [tests](../../lab/test_orbit_gate.py) check every reduced odd route through length five for a different example with mixed probabilities. They compare against direct substring evaluation, check longer repeated and reversed encodings, verify full rank and translation, and compare selected optima with the [general rational LP](../../lab/convex_words.py), including a solid example.

## What Lean checks

[OrbitForce.lean](../../proofs/OrbitForce.lean) verifies the overlap identity, stochastic contraction, the effect of neighboring terms, the strict local margin for zero or one input, and the change of the clipped test. It uses scaled integer accounting and column vectors, equivalent to transposing the rational matrices here after clearing denominators. The graph argument, simplex extension, all-real optimization argument, source undecidability theorem and conclusion about arbitrary routes are outside that file.

The [formal comparison guide](orbit_formal.md) describes the additional whole-path, decoding and counting results and their remaining assumptions. In particular, the conditional counting proof covers eventual agreement of anonymous observations.

This analysis presumes exact positions and unlimited repeat counts. A meter rounding every individual move, a lower bound on physical tolerances or a cap on total travel changes the experiment. The integer-budget corollary rounds only the final decision threshold. No printed puzzle, hardware trial or result about human recognition is claimed.
