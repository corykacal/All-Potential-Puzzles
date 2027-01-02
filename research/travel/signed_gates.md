# When one finite comparison covers every return

There is a decidable class between [rectangular gates](../observation/box_readings.md) and [general rational polytopes](../gates/orbit_gate.md). It includes slots that couple slider pairs, even when no fixed setting works optimally on every visit. A finite list of experiments, chosen from the two designs, either finds a price difference or certifies that **all reduced routes cost the same**.

## Signed walls

Use [convex passage pricing](../gates/convex_words.md#model-and-test) with reset zero and pairwise disjoint closed openings in a bounded nonnegative box. Allow switches along straight lines outside the gate. Each opening is specified by finitely many inequalities

$$
 \pm x_i\le b,\qquad \pm x_i\pm x_j\le b\quad(i\ne j)
$$

with rational bounds and similarly rational box sides. Equalities use both directions. All prices are fixed positive rationals. Scale coordinates so all right sides are integers, dividing the prices accordingly. For a second device these scales, prices and even dimensions can differ. The labels to be compared are fixed. For now use one meter.

**Theorem.** A single finite half-unit grid in the scaled box suffices to attain the optimum for every reduced word. The resulting cost function can be computed by a finite deterministic machine with additive charges. Two such devices can be tested for exact equivalence or distinguished by a finite named trial.

The first part also applies to a family of rescaled coordinates. If positive rational factors $r_i$ turn all given two-variable constraints into signed walls in coordinates $y_i=r_ix_i$, just change the price per unit of $y_i$ accordingly. To test existence, a wall with nonzero coefficients $a_i,a_j$ imposes $r_i/r_j=|a_i/a_j|$. Propagate these ratios from one index per connected component and check consistency on remaining edges. Failure rules out this rescaling only.

## Why half steps suffice

Pick one real threshold uniformly in $(0,1/2)$ for the entire crossing list. Round fractional parts below the threshold to zero, above one minus the threshold to one and all others to a half. Restore the integer parts. This monotone map $R$ commutes with negation and integer translations. Thus writing a signed constraint as a comparison of a signed variable with an integer translate of another signed variable shows the constraint remains valid. Zero and integer bounds are fixed.

The expectation of $R(x)$ is $x$. Monotonicity gives $\mathbb E|R(x)-R(y)|=|x-y|$. In particular expected travel equals original travel, including both resets. Starting from any optimal tuple at the crossings, some rounded tuple is at least as cheap. This proves the grid assertion and also detects all empty openings or intersections by testing the grid. Half steps really can be necessary even with integral vertices, as [Offset](../tracks/half_detent.md) shows.

For several meters, every tuple's travel vector is the average of the rounded travel vectors, using the same threshold on all meters. Only finitely many rounded outcomes occur. Conversely any convex combination of feasible tuples is feasible in the opening product and has bills no larger than that combination by convexity. Hence the exact budget set is the upward closure of the convex hull of the grid bills. One grid tuple alone need not meet the simultaneous limits. In particular, replacing an opening physically by disconnected detents can change the space of paths. The grid here computes the costs of the original convex openings.

## A bounded table of arrival differences

After a nonempty prefix keep the best accumulated handle cost for arriving at each grid pose $x$ of its last opening. Subtract the smallest entry from all, leaving a vector $v$ with minimum zero. Start at reset with a single zero. For the next letter, let $d$ denote weighted Manhattan distance and compute

$$
 u(y)=\min_x(v(x)+d(x,y)),\qquad c=\min_y u(y).
$$

Emit $P+c$ for rail rate $P$ and keep $u-c$ on that opening. At the end add $2P+\min_x(v(x)+d(x,0))$. Induction recovers the true minimum since all discarded constants are charged once. Ties use the same cost.

For any two new poses, $|u(y)-u(z)|\le d(y,z)$ by the triangle inequality. After clearing a common denominator, all differences are integral and each normalized value lies between zero and the scaled diameter of its current opening. Thus only finitely many tables can occur. Enumerate them by reachable transitions. No prior cutoff on word length is required. This proof uses commensurate slider charges. It does not bound the number of states efficiently.

## Sparse tests and a sharp length bound

Form the reachable paired states of both machines, including the last label, parity, and an initial state with no last label. Forbid successive identical letters. Let $n$ count these states including the initial one, $E$ count their labelled directed edges, $o$ count odd states and $k\ge2$ count labels. The one-label case needs only one trial.

Choose a breadth-first spanning tree from the start. Let $r_q$ denote the representative word reaching state $q$ along this tree. For odd $q$ take $s_q$ empty. For even $q$ choose a single legal next label as $s_q$.

* Test $r_q$ at every odd state.
* For each edge $q\xrightarrow a t$ outside the tree, test $r_q a s_t$.

There are $o+E-n+1$ tests. Each non-tree word has exactly one first departure from the tree, followed by its prescribed suffix. This makes the words distinct. For every state the baseline $r_t s_t$ is among the tests, since a suffix from an even state either follows a tree edge to an odd state or supplies one non-tree edge.

Let $p(q)$ be the difference of the accumulated charges along $r_q$ before final output. If the tests agree, on every edge $p(t)=p(q)+\Delta(q,a)$ for the difference $\Delta$ of edge charges. This is true by definition on tree edges and by comparing a non-tree trial with the baseline, cancelling the common suffix and final charges. The odd trials give cancellation against the terminal output difference. Induction along any path now proves equality at every admissible word. A failed trial gives a concrete witness.

The count is also optimal for learning a fixed graph with **freely variable** real edge charges and odd terminal charges. Set tree charges zero and assign terminal charges to match the odd trials. Set non-tree edges ending odd next, then the remaining non-tree edges whose one-letter suffixes now have known costs. This realizes arbitrary trial vectors with signed charges, proving full row rank. Small perturbations around an interior positive assignment retain the rank lower bound even for adaptive trials, since each trial gives one linear equation. Physical mechanisms can impose relations among these charges, so this lower bound need not apply to them.

**Length.** A shortest history of length $d\ge2$ has $d+1$ distinct prefix states, each reached at its minimum depth. There are at least $k$ states of depth one and $k$ of depth two by the last letter and parity. At least $2(k-1)$ of these lie outside the path. Hence $d\le n-2k+1$, also valid at smaller depths. A trial extends a shortest history by at most two. Every discrepancy has a witness of length at most $n-2k+3$.

For sharpness among abstract deterministic machines use the start and one base state per last letter and parity. Default transitions to their corresponding base states. From a depth-two base state, redirect one permitted transition into a chain of $d-2$ fresh states at depths three through odd $d\ge3$. Use alternating letters for the designated chain edges and retain default behavior elsewhere. Add one extra unit on one allowed outgoing edge from the final state, compared with a stateless constant-price machine. That edge can first be taken at even length $d+1$, so the first odd difference is at $d+2$. The product has $n=1+2k+d-2$ states, attaining the bound. This construction concerns machines with freely chosen transitions.

## Evidence and formal scope

The [implementation](../../lab/signed_gates.py) uses zero-based letters and exact fractions. Supply each inequality as a coefficient tuple and an upper bound. The direct machine constructor accepts finite samples. Use the grid constructor when applying the theorem to continuous signed gates.

~~~console
python -B lab/test_signed_gates.py
python -B lab/check_station.py
~~~

The [tests](../../lab/test_signed_gates.py) compare the grid to rational optimization for two couplings, find the first lost route on whole ticks and compare scaled realizations. Comparing the Offset machine with itself yields seven reachable states and six tests through length five.

[SignedRounding.lean](../../proofs/SignedRounding.lean) verifies a finite reflected rounding rule, preservation of constraints, expected travel, the one-objective guarantee and the equivalence between fine-grid feasibility and aggregate half-grid costs. It also checks an example forcing arbitrary denominators under two limits. [ResidualTest.lean](../../proofs/ResidualTest.lean) proves the difference certificate, existence of the sparse tests and the length bound for integer-output machines given a finite cover of reachable states. Common scaling handles rational data. The continuous passage reduction, finite-state construction, count optimality, sharpness family and general real arguments are separate mathematical steps. No physical tests or global priority claims are made.
