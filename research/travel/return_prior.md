# Pricing a crossing sequence and counting its handles

A fixed sequence of convex openings gives a classical optimization problem. Which motions can deform into each other under every travel limit is an additional question. There is also an inverse question. If the readings of a rectangular mechanism are known, **how many actual handles are necessary**?

## Four precedents and the limits of the comparison

| Task | Closest result | What needs a separate argument here |
|---|---|---|
| Price one prescribed sequence | [Polishchuk and Mitchell, §§2.2–2.3](https://www.cccg.ca/proceedings/2005/78.pdf#page=2) use a variable per link and coordinate for the Manhattan objective and consider weighted links. | The [convex gate solver](../../lab/convex_words.py) uses the same positions for all meters and permits different price vectors. One feasible tuple witnesses every cap at once. |
| Choose a sequence with repetitions | [Marcucci et al., §2](https://arxiv.org/pdf/2101.11565#page=4) use paths with distinct vertices. [Morozov et al., §II](https://arxiv.org/pdf/2507.10878#page=2) allow repeated vertices with a fresh continuous choice on each visit. | The objective here is to retain **all** affordable reduced crossing words and identify the topology of their timed plays, including unfinished attempts. The search for one cheapest walk can discard relevant words. |
| Straighten a path | [Reshetnyak gluing, Theorem 2.18](https://anton-petrunin.github.io/invitation/invitation-CAT.pdf#page=31) gives CAT(0) geometry for Euclidean rooms glued along closed convex sets. [Ardila, Owen and Sullivant, §6](https://fardila.com/Articles/cat0.pdf#page=20) use touring problems to compute lengths within specified cube sequences. [Haettel, Hoda and Petyt, Theorem 5.18](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/jlms.70062) cover convex geodesic bicombings for standard piecewise $\ell^p$ metrics on CAT(0) cube complexes. | The [point-passage proof](return_words.md#proof-using-a-tree-of-rooms) exploits a single route minimizing every meter. With general convex openings, different meters can prefer different places to cross. |
| Follow a moving interval | [Ghomrasni and Łochowski, Corollary 12](https://arxiv.org/pdf/1311.6405#page=14) study minimum variation on every prefix from a prescribed start. Their [formula (30) and Remark 17](https://arxiv.org/pdf/1311.6405#page=17) identify the successive interval projections for step inputs. | Applying the scalar rule independently to each box coordinate minimizes all positive weighted sums simultaneously. The [calibration theorem](../observation/box_readings.md#exact-calibration-theorem) for odd reduced words adds a restriction on which observations are available. |

The [opposing meter example](../gates/convex_words.md#a-price-trade-at-the-first-crossing) gives individual minima of five and a joint threshold of six. A Euclidean shortest route is symmetric and therefore attains six on both, missing each single-meter minimum. The [continuous proof](../gates/convex_words.md#combining-witnesses-continuously) instead schedules visits without committing to one cheapest setting. A related technique, the [good open cover theorem](https://arxiv.org/pdf/2203.03571#page=32) of Bauer, Kerber, Roll and Rolle (Theorem 5.9), can compare spaces when all finite nonempty intersections are contractible. The explicit scheduling argument additionally controls the cost throughout the homotopy.

[Two convex windows](../gates/long_returns.md) can postpone the first price difference arbitrarily far. Rectangularity matters to both the short calibration problem and the synthesis problem below.

## Recovering the threshold data

Consider labelled, pairwise disjoint, nonempty closed boxes in a nonnegative orthant. A box may have zero width along some coordinates. The reset is zero and lies in no box. Keep the known rail charge and the [word conventions](return_words.md#reduced-words-and-their-prices). We count handle coordinates, excluding the rail and the number of independent caps.

A threshold between consecutive interval endpoints splits each label into one of three states. Write $H$ for labels forced **high**, $F$ for **free** (the neutral state in the calibration paper), and use **low** for the rest. High means the interval lies above the threshold, low means below, and free means it spans the threshold. The reset is low. We can discard thresholds with $H$ empty by clipping all upper endpoints on that handle to the greatest lower endpoint. This preserves every separating gap between two intervals.

The scalar projection rule retains the last bit when free and otherwise adopts the forced bit. A move from $s$ to $t$ costs the integral over thresholds of $|1_{s>u}-1_{t>u}|$. This elementary finite coarea formula gives the travel by summing threshold flips. For related crossing integrals with positive truncation see [Łochowski, Theorem 1](https://arxiv.org/pdf/1503.01746#page=4). Here the round trip contributes twice the number of high runs after deleting free letters. Endpoints of threshold bands have measure zero.

Let $\lambda_{H,F}$ be the sum of **twice** band length times unit price for this pattern. With several meters these are vectors. Two high occurrences save a full round trip if all intervening labels are free. Thus for $a,b$ outside $S$, including $a=b$, the fitted saving is

$$
K_{ab}(S)=\sum_{F\supseteq S}\ \sum_{H\ni a,b}\lambda_{H,F}.
$$

The convention $K_{aa}(\varnothing)$ is the singleton reading minus the rail charge. It fills an entry never directly used by two consecutive letters in a reduced word. Invert the subset sums to obtain one symmetric matrix per exact free set on the labels outside $F$.

$$
M^F_{ab}=\sum_{F\subseteq S\subseteq L\setminus\{a,b\}}(-1)^{|S|-|F|}K_{ab}(S)
=\sum_{\varnothing\ne H\subseteq L\setminus F}\lambda_{H,F}1_H(a)1_H(b).
$$

Here $L$ is the label set. These matrices are determined by the calibrated word costs. An admissible decomposition of the right sides must use nonnegative weights, with a common support strictly positive on every meter. Each label must be high somewhere and each distinct pair must be high versus low in some pattern, in either order. These conditions encode reset exclusion and disjoint closed boxes. For example, **high versus free alone does not certify disjointness**.

## A minimum handle theorem

Order the used patterns coordinatewise, in the order high, free, low. Write $w$ for the **minimum width** over all admissible decompositions of the matrices above. Width means the largest number of pairwise incomparable patterns. If no decomposition is admissible, the fitted coefficients cannot come from such boxes. The search is finite over pattern supports, using linear feasibility for the positive weights.

**For one meter, the minimum number of handles is exactly $w$. With $m$ meters, it lies between $w$ and $mw$, and both bounds are sharp.** The result concerns reproducing a labelled cost diagram in the class of disjoint closed boxes. The mechanism designer may choose the positive prices and the handle ranges.

The analogous question for ordinary point distances has a classical answer via nested binary cuts in [Bandelt, Chepoi and Laurent, Lemma 2.2](https://pageperso.lis-lab.fr/~victor.chepoi/rectilinear.pdf#page=3). Here the reset fixes an orientation and a crossing can retain a previous setting, so the patterns have three states.

On any one handle, raising the threshold takes each label from high through free to low, possibly skipping states. Its patterns therefore form a chain. Every mechanism supplies a cover by as many chains as it has handles, proving the lower bound. Conversely [Dilworth's Theorem 1.1](https://mathweb.ucsd.edu/~asuk/dilworth.pdf#page=2) partitions a width-$w$ support into $w$ chains. For one meter assign unit price on each chain and concatenate bands of lengths $\lambda_{H,F}/2$ in chain order. For each label use the interval from the end of its high bands to the end of its high and free bands, taking an empty prefix to end at zero. This realizes exactly the selected bands. A high versus low separation gives a gap of at least that band's positive length. Every label avoids the reset by its high witness. The outer region may be the whole product of handle ranges.

When each nonzero $M^F$ has rank one for one meter, that matrix forces its pattern uniquely. Every positively weighted vector $1_H$ in the decomposition belongs to its range, since every vector in its kernel is orthogonal to each such $1_H$. Two nonzero proportional indicator vectors coincide. For realizable data in this case one needs only the width of the resulting patterns.

For several meters take a decomposition attaining $w$. We need each handle to have a fixed positive vector of unit prices. Choose $m$ vectors $v_i=e_i+\varepsilon\mathbf1$ with $\varepsilon>0$ so small that for every used coefficient vector $\lambda$ and every $i$,

$$
a_i(\lambda)=\lambda_i-\frac{\varepsilon}{1+m\varepsilon}\sum_j\lambda_j>0.
$$

There are only finitely many vectors and every entry is positive. Direct substitution gives $\lambda=\sum_i a_i(\lambda)v_i$. Make $m$ copies of each chain. Give copy $i$ prices $v_i$ and use lengths $a_i(\lambda)/2$. Each copy preserves the separating gaps and their total cost contribution is correct. This proves the upper bound without any unmetered handle.

For a proposed intermediate number of handles, a finite feasibility formulation is available too. Enumerate that many chains, allowing a pattern on several chains. Give each chain a positive price vector and each of its bands a positive length. Substitute the sums of twice length times price into the matrix equations, enforcing both separation tests. These are bilinear equations with positivity constraints. Any solution directly gives the intervals by the chain construction. This formulation is a mathematical test. The checker below exercises explicit realizations.

## A family forcing the full factor

Take $w$ disjoint groups of $m$ labels. In each group ordered $1,\ldots,m$, use the $m$ patterns whose high labels are exactly the suffixes $\{i,\ldots,m\}$ of that group. Every other label is low and none is free. Give pattern $i$ coefficient vector $e_i+\mathbf1$. The construction above realizes these data. Each label is high somewhere, and any pair is separated.

All decompositions must have this support. Nonempty free sets have zero matrices. Between groups the entries of $M^\varnothing$ vanish, excluding a common high label pair from different groups. Within a group, entry $(i,j)$ equals $(i,i)$ whenever $i<j$. Thus a pattern high at $i$ must be high at $j$. Only suffixes remain. Taking differences of consecutive diagonal entries recovers the specified positive vectors. The width is exactly $w$ because the groups are incomparable chains.

No handle can serve two groups. Within a group each of the $m$ linearly independent coefficient vectors must lie in the span of its handles' price vectors. Therefore at least $m$ handles per group are necessary. This forces $mw$ altogether. Changing every coefficient to $\mathbf1$ instead leaves the width fixed and permits one handle per group, attaining $w$.

Run `python -B lab/test_handle_width.py`. The [three checks](../../lab/test_handle_width.py) compare both constructions with the [odd-word measurements](../../lab/box_readings.py) for five choices of group and meter counts. They also verify an example with nonempty free sets before and after clipping, and reconstruct both parity twins below with three through six openings. The calculations use exact rational prices.

## Exact counts for the parity twins

The [parity construction](../spaces/window_parity.md#packing-many-levels-on-one-slider) has $k\ge3$ labels, $s=2\lfloor(k-1)/2\rfloor$ and a selector. Write $r=s/2$. For its **particular two calibrated cost tables**, even when alternative designs are free to change every slider, the exact one-meter minima including the selector are

| Hidden subset sizes in the given construction | Minimum handles |
|---|---:|
| Same parity as $r$ | $1+\binom{s}{r}$ |
| Opposite parity | $1+\binom{s}{r-1}$ |

For example the five-opening tables need seven and five handles. This concerns each prescribed table. The search for the cheapest pair among all tables that first differ equally late remains open.

To prove necessity, the hidden bands have high set $\{0\}$ and free set an allowed parity subset of $1,\ldots,s$ together with the unused label if present. The common baseline adds the full free set outside 0. The selector contributes suffix high sets with empty free set, and one suffix following each singleton free label when that suffix is nonempty.

For each nonempty free set supporting a hidden band, the row of label 0 has no off-diagonal mass. Hence its positive diagonal forces the very same hidden pattern in every realization. For the empty free set, the diagonal of each $i>0$ equals its entry against every later label. Thus every high set among positive indices is a suffix. Moreover $M^\varnothing_{0i}=2$ for all $i>0$, so a high set meeting both 0 and a positive label contains every label. It follows that any surplus on the diagonal of 0 forces the hidden $\{0\}$ pattern with empty free set. The selector pattern having exactly $1,\ldots,k-1$ high and 0 low is also forced, since $M^\varnothing_{11}-M^\varnothing_{01}=4-2=2$. That pattern is incomparable with every hidden pattern. Taking the largest allowed parity layer and this extra pattern proves both lower bounds.

For sufficiency, retain the selector. The symmetric chain decomposition in the construction uses exactly $\binom{s}{r}$ chains. For parity opposite to $r$, discard the chains consisting solely of their middle member. The surviving chains each meet rank $r-1$ exactly once and cover all subsets of the required parity. Share the baseline weight equally across the retained chains at the full free set, which is comparable to every hidden pattern. That initial band gives every non-anchor interval positive width. Extend each anchor interval by one unit beyond its lower endpoint. There are no forced rises in the extra band. Thus **both exact minima for the twins are attainable with positive widths everywhere**.

The general width theorem allows point intervals and counts ideal axes of motion. Hardware trials and historical priority remain outside the result.
