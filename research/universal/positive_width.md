# The price of giving every slider room to move

Two sliders can reproduce a puzzle's entire table of crossing costs if a slot may pin a slider to one exact position. Require **every** slider to have some strictly positive travel inside **every** opening. The same table can then require arbitrarily many sliders, even when the designer may retune the rail price and choose the other prices freely.

This concerns the [convex opening model](../gates/convex_words.md#model-and-test) with a single meter. Each reduced word identifies one contractible family of successful motions as soon as the travel limit reaches that word's minimum. Matching every named minimum therefore reproduces the diagram of affordable plays up to natural equivalence. The result below measures a geometric cost invisible in that diagram.

## Try four openings

Move the rail from zero to three. Reset all sliders at both ends. While $1<q<2$, the slider readings must lie in one row of the chosen table. Elsewhere the sliders move freely in $[0,25]$. Charge one unit per unit of rail travel and $1/12$ per unit of travel on each slider. Contact with interval endpoints is allowed. A single number pins that slider exactly.

| Opening | First slider | Second slider |
|---|---:|---:|
| $z$ | 6–24 | 0 |
| $x_1$ | 12–18 | 6 |
| $x_2$ | 18–24 | 12 |
| $y$ | 24–25 | 18–19 |

| Opening | First slider | Second slider | Third slider |
|---|---:|---:|---:|
| $z$ | 2–4 | 2–7 | 2–13 |
| $x_1$ | 10–11 | 4–7 | 4–7 |
| $x_2$ | 10–11 | 13–14 | 7–13 |
| $y$ | 10–11 | 13–14 | 19–20 |

Can you pass through $z,x_2,y,x_1,z$ in that order for a total charge of fourteen? The traversals alternate forward and backward. Switch readings at the boundaries. In each coordinate keep the previous reading when it is allowed and otherwise move to the nearest allowed one. Including resets, the first table needs 48 and 36 units of slider travel. The second needs 20, 26 and 38. Both pay seven for the rail and seven for the sliders. The [interval projection proof](../observation/box_readings.md#why-a-slider-remembers-a-set) proves optimality even with reversals.

These tables agree for **every** reduced word. Two sliders cannot match them with all intervals of positive length. Three suffice as the second table shows.

## Which patterns can occur on a slider?

Use pairwise disjoint closed axis-aligned boxes in a nonnegative orthant, all excluding the origin. Take positive fixed prices for the rail and sliders. First fix the rail price $P$. For consistency with the [handle theorem](../travel/return_prior.md#recovering-the-threshold-data) consider the following data.

Cut each slider at zero and all its interval endpoints. Within a band between cuts a letter is high (H) if its interval lies above the band, free (F) if the interval spans it, and low (L) if it lies below it. Write $H_p,F_p,L_p$ for the three sets of letters in pattern $p$. Use the same order of letters throughout. The charged patterns have $H_p\ne\varnothing$. Their weights $\lambda_p$ sum twice the band length times its slider price over all occurrences. Other bands can be ignored for pricing since the slider need never rise above the greatest lower endpoint.

For each free set $F$, the readings determine the symmetric matrix on letters outside $F$

$$
M^F=\sum_{p:F_p=F}\lambda_p\,1_{H_p}1_{H_p}^{\mathsf T}.
$$

Here $1_H$ is the indicator column of $H$. Use any nonnegative decomposition of the measured matrices with one weight per charged pattern. A decomposition may not be unique. Its support $S$ consists of the patterns with positive weight. Require every letter to be high somewhere and every distinct pair to be high versus low somewhere in either direction. The first condition excludes the reset and the second separates the closed boxes. These are precisely the ordinary tests for the model allowing pinned coordinates.

**Additional test for positive lengths.** Order the states H before F before L. Build a directed graph on $S$. Draw an arrow $p\to q$ when $p<q$ coordinatewise, meaning weak increase everywhere with at least one strict increase, and

$$
H_p\cap L_q=\varnothing.
$$

The last condition prohibits any jump directly from high to low. A pattern may start a path when it contains no low letter. Require **every supported pattern to be reachable from an allowed start**, permitting paths of length zero.

**Necessity.** Read the bands on a slider up from zero. Its initial positive-length band has no low letter, since an interval with positive length cannot have upper endpoint zero. Every coordinate moves monotonically through the states. A transition from high to low on consecutive bands would pin that label to their common boundary. After high letters disappear they never return. Thus the charged bands on this slider form a path of the required kind.

**Sufficiency.** Choose paths beginning at allowed starts that together visit all of $S$. For example, choose one path ending at each supported pattern. Make one slider per path, splitting each positive weight into positive portions across all its occurrences. On a slider of price $c$ concatenate bands of lengths equal to their portions divided by $2c$.

Append one additional band of any positive length in which every remaining high letter becomes free and all other letters are low. This band has no high letter, so it does not affect any word cost. In each coordinate the interval for a letter runs from the end of its high prefix to the end of its free block. An empty high prefix ends at zero. No letter started low or jumped from high to low, so each interval includes a free band of positive length. A common outer box contains all these intervals and zero. The ordinary separation tests give the remaining geometric requirements.

## Exact minimum number of sliders

On an admissible support passing the additional test, order $p$ below $q$ when $p=q$ or $q$ can be reached from $p$ in the graph above. This is a partial order because each arrow strictly increases at least one coordinate and decreases none. Its width is the maximum size of a set of mutually incomparable patterns.

**The minimum number of sliders with all intervals positive is the minimum width of this reachability order over all passing decompositions.** If none pass there is no such realization. The ordinary [minimum handle theorem](../travel/return_prior.md#a-minimum-handle-theorem) instead uses the coordinatewise order.

Each actual slider supplies a chain in the reachability order, proving the lower bound. Conversely [Dilworth's theorem](https://mathweb.ucsd.edu/~asuk/dilworth.pdf#page=2) partitions a width-$w$ support into $w$ chains. For each chain prepend a path to its first member from an allowed start. Between consecutive chain members insert the intermediate vertices of a witnessing path. Different resulting paths may share vertices. The positive splitting construction above handles these repetitions with exactly $w$ sliders. This proves equality. For fixed rail price the search is finite over supports, testing positive weights by linear feasibility.

A useful detail is that a supported pattern with no free letters and at least one low letter must be approached from another pattern with **the same high set**. The last arrow cannot remove a high letter because no free letter remains. The previous pattern can itself have low letters. It need not have every letter outside the high set free.

For example, list three letters in the order $a,b,c$. One slider has intervals $[3,4],[1,2],[0,1]$ and the other has $[0,2],[0,1/2],[1,2]$. The first has charged bands HHF, HFL, HLL. The second has FFH, FLH. The boxes are disjoint and every interval has positive length. The band HLL is required because the nonzero matrix with empty free set has its only nonzero entry at $(a,a)$. Requiring HFF as preparation for HLL would wrongly reject these data, since the entire matrix for free set $\{b,c\}$ is zero.

## An unbounded gap with only two original sliders

Fix $n\ge1$ and use the $n+2$ letters $z,x_1,\ldots,x_n,y$ in this order. Give each of the following patterns weight one, and no weight to any other pattern.

| Pattern | Low | Free | High |
|---|---|---|---|
| $p$ | none | none | all letters |
| $A_i$ for $0\le i\le n$ | $z,x_1,\ldots,x_i$ | none | remaining letters |
| $B_0$ | none | $z$ | remaining letters |
| $B_i$ for $1\le i\le n$ | $x_1,\ldots,x_{i-1}$ | $z,x_i$ | remaining letters |

At $i=0$ the list of $x$ letters in $A_0$ is empty. The all-high pattern separates every letter from reset. The $A_i$ separate every two letters, by taking a suffix containing the later one and omitting the earlier one.

**The data force this support at the given rail price.** Each nonempty free set that occurs has a rank-one matrix from one indicator. In any positive decomposition, every contributing indicator must lie in that same line. Indeed each vector in the kernel has zero quadratic form, a sum of nonnegative weighted squares, and so is orthogonal to every contributing indicator. There is only one nonzero binary indicator on the line. This forces all $B_i$.

For the empty free set, the high sets of $p,A_0,\ldots,A_n$ are the successive nonempty suffixes. For every earlier letter $a$ and later letter $b$ the diagonal entry $M^\varnothing_{aa}$ equals $M^\varnothing_{ab}$. Their difference could only come from patterns high at $a$ but not at $b$. Thus every contributing high set must be a suffix. Consecutive diagonal differences are one and the first diagonal entry is one, forcing every listed suffix with weight one.

**With pins, two sliders suffice.** The lists $p,B_0,\ldots,B_n$ and $A_0,\ldots,A_n$ are coordinatewise chains. Use one slider per chain with no restriction on skipped free states. The patterns $A_0,B_1$ are incomparable since $z$ moves from low to free while $x_1$ moves from high to free. Thus two is sharp.

**With positive lengths, exactly $n+1$ sliders are needed.** After reaching any $A_i$, no $B_j$ can follow because $z$ has gone low. Nor is there an arrow from $A_i$ to any later $A_j$ because that would skip the free state of $x_{i+1}$. So all $n+1$ patterns $A_i$ are mutually incomparable in reachability. The matching paths are

$$
p,\ B_0,\ B_1,\ \ldots,\ B_i,\ A_i\qquad(0\le i\le n).
$$

Every letter going low was free on the preceding band. Divide each shared weight equally among its occurrences and append the final free bands. For $n=2$, unit rail price and slider prices $1/12$, taking final bands of length one gives the two tables at the start of this paper.

## Why a different rail price cannot remove this gap

For distinct letters $a,b$ let $D_{ab}$ be the sum of pattern weights with $a$ high and $b$ low. Let $U_a$ be the sum with $a$ high and use the [calibrated savings](../observation/box_readings.md#learning-the-coefficients-using-only-odd-words) $K$. Separating out the possibilities for $b$ gives

$$
D_{ab}=U_a-K_{ab}(\varnothing)-K_{aa}(\{b\}).
$$

To preserve the same readings while changing the rail from $P$ to $P'=P-\delta$, the only possible changes are

* add $3\delta$ to every $U_a$,
* add $2\delta$ to $K_{ab}(\varnothing)$ for distinct letters,
* preserve every saving with nonempty middle set.

Indeed a word of length $m$ gains $3m\delta$ on the single-letter contributions, loses $(m+2)\delta$ on the rail and saves an additional $2(m-1)\delta$ on its adjacent pairs. These cancel exactly. The calibration formula gives uniqueness at each fixed candidate rail price. In particular $D'_{ab}=D_{ab}+\delta$.

In the displayed family $z$ is high only at $p$. Thus $D_{z,x_1}=0$ and $K_{zz}(\{x_1\})=0$. Negative $\delta$ is impossible because it would give a negative directional gap. With positive widths, any band forcing $z$ high and $x_1$ low would have to be preceded on that slider by a band with $x_1$ free while $z$ was still high. This contradicts the zero saving $K_{zz}(\{x_1\})$, which is independent of rail price. Therefore only the original rail is possible with positive lengths.

Allowing pins might permit $\delta>0$, but then both directional gaps for every distinct pair would be strictly positive. Two intervals on one slider cannot lie strictly above one another in both directions. Thus the two-slider minimum also survives free choice of rail price.

## Replay and scope

Run the [independent checker](../../lab/test_positive_width.py) from the repository root.

~~~console
python -B lab/test_positive_width.py
~~~

It compares all [calibration probes](../observation/box_readings.md#exact-calibration-theorem) for $n=1$ through five in exact arithmetic. For a separate check of the displayed four-letter example, compare both tables on the $4\cdot3^{m-1}$ reduced words of each odd length $m$ through nine. All 29,524 minima agree. The proof above covers arbitrary lengths and arbitrary $n$.

The argument concerns minimum charges for **named** crossing sequences at arbitrary budgets. It assumes exact contacts, independent sliders and free adjustment in the outer rooms. It does not impose a positive minimum manufacturing tolerance or require a player to distinguish the openings without labels. No hardware trials or Lean verification are claimed.
