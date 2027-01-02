# How many sliders can hide the last price difference?

Five named openings, seven sliders, one rail. Every one-, three- and five-crossing calibration agrees between two puzzles. At seven crossings try **0 1 2 3 4 1 0**. The minimum on one puzzle is 69. The other needs 71. Exactly six of the seven sliders carry the difference. One common selector keeps the openings apart.

The [box calibration theorem](../observation/box_readings.md#exact-calibration-theorem) finds the longest necessary test when dimension is unlimited. Here dimension itself is the resource. The price of delaying detection is exponential in the number of letters, even allowing arbitrary positive prices on the sliders.

~~~console
python -B lab/window_parity.py 5 --show windows
python -B lab/test_window_parity.py
~~~

## Dimension bounds

Use the [same box rules](../observation/box_readings.md#exact-calibration-theorem), known common rail price, and one meter. The observed number is the minimum total variation price for the **specified** reduced odd word, including reset at both ends. Labels are shared across the two games. A slider is one independent box coordinate. Its range may depend on the label. There is no bound on the number of distinct interval endpoints on one slider.

Let $k\ge3$ be the number of openings and let

$$
s=2\left\lfloor\frac{k-1}{2}\right\rfloor,\qquad D=\binom{s}{s/2}.
$$

The longest necessary test has $s+3$ crossings. Consider two games whose first disagreement is that late.

* For arbitrary boxes and $k\ge5$, **each game** needs at least $\lceil 2^{s-1}/s\rceil$ sliders.
* In a restricted family the exact minimum of the larger of the two hidden slider counts is **$D$**. The family has one designated opening 0. Apart from identical shared sliders, only opening 0 can force any coordinate above zero. In other words, every other opening's interval on each hidden slider starts at zero. We allow arbitrary upper bounds and positive prices.
* One common selector plus $D$ hidden sliders per game suffice, with all prices one and positive widths everywhere. This construction applies even at $k=3,4$.

For instance at $k=11$ the unrestricted lower bound is 52 sliders per game. The restricted design needs 252 hidden sliders on at least one side and uses 253 sliders in total per game. The optimal unrestricted count remains open.

## Why the late difference requires many distinct level sets

Use the [threshold coefficients](../observation/box_readings.md#why-a-slider-remembers-a-set) $K_{ab}(S)$. In a horizontal slice on one slider, a label is high, low or neutral according as its interval lies above, below or across that threshold. A coefficient sums twice the slice length times the slider price, requiring $a,b$ high and every member of $S$ neutral. Slice boundaries have zero length.

When $k\ge5$, all coefficients with $|S|<s$ agree by [recovery from odd words](../observation/box_readings.md#learning-the-coefficients-using-only-odd-words). Indeed these measurements use at most $s+1$ crossings, including the five-pass step. As some word differs, some coefficient differs. Choose such a coefficient with smallest middle set $M$ of size $t\ge s$.

In each game let $\mu(F)$ be the total weight of slices on which $a,b$ are high and the neutral labels **among $M$** are exactly $F$. Then

$$
K_{ab}(S)=\sum_{F\supseteq S}\mu(F)\qquad(S\subseteq M).
$$

Subtract the two tables. Only the full-set sum differs, by a nonzero quantity $\delta$. Downward subtraction, or the binomial identity $(1-1)^j=0$ for $j>0$, gives

$$
\mu_1(F)-\mu_2(F)=(-1)^{t-|F|}\delta .
$$

Each game must supply every subset in one parity class, since slice weights are nonnegative. Each class has $2^{t-1}$ members.

On one slider, sweep a threshold from below all the intervals to above them. Each member of $M$ enters and leaves the neutral set just once. Split simultaneous changes into individual changes, allowing virtual zero-length slices. This gives a closed sequence of $2t$ one-bit changes, alternating parities. There are at most $t$ distinct sets of either parity along it. Keeping only the slices on which $a,b$ are high cannot increase this count. Thus each side needs at least $2^{t-1}/t\ge 2^{s-1}/s$ sliders. This bound does not require any common selector.

## Exact cost when only one opening can force a rise

Cancel all sliders with identical ranges and prices on the two sides. On the remaining sliders, all high endpoints contributing to a difference must equal 0, the designated opening. The neutral sets above zero are nested by inclusion since the other letters all have lower endpoint zero. A single slider therefore contributes at most one distinct subset of size $\lfloor t/2\rfloor$. One of the two games must supply the entire middle layer. It requires at least $\binom{t}{\lfloor t/2\rfloor}\ge D$ hidden sliders.

For $k=3,4$ this argument still works. The only possibly different coefficients involve two occurrences of 0. Single-letter prices give the empty middle set and the word $0i0$ gives each singleton coefficient after the shared sliders are removed. Thus again $t\ge2=s$.

## Packing many levels on one slider

The [constructor](../../lab/window_parity.py) uses the classical [symmetric chain decomposition of de Bruijn, van Ebbenhorst Tengbergen and Kruyswijk](https://pure.tue.nl/ws/portalfiles/portal/4373475/597494.pdf#page=2), with divisors of a square-free number viewed as subsets. Partition the subsets of $\{1,\ldots,s\}$ into nested chains that visit every size from their starting size $d$ through $s-d$. Each chain contains exactly one middle-sized set so there are $D$ chains.

For a direct recursion begin with the empty subset in a one-element chain. To add a label, append a copy of the last set with the new label to each chain. Make a second chain from all the other old sets with the new label added, skipping it if empty. The two chains cover both copies without overlap and have symmetric endpoint sizes for the new ground set.

Make one slider per chain in both games. Use the even sets of the chain in the first game and the odd sets in the second. For a list of $h$ retained sets in decreasing order use these intervals.

* At 0, use $[1+h,2+h]$.
* At each $i=1,\ldots,s$, use $[0,1+c_i]$ where $c_i$ is the number of retained sets containing $i$.
* At the unused label if $k=s+2$, use $[0,1+h]$.

Give label $i$ its own interval $[2i+1,2i+2]$ on the common selector. The outer region can be a large enough box starting at zero. The rail travels from 0 to 3 with the gate active strictly between 1 and 2. Switch between labels only outside that strip. Each opening is a full-dimensional box. The selector makes them disjoint.

The first unit of each hidden slider is neutral for every label other than 0. The next $h$ unit slices have exactly the retained sets of neutral labels among $1,\ldots,s$ because each label belongs to an initial segment of the decreasing list. Only 0 is forced high there.

Across all chains, the two games use each set of its assigned parity exactly once. For every proper subset $S$ of the $s$ labels, toggling a label outside $S$ pairs the even and odd supersets. Thus all savings in a gap between successive occurrences of 0 agree unless that gap includes all $s$ labels. Such a gap needs at least $s$ interior letters. A completed play has odd length, so it must use at least $s+3$ crossings to expose the difference.

Use $0,1,\ldots,s,1,0$. The repeated 1 supplies the extra letter. The selector costs $4s+2$, the rail $s+5$. The first rise and final reset cost $2(D+2^{s-1})$ across the hidden sliders. The inner gap adds $2(2^{s-1}-1)$ in the even game and $2\cdot2^{s-1}$ in the odd game because only the full set can keep a retained level high throughout. This proves the length and the two prices.

The [tests](../../lab/test_window_parity.py) check the partition through ten labels in the subset construction, the two level profiles for three through twelve openings, and every shorter reduced odd word for three through six openings. The dimension claims above are mathematical proofs. The evidence concerns ideal travel constraints, with no hardware tests or historical priority claim.
