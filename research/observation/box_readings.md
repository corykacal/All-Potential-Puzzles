# How many crossings reveal a sliding puzzle?

Two channels look the same on every single passage and every out-back-out trial. **A fifth traversal can expose the difference.** With rectangular openings it is also the last test length needed for two, three or four channels. The number of individual tests grows much faster.

| Number of openings $k$ | Shortest sufficient maximum length | Fewest exact price readings |
|---:|---:|---:|
| 1 | 1 | 1 |
| 2 | 5 | 5 |
| 3 | 5 | 18 |
| 4 | 5 | 56 |
| 5 | 7 | 160 |
| 6 | 7 | 432 |
| 10 | 11 | 16,640 |

The table counts calibration experiments. Pick a crossing sequence and learn its exact minimum cost. No bound on the number of sliders is supplied. A reading reports a number, without revealing a minimizing configuration. Knowing the geometry, measuring the whole trajectory or being able to stop on the starting side changes the problem.

## The five-pass challenge

Use one rail and four sliders in the [gate model](../travel/return_words.md#reduced-words-and-their-prices). All unit travel prices are one. Start at rail zero and finish at three with the sliders reset to zero. Outside the open strip from one to two, all sliders range freely from zero to four. While crossing, keep all four readings in a row of the table for the chosen mechanism. A row describes a full box of legal poses. The first slider separates the two openings so a player must leave the strip to switch.

| Mechanism | Opening | Selector | Slide 1 | Slide 2 | Slide 3 |
|---|---|---|---|---|---|
| Left | A | 1–2 | 2–3 | 0–1 | 1–2 |
| Left | B | 3–4 | 0–1 | 2–3 | 1–2 |
| Right | A | 1–2 | 3–4 | 0–4 | 0–4 |
| Right | B | 3–4 | 0–4 | 3–4 | 0–4 |

Try **ABABA**. The direction alternates. After crossing at A, return at B, go out at A, return at B and finish at A. Use the smallest possible sum of rail and slider travel. Which mechanism wins?

~~~console
python -B lab/box_readings.py 2 --show probes
python -B lab/box_readings.py 3 --show puzzle
python -B lab/box_readings.py 10
python -B lab/test_box_readings.py
~~~

The shared selector can run $1,3,2,3,2$ between resets. With rail travel seven its contribution brings the base cost to 15. On the right, raise each of slides 1 and 2 to three just once and leave slide 3 down, costing 12 together. On the left the two alternating slides plus the common one cost 16. The minima are 27 and 31. The shorter tests A, B, ABA and BAB all tie between mechanisms, at 11, 15, 23 and 25. Reset by reversing the full motion outside the scored trial.

## Exact calibration theorem

Give the openings distinct names. Each is a closed axis-aligned box in the nonnegative orthant, disjoint from all others. Use a compact convex outer region containing zero and the boxes. Each meter charges fixed positive prices per unit of total variation. Rail prices $P$ are known. The data sought are the minimum costs $T(w)$ of all **reduced odd words** of crossings. A reduced word has distinct consecutive letters. A sequence goes from the left room to the right room, returning to the left between forward passages.

For $k\ge2$ the following bounds are both attainable by the same tests and sharp in the worst case.

$$
\text{Maximum test length }\ \max(5,k+1+(k\bmod2)),\qquad
\text{number of tests }\ D=k(k+3)2^{k-3}.
$$

The count holds for exact scalar price queries, even with adaptive choice of the next word. With several meters the same queries recover their vectors simultaneously. The worst case includes identical meters.

## Why a slider remembers a set

Any traversal of an opening visits a point of its box. Choose one such point on each required crossing. Travel between these points and the reset endpoints is a lower bound by the triangle inequality. It is attained by switching along straight segments at the two ends of the strip and traversing at constant settings. The rail contributes $(|w|+2)P$. Extra attempts cannot help since they can be skipped in the ordered list of required visits.

On each slider, start at zero. At each letter keep the old coordinate if possible, otherwise move to the nearer endpoint of its interval. After the last letter return to zero. To prove optimality, cut the line at all interval endpoints. In each positive-width gap classify the letters by their intervals relative to an interior threshold.

* **H** forces the coordinate above the threshold.
* **L** forces it below.
* **N** permits either side.

The minimum number of threshold crossings equals twice the number of H runs after deleting N letters, since the slider starts and ends low. The stated projection attains it simultaneously at every threshold apart from the finitely many endpoints. Each movement length is the integral of the thresholds crossed. Thus every meter attains its own minimum on the same path. The underlying projection rule has established precedents in [variation minimization for interval constraints](https://arxiv.org/pdf/1311.6405#page=18).

Assign each gap a weight twice its width times its slider price. Call $U_a$ the sum of weights forcing letter $a$ high. Write $K_{ab}(S)$ for the sum forcing both $a,b$ high and allowing both sides on every letter in $S$. Use unordered endpoints, possibly equal. Sets containing an endpoint have coefficient zero. For $w=w_1\ldots w_n$ put $S_{ij}=\{w_\ell:i<\ell<j\}$. Then

$$
G(w)=\sum_i U_{w_i}+(n+2)P-T(w)
=\sum_{i<j} K_{w_iw_j}(S_{ij}).
$$

Indeed each H contributes one run except when that H follows another H separated only by neutral letters. Then subtract one. This counts each saving once and proves the formula even when middle letters repeat.

## Learning the coefficients using only odd words

Read $U_a=T(a)-3P$ from single passages. For distinct $a,b$ measure $aba$, $bab$ and $ababa$. The first saving equals $2K_{ab}(\varnothing)+K_{aa}(\{b\})$. The second reverses the roles. The third has four adjacent terms, two copies of $K_{aa}(\{b\})$ and one of $K_{bb}(\{a\})$. Hence

$$
K_{ab}(\varnothing)=\frac{2G(aba)+G(bab)-G(ababa)}2.
$$

For each nonempty $S$ in increasing size, choose any order of its letters. If its size is even, repeat the first letter once at the end. This makes an odd middle word $v$. For each unordered $a,b$ outside $S$, including $a=b$, query $avb$. Subtract all terms in the saving except the outermost pair. The result is $K_{ab}(S)$.

Why are all the subtracted terms already known? For odd $|S|$ a proper span has fewer distinct interior letters. For even $|S|$, only a span omitting just one outer letter could have $|S|$ distinct interior letters. In that case the repeated letter of $v$ is both an endpoint and an interior letter. Its term is zero. Equal adjacent endpoints never arise.

The procedure reuses its $aba$ and $bab$ tests when the middle set is a singleton. The total consists of $k$ singletons, one five-letter reading per distinct unordered pair, then one per nonempty middle set and unordered pair outside it. Equivalently the singletons account for the otherwise unused diagonal entries $K_{aa}(\varnothing)=U_a$. The count is

$$
k2^{k-1}+\binom{k}{2}2^{k-2}=D.
$$

The largest middle set has $k-1$ letters. Padding it to odd length if necessary and including the five-letter step gives the stated length bound.

## Why no shorter or smaller test suffices

**Length.** The two-opening challenge handles $k=2$. For $k\ge3$ call one opening 0 and let $E$ be the other $k-1$ names. Use a selector coordinate with disjoint intervals $[2i+1,2i+2]$ for the numbered openings. Add one slider for every even subset $D\subseteq E$ in the first game, and one for every odd subset in the second game. All prices are one. Every box has positive width in every coordinate.

* At opening 0 a subset slider must be in $[3,4]$.
* At letters in $D$ it must be in $[0,1]$.
* At all other letters it can be anywhere in $[0,4]$.

Both games have the same number of sliders. With no visit to 0 their extra cost is zero. Otherwise each slider costs six for its first trip and final reset, plus four per gap between successive 0s containing a letter of $D$. For a gap with distinct letters $S\subseteq E$, the number of contributing even subsets minus contributing odd subsets equals

$$
-\sum_{D\subseteq E\setminus S}(-1)^{|D|}.
$$

This vanishes unless $S=E$, when it equals $-1$. The games agree until every other opening appears between two visits to 0. The shortest odd word doing that has the claimed length, by the same padding rule. Its cost differs by four.

**Number of queries.** Even unlimited word lengths cannot beat $D$ exact readings. For every disjoint pair of letter sets $H,N$ with $H$ nonempty, add a separate slider whose intervals are $\{1\}$ on $H$, $[0,1]$ on $N$ and $\{0\}$ elsewhere. Keep the same disjoint selector. Vary each slider price independently over positive numbers. Each such slider contributes twice its price to $K_{ab}(S)$ exactly when $a,b\in H$ and $S\subseteq N$.

These columns span the full $D$-dimensional coefficient space. For fixed endpoints apply subset inversion to recover contributions with neutral set **exactly** $N$ from the sums over its supersets. In the resulting block for $N$, the columns are symmetric matrices $\mathbf1_H\mathbf1_H^\mathsf{T}$ on the complement of $N$. Singletons give all diagonal directions. Subtracting those from the two-letter columns gives each symmetric off-diagonal direction. This proves full rank. The same lower bound holds with positive-width intervals, since sufficiently small thickening preserves a nonzero minor by continuity and the selector keeps all boxes disjoint.

Any word query is affine in the coefficients. Starting at strictly positive prices, fewer than $D$ queries leave a nonzero coefficient direction invisible to all those readings. Take a sufficiently small lift of that direction to the prices. All answers stay fixed, hence so do the next choices of a deterministic adaptive tester. The recovery construction guarantees some other reduced odd word distinguishes the two results. This proves the lower bound.

## Equal cubes attain both bounds

Even if every opening must be a translate of a single unit cube, neither bound improves. Compare [prescribing finite diagrams with congruent openings](../spaces/cube_diagram.md). Here the issue is how many trials can identify their costs for arbitrary returns.

In the parity construction for $k\ge3$, give **both** games one slider per subset $D$. Each letter in $D$ uses $[0,1]$, and each other nonzero letter uses $[1,2]$. Letter 0 uses $[2,3]$ if the parity matches the game, and $[1,2]$ otherwise. The selector is unchanged.

Thresholds from zero to one contribute the same cost on both sides. Thresholds between one and two reproduce the intended parity slider in the matching game and cost nothing in the other. Above two no movement is forced. Thus the first distinguishing word is unchanged and the gap becomes two. For $k=2$, pad the left challenge with three unused coordinates in $[0,1]$. On the right use three slides per letter. Each uses $[1,2]$ on that letter and $[0,1]$ otherwise. These reproduce the original right costs exactly.

For the query lower bound, realize any high, neutral and low classification with intervals $[2,3]$, $[1,2]$ and $[0,1]$. The cost column equals the desired one plus the cost for a threshold where all non-low letters are high and the rest neutral. That extra column itself uses only $[1,2]$ and $[0,1]$. Subtraction proves equality of **linear spans**. The lower bound still varies prices inside the positive orthant. It needs no negative physical charge. The rank checks now use only unit intervals.

Try `python -B lab/box_readings.py 3 --cubes --show puzzle`. The two five-dimensional designs first differ on a five-pass word, with costs 31 and 33 on $0,1,2,1,0$.

## Unknown rail price

Both sharp bounds continue to hold when only the total bills are observed. The known-price lower bounds still apply. For sufficiency, account for the rail using virtual slider charges. One unit handle held high at every opening contributes $2P$ to a round trip. One unit handle per letter, priced at $P/2$ and held high only at that letter, contributes $P$ per occurrence because consecutive letters differ. Together these account for exactly $(n+2)P$. Thus the data fit the same linear expansion with rail charge zero. This argument uses point intervals for accounting even if the physical device uses cubes.

Pass zero as the rail argument to both the learner and predictor to use this convention. It predicts the costs of reduced words. It does not recover the physical rail price or the cost of a forced backtrack. See [the isolated-setting example](../travel/return_words.md#predicting-without-a-rail-calibration).

## Evidence

[BoxReadings.lean](../../proofs/BoxReadings.lean) proves the simultaneous projection minimum for integer sliders, the threshold decomposition, recovery from odd reduced tests up to the stated length at a common rail rate, and the 31 versus 27 example. The general lower bounds, the optimal number of probes, the unknown-price argument and the reduction from continuous motion are mathematical proofs outside this file.

The [compiler and learner](../../lab/box_readings.py) use zero-based letters. Use exact costs for the learning procedure. The number of probes grows exponentially even though their lengths grow linearly. The [independent tests](../../lab/test_box_readings.py) compare a dynamic program over interval endpoints against the learned predictions on 25-letter words, check all shorter odd words in the lower examples through five openings and compute exact matrix ranks through four openings. The endpoint grid suffices because every projected coordinate starts at zero and changes only to an interval endpoint.

The theorem assumes a known model class and exact readings of minima. It is a result about travel costs. A test cannot certify that an unknown machine actually has rectangular openings. No printed mechanism or historical priority is claimed.
