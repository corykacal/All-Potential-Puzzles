# Which long-run prices can one player produce?

Suppose a designer has several candidate mechanisms and wants the **same sequence of choices** to give a particular combination of low and high prices on them. This question has a geometric answer. Finite calculations give inner and outer bounds converging to the full set of achievable rates. Even a single periodic instruction stream can come arbitrarily close to any chosen point.

## What is being measured?

Use $d$ devices with the [convex passage rules](../gates/convex_words.md#model-and-test) on the same $k\ge2$ labels. Each device has its own compact disjoint convex openings, norm on slider motion, reset at zero and positive rail price $P$. Each minimizes one bill independently. We share the crossing instructions across the devices. Optimizing poses can differ and can depend on the whole word.

For a nonempty reduced word $w$ of length $n$, let $f(w)$ be the minimum slider travel through those openings from and back to zero. Write $F(w)=nP+f(w)$. For odd lengths the full trial costs $T(w)=F(w)+2P$. Even blocks are useful inside a longer trial. The **rate set** $K$ consists of all limits of the vectors $F(w)/n$ as lengths tend to infinity. One can restrict to odd complete trials and use $T$ without changing $K$.

In each coordinate let $C$ be twice the largest norm of a pose in any opening of that device. Then $0\le f(w)\le nC$. For arbitrary blocks whose concatenation stays reduced,

$$
0\le F(u)+F(v)-F(uv)\le C.
$$

Join at reset for the first inequality. Cut an optimal list and charge its two new reset trips for the second. In particular adding or removing a last letter changes $F$ by at most $P+C$ using triangle inequality, proving the parity claim. The rate set is nonempty and compact by boundedness and a diagonal choice of longer words.

## Closing a route

Take a reduced lap $l$ whose first and last labels differ. Its periodic mean $q(l)$ is $P$ plus the minimum slider length around one cycle divided by $|l|$, including the edge from its last pose back to its first.

To prove this, close any list for $l^t$ by replacing the two reset trips by a direct edge. Average the poses in the same position over the $t$ copies. Convexity keeps these averages legal and the norm of each average edge is at most the average edge length, also across the wrap. Conversely cut a minimizing cycle repeated $t$ times and pay at most $C$ extra to reset. Hence
$$
0\le F(l^t)-t|l|q(l)\le C.
$$
Rational hulls and rational weighted Manhattan travel give a rational linear program for $q(l)$, regardless of how long the lap will run.

For each block $w$ of length $n$, close it as-is if possible. Otherwise append one different letter. Write $q_w$ for that lap's mean. Its cyclic slider length $s$ satisfies $f(w)-C\le s\le f(w)+C$. Cutting and discarding the optional extra visit costs at most $C$, and inserting that visit via reset costs at most $C$. If the lap has length $n+e$, then
$$
-C\le F(w)-nq_w=f(w)-s+e\,s/(n+e)\le 2C.
$$

## A certified approximation

Let $K_n$ be the convex hull of these vectors $q_w$ for all reduced blocks of length $n$. Then

$$
K_n\subseteq K \subseteq K_n+\prod_{j=1}^d [-2C_j/n,2C_j/n].
$$

For the outer bound partition a long word into length-$n$ blocks and a final remainder. Each full block differs from $nq_w$ by between $-C$ and $2C$. Joining them loses at most a further $C$ per join. The bounded remainder vanishes after normalization and passage to a limit.

For the inner bound take any finite mixture of periodic means. Give each lap a long run of whole repeats, rounding repeat counts so the **time fractions** approach the desired weights. Insert one different letter at each join where equal labels would meet, including the closing join. This is possible even with only two labels. For a fixed number of runs, the total error from cuts, joins and extra letters stays bounded as lengths grow. Closing the resulting long word changes its total bill by at most $C$. Thus periodic means approximate the entire mixture. They lie in $K$ and $K$ is closed. Together these estimates prove that $K$ is convex and periodic means are dense.

Every point is also attainable as a limit along **all prefixes of one infinite instruction stream**. Choose laps with means converging to the point. Repeat lap $j$ enough that the total length so far exceeds $j^2$ times the length of the next lap, using the one-letter join rule. Up to any prefix the completed runs have errors bounded by a constant per run. The number of runs divided by length tends to zero and the unfinished lap occupies a vanishing fraction. Weighted averages of the completed lap means therefore converge to the target.

For two labels $K$ is just the one vector of rail prices plus respective distances between the two openings. For three labels the point openings $1,2,3$ on one device and $1,3,2$ on the other, with unit prices, give the full triangle with corners $(2,3),(3,2),(2,2)$. Each edge contributes one of these three vectors including rail, and alternating its endpoints realizes it.

## Arbitrary accuracy and undecidable equality

For two devices let $r=\max_{y\in K}|y_1-y_2|$. This is the limit of the largest absolute price difference divided by length at **each** odd length. Compactness gives the upper limit, and a maximizing infinite instruction stream gives the lower one. The previous inclusions place $r$ between the maximum sampled absolute difference and that maximum plus $2(C_1+C_2)/n$.

Let $U$ be the supremum of $|T_1(w)-T_2(w)|/|w|$ over all complete trials. For odd lengths $m>n$ the closing estimate gives the upper bound
$$
r+\frac{2(C_1+C_2)+2|P_1-P_2|}{n+1}.
$$
Take the maximum of this bound and the exact maximum up to $n$. Use the same finite maximum and $r$ as lower bounds, bracketing $r$ as above. This computes $U$ to arbitrary precision. It can involve exponentially many LPs.

In particular, **the absolute bill gap is uniformly bounded if and only if $r=0$**. In that case closing a word proves a bound of $2(C_1+C_2)+2|P_1-P_2|$ at every length. For instance shifting both point openings $1,2$ to $2,3$ increases the bill by two on every word at unit prices and leaves the rate unchanged.

Even deciding $r=0$ is impossible for three rational polytope openings. The [third-passage construction](third_passage.md) has either identical prices or arbitrarily large absolute gaps. There is no computable strictly positive lower bound on nonzero $r$ as a function of input bit length. Such a bound combined with the approximation would decide equality to zero. This obstruction applies to $U$ too on the same instances.

## Evidence and earlier results

The approximate additivity above fits [Cuneo, Theorem 1.2](https://arxiv.org/pdf/1909.08643#page=2), which gives an equivalent continuous additive potential to sublinear error. For computable continuous potentials on transitive shifts of finite type, [Burr, Schmoll and Wolf, Theorem 5.8](https://arxiv.org/pdf/1706.07973#page=29) establish computability of the rotation set. The [four-label example](rate_prior.md#prior-results-and-scope) discusses related boundedness theorems and shows why searching for an exact maximizing period can fail. Our direct construction gives a geometric error box and periodic witnesses directly from the openings, without first computing a continuous potential.

Run `python -B lab/route_rates.py` and `python -B lab/test_route_rates.py`. The [calculator](../../lab/route_rates.py) uses exact fractions and the rational simplex implementation. The [tests](../../lab/test_route_rates.py) cover the triangle, the shifted pair, a sloping opening, lap bounds and invalid inputs. This is an offline model of ideal movement. There is no assertion about real tolerance, player memory or how easily someone can find the optimizing sequence.
