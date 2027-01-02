# When three openings need infinitely many price states

For one fixed mechanism, two rational meters suffice for a sharp difference between pricing **one** word and pricing **all** words. Every rational blend has an exact finite deterministic additive machine. Every irrational blend needs infinitely many states in that model. Its three handles and three full-dimensional openings realize every rational number strictly between zero and one as a price breakpoint of some word.

## What is classical

* **Half steps.** For a fixed word, place all visit coordinates in one vector. Gate walls of the form $\pm x_i\pm x_j=k$ or $2x_i=k$ for integer $k$, unary integer bounds and the creases of the absolute movement costs belong to the affine type $C$ arrangement. [Lam and Postnikov, §12 and Example 13.2](https://arxiv.org/pdf/1202.4015#page=14) identify its vertices with the half grid. On each closed cell in a bounded signed gate product the bill vector is affine. Thus each bill is a convex combination of bills on half-grid visits, including when the feasible region lies on faces.
* **Touring and work functions.** [Polishchuk and Mitchell, §§2.2–2.3](https://www.cccg.ca/proceedings/2005/78.pdf#page=2) give the Manhattan touring formulation. [Bubeck et al., §2.1](https://arxiv.org/pdf/2009.08266#page=5) use the least cost to serve a sequence and finish at a specified point. This function is 1-Lipschitz in the movement metric. Here the word is supplied and the bill is an offline optimum. The [continuous model](../gates/convex_words.md#model-and-test) justifies the reduction from actual crossings to ordered visits.
* **Determinization.** [Allauzen and Mohri, §3](https://cs.nyu.edu/~mohri/pub/twins.pdf#page=7) keep remainders in weighted subsets. [Almagor, Arbel and Sheinvald, §2, Theorem 2.2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol380-lics2026/html/LIPIcs.LICS.2026.5/LIPIcs.LICS.2026.5.html) recall the bounded-gap criterion for integer min-plus automata. For finitely many half-grid settings, subtracting the minimum work value bounds the remainder at each setting by the diameter. If all movement costs share a positive unit, only finitely many normalized vectors occur. This suffices to compare two machines on all legal words by a finite product with a cumulative weight difference. At a repeated product state with a legal completion, two different differences already witness disagreement on at least one completion. Include the legal-word recognizer in that product.
* **Binary chain.** With $s_i=(1+\sigma_i)/2$ the energy below is a ferromagnetic Ising chain with coupling $H/2$, fixed endpoint spins and local fields $-u/2,v/2,0$ up to additive constants. [Iglói, §2](https://arxiv.org/pdf/cond-mat/9403029#page=4) relates commensurate fields to walks in a finite interval for zero-temperature correlations. Here each prescribed field sequence comes from a puzzle word. A continuation test will distinguish the exact price states.

There is a direct common rounding rule behind the first point. Write $x=m+z$ with $m$ a nearest integer. Choose one uniform $\theta\in(0,1/2)$ for all coordinates and visits and replace $x$ by
$$
R_\theta(x)=m+\tfrac12\operatorname{sign}(z)\,\mathbf1_{|z|\ge\theta}.
$$
Ties between nearest integers give the same answer. The map is odd, monotone and commutes with integral translations, so every signed comparison survives. It fixes the zero reset. Its expectation is $x$, hence monotonicity gives $\mathbb E|R_\theta(x)-R_\theta(y)|=|x-y|$. Sorting the finitely many offsets $|z|$ lists the convex combination explicitly. This proves exact scalar minimization. Joint caps can require interpolation. In the [segment example](../gates/convex_words.md#a-price-trade-at-the-first-crossing), limits $(13/2,11/2)$ force the quarter point. [Offset](../tracks/half_detent.md) gives a complementary scalar example in which a half step is mandatory.

## Three full-dimensional openings

Use the [odd reduced words](../gates/convex_words.md#model-and-test) on $A,B,C$, rail price one and reset zero. The goal is to go from rail position zero to three and reset all three handles. Take $(h,x,y)\in[0,2]\times[-1,3]^2$ with positive prices $H,u/2,v/2$ respectively.

| Opening | $h$ | $x$ | $y$ |
|---|---|---|---|
| $A$ | $[1,2]$ | $[h,3]$ | $[-1,0]$ |
| $B$ | $[1,2]$ | $[-1,0]$ | $[3-h,3]$ |
| $C$ | $[1,2]$ | $[-1,0]$ | $[-1,0]$ |

All three openings have interior, pairwise separation at least one and exclude the reset. Each active $x$ or $y$ forms an isolated peak because the word has no adjacent equal letters. Its neighbors are nonpositive. Replacing all inactive values by zero and taking each peak at its lower bound minimizes both variations for fixed $h$. Thus the minimum bill of a length-$n$ word with $n_A,n_B$ visits to $A,B$ is

$$
n+2+2H+u n_A+v n_B+\min_{s_i\in[0,1]}
\left(H\sum_{i=0}^n|s_{i+1}-s_i|+
 u\sum_{i:w_i=A}s_i+v\sum_{i:w_i=B}(1-s_i)\right),
\qquad s_0=s_{n+1}=0.
$$

Here $s_i=h_i-1$ on visits. Moving from zero to the opening range and back adds the fixed $2H$ to the variation charge for $s$. Thresholding all $s_i$ at one uniform level in $(0,1)$ preserves the expression in expectation, so binary choices suffice. Recompute the peaks after thresholding.

## Exactly when a finite additive machine exists

The machine starts in one fixed state. Each letter deterministically changes state and adds a real charge. A final charge can depend on the last state. Require correct bills on all odd reduced words. There is no requirement to reject invalid inputs.

**Theorem.** A finite such machine exists precisely when
$$
u/v\in\mathbb Q\quad\text{or}\quad u+v>2H.
$$

**Proof.** Set aside the fixed and per-letter terms $n+2+2H+u n_A+v n_B$. Let $W(z)$ be the least binary cost after the prefix with permission to move to $z\in\{0,1\}$ at the end. Start at $(W(0),W(1))=(0,H)$. With local penalties $\ell_A=(0,u),\ell_B=(v,0),\ell_C=(0,0)$ the next vector is
$$
W'(z)=\min_{r\in\{0,1\}}\big(W(r)+\ell(r)+H|r-z|\big).
$$
The answer uses $W(0)$. Put $\Delta=W(1)-W(0)$. The increment of $W(0)$ is $\min(\ell(0),\Delta+\ell(1)+H)$. The new $\Delta$ is the old one plus $u,-v,0$ respectively, clipped to $[-H,H]$. Thus each reachable difference gives one sufficient state.

Every difference is also necessary. Start with $C$ and encode each nontrivial update by $AC$ or $BC$. These prefixes and their extensions are legal. Append $(BC)^k$ with $k=\lceil 2H/v\rceil$. Serving all $B$'s at one then resetting costs $W(1)+H$. Any visit to one costs at least this much including the reset. Serving them all at zero costs $W(0)+kv\ge W(1)+H$. Consequently the suffix increases the entire bill by $(2+v)k+\Delta+H$. Prefixes reaching the same deterministic state would have the same increment, even allowing final charges. The minimum state count is exactly the number of reachable differences.

Write $L=u+v$.

* For rational $u/v$, write $u=pg,v=qg$ with coprime positive integers $p,q$. Each difference belongs to $(\{H,-H\}+g\mathbb Z)\cap[-H,H]$. This set is finite even if $H/g$ is irrational.
* For $L\le2H$, start at $H$ and choose $A$ if $\Delta\le H-u$, otherwise $B$. This is rotation by $u$ modulo $L$ on $(H-L,H]$. Irrational $u/v$ gives infinitely many distinct differences.
* For $L>2H$ and irrational $u/v$, an unclipped trajectory ignoring $C$ advances by $u$ modulo $L$ whatever letters it uses. The image of $[-H,H]$ misses an open arc. An irrational rotation from either endpoint must hit that arc in finite time. Indeed the pigeonhole principle gives a positive multiple of the step arbitrarily close to zero modulo $L$ from one side or the other, and its forward multiples form an arbitrarily fine net. Thus each run of unclipped updates from either endpoint has bounded length. Every clip resets to an endpoint, giving only finitely many possibilities. $\square$

For example $u=1,v=\sqrt2$ needs infinitely many states at $H=4$ but finitely many at $H=1$. Bounded differences alone do not suffice. A two-entry real work vector still evaluates any given word.

**Exact count when $L\le2H$ and $u/v$ is rational.** Set $N=\lfloor 2H/g\rfloor$. The rotation visits $H-ig$ for $0\le i<p+q$. Each larger index through $N$ follows by a $B$ update from index $i-q$. Repeated $B$ reaches $-H$, and the reflected argument interchanging $A,B$ reaches the other lattice. These lattices coincide for integral $2H/g$, giving $N+1$ states. Otherwise they are disjoint, giving $2(N+1)$.

## Why three openings are necessary

Take any two bounded signed openings with a fixed finite sample set in each that suffices for every word, as supplied by common rounding. Allow arbitrary positive real prices. For words starting in $X$ the only possibilities are $X(YX)^r$. Write $m$ for the smallest weighted movement distance between samples in $X$ and $Y$. A pair of letters takes a sample $i$ in $X$ through $Y$ to $j$ in $X$ with excess
$$
e_{ij}=\min_{y\in Y}\big(d(i,y)+d(y,j)\big)-2m\ge 0
$$
where $Y$ denotes its samples. If $e_{ij}=0$ then $e_{ii}=0$ by using the same middle sample.

Subtract the rail charge and $2rm$ from the optimum. The remainder is the least total excess plus the distances from and to reset. It is uniformly bounded above by twice the reset distance to a nearest-pair sample in $X$, since the corresponding pair can be repeated. There are finitely many edge costs, so the number of positive excesses on any optimal route is uniformly bounded and the remainder takes finitely many values. Every sufficiently long optimal route therefore contains a zero-excess edge. Insert a zero-excess self-loop there to obtain a route one pair longer. The remainder is eventually nonincreasing, hence eventually constant.

The other starting letter has the same argument. A finite machine can record each start and the finite initial lengths, then charge the fixed increment per pair forever. One opening permits only one reduced word. Thus three openings are minimal for failure of finite deterministic pricing in this class. The [two-opening ambiguity construction](residual_counts.md) shows how complicated the initial lengths can be.

## Every rational dial setting is a breakpoint

Fix $H=3/2$ and blend two rational meters with weights $1-t,t$ so that $u=1+t$, $v=2-t$. The rail retains unit price. Then $L=2H=3$. For reduced $t=a/b$ the exact number of states is $d+1$, where
$$
d=\frac{3b}{\gcd(3,a+b)}.
$$
Indeed $u/L$ has denominator $d$ in lowest terms. Irrational settings require infinitely many states.

For **each** rational $t_0\in(0,1)$ use the rotation rule at $t_0$ starting at $H$. The first $d-1$ updates land strictly in the interior. The last would return to $H$ from $H-u$. Use $B$ on that last update instead, reaching $-H$. Encode the fixed choices by the legal prefix construction above. Near $t_0$ the first $d-1$ updates stay interior and $W(0)$ there is affine. Both increments $u,-v$ have derivative one, so the final difference before clipping is $-H+d(t-t_0)$. The last $B$ adds
$$
v+\min(0,d(t-t_0))
$$
to $W(0)$. The bill has a slope drop of exactly $d$. Conversely every individual word is the minimum of finitely many rational affine lines by the binary formula. Its interior breakpoints are rational. The union over words is therefore exactly $\mathbb Q\cap(0,1)$.

The $d$ visits to $A,B$ are minimal for such a breakpoint. At a fixed $t_0$ the first possible change of clipping branch requires a segment from one endpoint to either endpoint with no intervening clip, ignoring $C$. Both endpoints are equal modulo three and each step adds $u$ modulo three, so this needs at least $d$ steps. Strict clips in earlier segments restart at a constant endpoint and give affine charges locally.

This complements the [finite experiment for one word](../spaces/meter_probes.md). The [four-opening construction](../spaces/growing_front.md) programs an entire rational frontier. Here three openings tie a single breakpoint to the **exact** memory required to price every route at that setting. No fixed finite subdivision of the dial works for every word. Even a deterministic finite machine adding fixed budget sets by Minkowski sum and allowing a final set cannot give every word's exact upper budget profile. Taking the infimum at an irrational blend would turn that machine into a forbidden scalar machine. Machines minimizing over alternative runs are outside this lower bound.

**Nonnegative variant.** Shift the two coordinates $x,y$ up by one in the table and outer region, keeping reset at zero. For each coordinate with at least one peak this adds two units of travel, one at each end of its sequence of peaks. Between peaks the old travel remains optimal by taking inactive values at one. With no peak, keep that coordinate zero. This adds $u$ if $A$ occurs and $v$ if $B$ occurs, computable with two presence bits. Adding or subtracting these charges preserves the finite-state criterion and all slope drops. The exact state count above is for the unshifted table.

[Exact checks](../../lab/test_signed_prior.py) compare movement in the three coordinates against the recursion, count reachable differences, test the distinguishing suffix and measure the predicted slope drops. Run `python -B lab/test_signed_prior.py`. This is a model of continuous constraints. Mechanical enforcement and fabrication remain open.
