# One more move can save arbitrarily many states

Take a binary puzzle with exactly 117,649 different shortest solutions. If they all have length 17, it needs at least **34 states**. If they all have length 18, **31 states suffice** and this is optimal. A longer solve can require a smaller machine, even when the number of shortest wins stays fixed.

Let $S(d,K)$ be the minimum in the [binary state theorem](../universal/solution_size.md#minimum-state-theorem). Consider the largest possible saving
$$
G(d)=\max_{1\le K\le 2^d}\big(S(d,K)-S(d+1,K)\big).
$$
**Theorem.** For every sufficiently large $d$, the maximum saving has order $d/\log d$. In the other direction, the increase in the required states can never exceed one. The bounds concern the state count of a machine over a binary alphabet with unit action costs, accepting longer wins freely.

## A family of exact drops

Use an odd prime $p$, put $r=\lceil\log_2 p\rceil$ and $\eta=r-\log_2p$. Choose $m=\lceil1/\eta\rceil\ge4$. Thus $m$ is the first exponent for which $p^m$ can fit in fewer than $mr$ binary positions. It requires exactly $mr-1$ because $1\le m\eta<2$.

Take $K=p^m$. At depth $d_0=mr-1$ the only possible nontrivial block plan is the unsplit count. Every proper power $p^j$ with $1\le j<m$ needs exactly $jr$ letters, so any split needs $mr$ letters. At depth $mr$, every nontrivial split uses all available length. The least overhead is obtained by using the largest number of blocks, namely $m$ copies of $p$. This also beats the padded unsplit option. Substituting in the state theorem,
$$
S(mr-1,p^m)=2mr-2,\qquad S(mr,p^m)=2mr+1-m.
$$
The saving is $m-3$.

| Local count | First shortening exponent | Shortest lengths | Minimum states | Tilts using six commands per letter |
|---|---:|---:|---:|---:|
| 7 | 6 | 17 → 18 | 34 → 31 | 102 → 108 |
| 31 | 22 | 109 → 110 | 218 → 199 | 654 → 660 |

For seven the split uses six three-bit blocks, each permitting any word except 111. The short version takes the first $7^6$ length-17 strings in binary order. Only the count of winners is held fixed. The words and the rules change.

## Why a larger saving is impossible

Write $\ell(k)=\lceil\log_2 k\rceil$. If a minimizing plan at $d+1$ fits at $d$, the shorter machine can use it and save at least one state. Otherwise its block lengths sum to $d+1$. Let $\eta_i=\ell(k_i)-\log_2 k_i$ be their fractional excesses. These sum to at least one since $K\le 2^d$.

Choose an inclusion-minimal subcollection of $t$ terms summing to at least one. Their total is less than two. Merging their blocks into one reduces their required length by exactly one. The new overhead is the old overhead plus $t-2$. Since the baseline also drops by one, the state saving in passing to the longer length is **at most $t-3$**.

All selected excesses are positive. For any of their block counts,
$$
\eta_i\ge-\log_2(1-2^{-\ell(k_i)})\ge 2^{-\ell(k_i)}/\ln2.
$$
Discard one of the selected terms. The remainder sums to less than one. Applying the arithmetic-geometric mean inequality to the remaining $t-1$ powers gives
$$
(t-1)2^{-(d+1)/(t-1)}<\ln2.
$$
Thus $(t-1)\log_2((t-1)/\ln2)<d+1$, giving the required upper bound. The one-state bound for an increase follows by adding a forced letter.

## Matching order at every sufficiently large length

For large prescribed $d$ choose $r=\lceil3\log_2 d\rceil$. Take a prime in
$$
2^{r-4r/d}<p\le2^{r-2r/d}.
$$
This uses the existing [Baker–Harman–Pintz short-interval theorem](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=1). At the upper endpoint $x$ the available interval has length $x(1-2^{-2r/d})$ of order $d^2\log d$, which eventually exceeds $x^{0.525}$ since $x$ has order $d^3$. The only use of this theorem is to guarantee a local count in that interval. For an unbounded sequence of drops alone the ordinary prime number theorem suffices by taking primes arbitrarily close in relative size to powers of two from below.

Now $2r/d\le\eta<4r/d$, so $d/(4r)<m\le d/(2r)+1$. Thus $d_0=mr-1\le d$, and the example already yields a drop of order $d/\log d$ at $d_0$.

To move the drop to the precise desired length use
$$
S(e+s,2^s K)=s+S(e,K).
$$
Adding $s$ blocks of count two costs no overhead. Conversely split each even block of a longer plan into its constituent factors of two and its odd part, discarding an odd part equal to one. The length sum stays unchanged and overhead cannot increase. Remove $s$ of the resulting two-blocks. This proves the identity by the minimum state theorem. Use $s=d-d_0$ at both lengths, with the same final count $2^s p^m$. This completes the matching bound.

## Reproduce

Run `python -B lab/test_state_drop.py` from the root. The [checks](../../lab/test_state_drop.py) enumerate the 32 possible ordered splits of six copies of seven, verify the binary width changes for both examples, and check the padding identity for every count through length eight. The [block constructor](../../lab/solution_size.py) accepts the displayed block plans directly. Independent searches of all six commands on the [voxel arrays](../tilt/tilt_depth.md) count 117,649 shortest wins on both first designs and $31^{22}$ on both second designs. The former use 15,961 and 13,970 open cells. The latter use 249,741 and 229,552.

The discrete minimum-state theorem and the upper bound of one for a state increase are [checked in Lean](../../proofs/BlockSize.lean). The asymptotic saving, physical compiler and cell counts are outside those proofs. The state minimum does not imply an optimal physical volume or a reduction in human effort. No hardware trial has been conducted.
