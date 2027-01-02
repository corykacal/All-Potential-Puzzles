# The fewest slots for a prescribed period in a finite p-group

An on/off table needs **exactly 32 slots** for the binary example below. Even when only the period is prescribed, a repeat count large enough to clear unwanted moves can force the device to grow. The largest order of an individual control gives only part of the cost.

Use the [prime-power model](power_prime.md) with permutations $X,Y$ generating a finite $p$-group. Products follow traversal order. Fix a positive repeat count $e$ and a stride $K$ that is a positive power of $p$, so $K\ge p$. At address $i\ge0$ observe the entire permutation
$$
W_i=D(Ki+2)^e,\qquad D(t)=X^tY^t(XY)^{-t}.
$$
A query uses $4e(Ki+2)$ moves when inverses count separately. Reverse and invert to reset. We count permutation slots, with no assumptions about routing, tolerances or user trials.

**Theorem.** Prescribe a least period $n>1$, necessarily a power of $p$. Write $M=Kn$ and let $E$ be the largest power of $p$ dividing $e$. Among all pairs whose outputs have that least period, the minimum slot count is
$$
\begin{cases}
M & E=1,\\
p^2 E & E>1,\ M=p^2,\\
\max(pM,p^3 E) & E>1,\ M\ge p^3.
\end{cases}
$$
We are free to choose the table entries here. Every prescribed table of that least period obeys the lower bound if realizable, and an arbitrary prescribed table may cost more. In particular the minimum is $pKn$ when $e=p$, which for $K\ge5$ is below the cost of the square-grid construction.

The factor $e/E$ is a unit modulo the exponent of the generated group. Raising to this power has an inverse power map, so it preserves and reflects equality. We may use $e=E$ throughout the proof.

## An optimal on/off device

Take $p=2$, $K=8$, $e=2$, $n=2$. Label slots $0,\ldots,31$.

* $X$ advances by one modulo 16 inside each half.
* $Y$ toggles bit 2 when the slot is divisible by four. When its residue modulo 16 is two, it toggles bit 4 instead. It fixes the remaining slots. Bit 0 is the least significant.

The two moves belong to a binary tree group because each bit changes by a function of lower bits alone. The orders of $X,Y,XY$ divide 16. Direct evaluation at $t=2,10$ gives identity at even addresses and a toggle of bit 4 on slots congruent to 0 or 1 modulo 8 at odd addresses. This realizes a faithful copy of the two-element group. The [checker](../../lab/test_power_prime.py) tests every slot. The device simultaneously minimizes repeat count for this address convention, largest control order and slot count. Indeed an odd repeat count cannot give an identity at $t=2$ unless $X,Y$ commute, and a nonconstant table requires largest order at least 16.

## Why the lower bounds differ

For the largest order $R$ of $X,Y,XY$, the output has period $R/\gcd(R,K)$ since all three orders divide $R$. This proves the restriction on $n$ and forces $R\ge M$. Any permutation of prime-power order has a cycle of its full order, giving at least $M$ slots.

On each orbit of size $p^r$ use the [tree coordinates](power_prime.md#factoring-the-letters-without-leaving-a-single-finite-p-group) of the iterated cyclic wreath product $P_r$. The leaves have $r$ digits in base $p$. At each node a permutation translates the next digit by an amount depending only on the prefix. For each level sum the translations over all nodes of that level modulo $p$. These sums are homomorphisms, since composition permutes the summands.

A permutation in $P_r$ acts as one full cycle on the leaves exactly when every level sum is nonzero. This is the finite version of the [transitivity criterion recalled by Steinberg](https://arxiv.org/pdf/math/0607563#page=3). Indeed a full cycle of prefixes extends to the next level exactly when traversing it once gives a nonzero translation of the next digit. In particular for $r\ge1$ the power $g^{p^{r-1}}$ is entirely determined by the sums. If $g$ is a full cycle it translates the last digit by the last sum uniformly on all prefixes. Otherwise all cycles have length dividing $p^{r-1}$ and this power is identity. Either way it is central in $P_r$ and has order dividing $p$.

Assume $E>1$. We use three consequences.

1. **At least $pM$ slots.** Otherwise every orbit has size at most $M$. On all of them the $(M/p)$th powers of $X,Y,XY$ are central of order dividing $p$. Replacing $t$ by $t+M/p$ therefore changes $D(t)$ only by such a central factor. It vanishes after $E$ repeats, contradicting least period $n$ by giving period $n/p$.
2. **At least $p^2 E$ slots.** Otherwise every orbit has size at most $pE$. The first digit is fixed by $D(t)$ since translations commute. Each first-digit block then has size at most $E$ and its entire action dies on raising to $E$. A singleton orbit is fixed anyway.
3. **At least $p^3 E$ slots if $M\ge p^3$.** Below that size it remains only to consider orbits of size $p^2 E$. In each first-digit block, of size $pE$, the $E$th power of the restriction of $D(t)$ is determined by its level sums. To track those sums for a product, track where each first digit goes and add the sums for the internal moves along that route. For any move $g$, $g^p$ fixes the first digit and $g^{p^2}$ also has zero internal sums on each block. Thus the tracked data for $D(t)$ are unchanged by any shift of $t$ divisible by $p^2$. In particular the shift $M/p$ again forces period $n/p$.

## Two cases with a single counter

For $E=1$ use $L=M/p$. For $E>1$ and $M=p^2$ use $L=pE$. Label slots by $j+ph$ with $0\le j<p$, $0\le h<L$. Use $X$ adding one modulo $pL$, and $Y$ subtracting one on $j$ alone modulo $p$. These lie in a $p$-group since digit changes depend only on lower digits. The move $XY$ fixes $j$ and advances $h$ just when $j=p-1$. Thus $D(t)$ fixes $j$ and translates $h$ by
$$
v_j(t)=\left\lfloor\frac{j+t}{p}\right\rfloor-t\,[j=p-1],
$$
where brackets indicate truth values. Successive answers change this translation after repetition by
$$
E(K/p)(1-p[j=p-1]).
$$
This increment has order $n$ modulo $L$ in the first case and order $p=n$ in the second.

## The larger case with one extra digit

Now $E\ge p$ and $m=M/p\ge p^2$. Use the same pair $(j,h)$ with $h$ modulo
$$L=\max(m,pE),$$
and add a final digit $z$ modulo $p$. This gives exactly $p^2 L=\max(pM,p^3 E)$ slots. Keep $X$ unchanged. Let $Y$ subtract one on $j$ as before and add $f(h)$ to $z$ if the **old** $j$ was $p-1$. Again both moves lie in the tree group. We choose a function $f$ so that a shift of $n$ addresses is invisible while a shift of $n/p$ is detectable.

Let $T$ shift the input of a function by one, so $(Tf)(h)=f(h+1)$. Over $\mathbb F_p$ put $x=T-1$. We have $x^L=T^L-1=0$. Set
$$
r=\min(L,E+m-2),\qquad f=x^{L-r}\mathbf 1_{\{0\}} .
$$
Then $x^r f=0$ but $x^{r-1}f$ is the constant function one, since $(T-1)^{L-1}=1+T+\cdots+T^{L-1}$ in characteristic $p$. In particular, a polynomial in $x$ acts nontrivially on $f$ if its lowest nonzero degree is below $r$. Multiply by a further power to isolate that term.

Fix $j,t$, writing $A=\lfloor(j+t)/p\rfloor$ and $v=v_j(t)$. The first two digits of $D(t)$ still give $(j,h+v)$. Its addition to $z$ is
$$
c_j(t) f(h+A),\qquad
c_j(t)=\#\{1\le b\le t:j+b\equiv p-1\bmod p\}-t[j=p-2]
\quad\text{in }\mathbb F_p.
$$
Indeed the $Y$ steps visit the low digits $j+t$ down to $j+1$ at fixed counter $h+A$. The inverse $XY$ steps subtract a contribution only at $j=p-2$, where $XY$ keeps the counter fixed. After $E$ repeats, the counter advances by $Ev$ and the addition to $z$ as a function of the initial counter is
$$
c_j(t)T^A\sum_{b=0}^{E-1}T^{bv} f
=c_j(t)T^A (T^v-1)^{E-1} f.
$$

For a shift $t\mapsto t+p b$ with $b=m$ or $m/p$, the coefficient $c_j$ stays fixed since $p\mid b$. The new $A$ is $A+b$ and the new $v$ is $v+ub$, where $u=1-p[j=p-1]$ is prime to $p$. In the ring of polynomials modulo $x^L$,
$$
T^b=1+x^b,\qquad T^{ub}-1=(1+x^b)^u-1 .
$$
These identities also hold for negative $u$ since $1+x^b$ is invertible. Put $F=T^v-1$, divisible by $x$. Its change $G=T^v(T^{ub}-1)$ is divisible by $x^b$. Apart from the unchanged prefactors the difference in the additions is given by
$$
(1+x^b)(F+G)^{E-1}-F^{E-1}.
$$
Every term is divisible by $x^{E-2+b}$. For $b=m$ this kills $f$, and $Em$ is divisible by $L$, so the counter also agrees. This proves period $n$.

For $b=m/p$, take $t=2$ and $j=p-2$. Then $A=v=1$, $u=1$, $c_j=-1$, even for $p=2$. Thus $F=x$ and $G=(1+x)x^b$. The term of lowest degree is $(E-1)x^{E-2+b}$, with nonzero coefficient because $p\mid E$ and $b>1$. Its degree is strictly below $r$. Indeed $b<m$ and $E+m/p\le 2L/p\le L$. Therefore the added digit distinguishes addresses 0 and $n/p$. Since $n$ is a prime power and already a period, it is the least period.

## Reproduction and scope

Run **python -B lab/test_power_prime.py**. The [tests](../../lab/test_power_prime.py) check the on/off pair and 13 minimum-size examples for primes two through seven. They evaluate the unreduced words on all slots over a period of the raw powers. Independently they test the universal compiler's factor lemma on all 128 elements of $P_3$ for $p=2$ and 81 elements of $P_2$ for $p=3$, then replay four noncommuting tables by direct square-lamp permutations.

The lower bound and general constructions are mathematical arguments outside the proof assistant. Minimizing slots does not impose any separate upper bound on the orders of the controls. The results concern exact period and full-permutation observation. A different observation or allowing the controls to generate groups of mixed order changes the problem.
