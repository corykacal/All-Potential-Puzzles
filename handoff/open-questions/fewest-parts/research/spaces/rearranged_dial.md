# Rearranged digits stay cheap

**The natural explicit candidates for a hard prescribed list are cheap. Bit reversal of $L$ bits, and every list obtained from the [cube dial](cube_dial.md) by permuting the digit values on each line and choosing which line is most significant, is offered as an interval dial with $21+r_A+r_B+r_C\le 3\cdot2^{\lceil L/3\rceil}+21$ stages, at most 739 permanent rows and the same margin $1/(2M)$. So these families stay at exponent $1/3$.** The spectral route suggested for an explicit bound is empty: the comparison matrix of *any* list has sign rank at most two. Any lower-bound argument that uses only inclusions of supports, divisibility and the 2-skeleton cannot beat $D^{1/3}$, because with free labels every list is realized at cube-dial cost. The counting bound also sharpens to a trade-off between stages and permanent rows. With few permanent rows, almost every list needs order $D^{2/3}$ stages. No explicit family with an exponent above $1/3$ is found here, and no reduction to a standard open problem is proved.

## Try it

Take radix two: three lines $A,B,C$ with active vertices $0,1$, and the eight optional triangles $A_iB_jC_k$, which kill $x^{1+4i+2j+k}$. In the cube dial the forward score gives stride $4$ to $A$, $2$ to $B$ and $1$ to $C$, and raising the caps reads $1,2,\ldots,8$. Give stride $1$ to $A$, $2$ to $B$ and $4$ to $C$ instead. The triangle $(i,j,k)$ now sits at position $i+2j+4k$. Raising both caps one step at a time reads

$$1,5,3,7,2,6,4,8,$$

which is $1+\mathrm{rev}_3(p)$ at position $p=0,\ldots,7$, the bit-reversal list. Nothing else in the housing changed.

## The model

This restates [the cube dial](cube_dial.md#two-resource-bounds) and [the loop dial](loop_dial.md#model-and-bounds).

* A **stage** is a vertex. A device has $n$ stages. A *face* is a set of at most three stages. There are $N=n+\binom n2+\binom n3$ nonempty faces.
* A **row** is a vector of nonnegative weights on the stages and a cap. The *score* of a face on a row is the sum of its weights. A face *passes* a row when its score is at most the cap.
* A **permanent row** has a fixed cap. An **adjustable row** has a cap chosen by the setting. There are two adjustable rows, the first (forward) and the second.
* A **setting** is a choice of the two adjustable caps. Its *support complex* $K$ is the set of faces that pass every row. It is closed under taking subfaces because weights are nonnegative.
* The **lap** is a fixed triangular loop, present at every setting used. Its **order** at a setting is the least $k\ge1$ such that the $k$-th power of the lap is contractible in $K$, or infinity. Only the 2-skeleton matters.
* A **numerical menu** offers every order $1,\ldots,D$. A **prescribed list** (a permutation $\pi$ of $1,\ldots,D$) asks for settings $s_1,\ldots,s_D$ with the forward cap nondecreasing and order $\pi(j)$ at $s_j$. An **interval dial** asks for more: a setting for every interval of slots, with order the gcd over the interval.
* The **cost** is $n+p$, stages plus permanent rows. **Precision** is the score margin: after normalizing weights into $[0,1]$, every face score differs from every cap by at least $\delta$. The counting bound needs no margin.

**What is known.** The cube dial gives a numerical menu with $3\lceil D^{1/3}\rceil+21$ stages and 739 permanent rows. Every list costs at least the antichain bound $n+\binom n2+\binom n3\ge\lceil D/2\rceil-1$, so the exponent $1/3$ is the least possible for any list. The [general construction](loop_dial.md#model-and-bounds) gives $O(\sqrt D)$ for every list. By [the count](cube_dial.md#arbitrarily-fine-margins) almost every list needs $\Omega(\sqrt D)$.

**The count in one paragraph.** Keep only slots whose order exceeds $D/2$, in list order. There are $h=\lceil D/2\rceil$ of them. Two such orders never divide each other, so no two of these slots share a forward rank. For a fixed forward rank, the admissible second prefixes give nested complexes and a divisibility chain of orders, with at most one member above $D/2$. So the upper-half subsequence is fixed by the marking, the permanent tests, the two score orders of the faces and the $h$ nondecreasing forward ranks. The number of possibilities is at most

$$n^3\,(N+1)^{p(n+1)}\,(N^2+1)^{2n}\binom{N+h}{h},$$

by counting sign patterns of $N$ affine forms in $n+1$ parameters (the Warren/Milnor–Thom-type step). This must reach $h!$ for most lists.

## A stage–row trade-off in the count

**Proposition (written, from the count above).** There is an absolute $c>0$ such that, as $D\to\infty$, the proportion of lists of $1,\ldots,D$ realizable with $n\le cD^{2/3}$ stages and $p\le cD^{1/3}/\log D$ permanent rows tends to zero.

*Proof.* Use $N\le n^3$, so $\log(N+1)\le 3\log(n+1)\le 3\log D$. The permanent term is at most $p(n+1)\cdot3\log D\le 4c^2D$ for large $D$. The score-order term is $O(D^{2/3}\log D)$. Since $N\le c^3D^2$ and $h\ge D/2$, $\log\binom{N+h}h\le h\log(e(N+h)/h)\le h\log(3ec^3D)$. Also $\log h!\ge h\log(h/e)\ge h\log(D/(2e))$. The difference is at least $h\log(1/(6e^2c^3))$. Summing over at most $D^2$ pairs $(n,p)$ adds $O(\log D)$. For $c=1/100$ the log-proportion is at most $4c^2D+o(D)-\tfrac D2\log(10^6/(6e^2))<-4D$. $\square$

So with boundedly many permanent rows, the target for an explicit family is any exponent in $(1/3,2/3]$ for stages alone. Whether every list has $O(D^{2/3})$ stages with $O(1)$ permanent rows is not known.

## Rearranged cube dials

Let the three lines have $r_A,r_B,r_C\ge1$ active vertices, and $M=r_Ar_Br_C$. Build the cube dial line by line exactly as before, with these lengths. Line $C$ uses stride $x$, line $B$ uses $C_{r_C}H_C=x^{r_C}$, and line $A$ uses $B_{r_B}H_B=x^{r_Br_C}$, starting from $A_0H_A=x$. The optional triangle $A_iB_jC_k$ kills

$$x^{m},\qquad m=1+r_Br_Ci+r_Cj+k .$$

**Rearrangement data.** Choose a bijection $\rho_t$ of $\{0,\ldots,r_t-1\}$ for each line $t$. Choose an order of significance of the three lines. Let $s_t$ be the product of the lengths of the lines less significant than $t$. The *position* of $A_iB_jC_k$ is

$$\mathrm{pos}=\rho_A(i)s_A+\rho_B(j)s_B+\rho_C(k)s_C ,$$

a mixed-radix numeral, hence a bijection of the triangles onto $\{0,\ldots,M-1\}$. The list $\pi$ offered puts $m(i,j,k)$ at position $\mathrm{pos}(i,j,k)$.

**Theorem (written, computed).** For all such data there is an interval dial for $\pi$ with $21+r_A+r_B+r_C$ stages, at most 739 permanent rows, and margin $1/(2M)$ on both adjustable rows. The graph is fixed and every interval of positions gives the cyclic group of the gcd of its orders.

*Proof.* Only the adjustable rows change. On the active vertex of index $i$ on line $t$ put forward weight $M-(r_t-1-\rho_t(i))s_t$ and reverse weight $M-\rho_t(i)s_t$, and zero elsewhere. Both lie in $[0,M]$ because $(r_t-1)s_t\le M-1$. Every permanent face has at most two active vertices, so it scores at most $2M$ on both rows. Since $\sum_t(r_t-1)s_t=M-1$, the triangle at position $\mathrm{pos}$ scores $2M+1+\mathrm{pos}$ forward and $3M-\mathrm{pos}$ in reverse. For $0\le a,b\le M$ the caps $2M+b+\tfrac12$ and $3M-a+\tfrac12$ admit exactly positions $a\le\mathrm{pos}<b$ and all permanent faces. Dividing by $M$ gives margin $1/(2M)$. The permanent rows of [the cube dial](cube_dial.md#a-constant-number-of-fixed-rows) depend only on the residue classes of line indices, not on any score. The faces and the elimination to the single generator $x$ are unchanged, so the group at a setting is $\langle x\mid x^m,\ m\text{ admitted}\rangle$. $\square$

The unequal lengths are a direct reading of the cube dial's line-by-line construction. The checker confirms exactness of the fixed rows for them in its range.

**Corollary (bit reversal).** Let $D=2^L$. The list $p\mapsto1+\mathrm{rev}_L(p)$ on positions $0,\ldots,D-1$ is an interval dial with at most $3\cdot2^{\lceil L/3\rceil}+21<4.8\,D^{1/3}+21$ stages and 739 permanent rows.

*Proof.* Split $L=\ell_A+\ell_B+\ell_C$ with parts differing by at most one, $r_t=2^{\ell_t}$. Write a value $v-1$ as blocks $v_A,v_B,v_C$, most significant first. Then $\mathrm{rev}_L(v-1)=\mathrm{rev}(v_C)2^{\ell_A+\ell_B}+\mathrm{rev}(v_B)2^{\ell_A}+\mathrm{rev}(v_A)$. Take $\rho_t=\mathrm{rev}_{\ell_t}$ and significance $C,B,A$. $\square$

**Remark (additive orders, written; computed on small shapes).** More generally, any list in which the value digits $(i,j,k)$ appear in increasing order of $g_A(i)+g_B(j)+g_C(k)$, for real $g_t\in[0,G]$ with distinct sums, has the same cost. Use forward weights $M'-G+g_t$ and reverse weights $M'-g_t$ with $M'>3G$, and caps between consecutive sums. Permanent faces score at most $2M'$ on both rows, optional triangles more, and the forward score $3M'-3G+\sum g$ increases along the list while the reverse score $3M'-\sum g$ decreases. The margin is half the least gap between sums, divided by $M'$. This contains the orders of sorted sumsets $X+Y+Z$, a family of only $e^{O(r\log r)}$ orders for $|X|=|Y|=|Z|=r$ (compare [Fredman's count for $X+Y$](https://en.wikipedia.org/wiki/X_%2B_Y_sorting)).

## Routes that give nothing

**Sign rank of comparison matrices (written).** For any list $\pi$ the $\pm1$ matrix $S[a,b]=\mathrm{sign}(\pi(a)-\pi(b)+\tfrac12)$ is the sign pattern of $\langle(\pi(a)+\tfrac12,1),(1,-\pi(b))\rangle$, a rank-two matrix. The same holds for any matrix $\mathrm{sign}(f(a)-g(b))$, such as positions against value thresholds. So Forster's bound (sign rank at least $D/\lVert S\rVert$) gives only a constant, whatever the list: bit reversal, Paley-type or inner-product orders alike. High sign rank needs a matrix with two independent index sets. A device offers no such split. For upper-half slots the list order is the order of one linear score: the largest forward score in the support strictly increases along the list, since each later slot must contain a face above the earlier forward cap.

**Order dimension (written).** The list and the natural order intersect to a poset of dimension at most two. Standard examples, interval orders and convex dimension need many linear orders. A single list supplies two.

**Free labels (written).** Call a *labelled device* the same housing with the order replaced by any map from complexes to $\{1,2,\ldots\}\cup\{\infty\}$ that is antitone for divisibility under inclusion and depends only on the 2-skeleton. On the cube dial with radix $r$, label each optional triangle by any bijection onto $1,\ldots,r^3$ and set the label of a complex to the gcd of the labels of its optional triangles (infinity if none). This is antitone, and singleton settings read any prescribed list. So every list is realized by a labelled device of cost $3r+21+739$. Any lower-bound argument that uses only inclusions of supports, the antichain and divisibility facts, and the score geometry is valid for labelled devices. Hence it cannot exceed order $D^{1/3}$. An explicit bound must use which exponents a group presentation on $n$ stages can actually attach to the optional faces.

**Counting (unchecked remark).** An explicit list, say one printed by a program of $O(\log D)$ bits, is described by far fewer bits than the $\Omega(D^{2/3})$-bit devices allowed at cost $D^{1/3+\epsilon}$. So a count of devices cannot separate it. Only an analysis of the orders computed by threshold-cut 2-complexes can. This is the usual position of explicit circuit lower bounds. No simulation of a standard circuit class by devices is proved here, so this is a comparison, not a reduction.

## What remains

An explicit family must defeat all rearranged and additive dials, and every cheap way to attach exponents to key faces. Untested candidates: multiplication by a unit modulo $D$, whose positions are sums of three digit terms reduced modulo $D$, and lists that swap neighbouring values according to an inner-product bit. The first may fall to a few extra copies of one line selected by carry rows. The second defeats dials whose exponent on each edge is chosen from few threshold-cut pieces, by the discrepancy of the inner-product matrix, but nilpotent groups compute bilinear forms, so it is not known to be hard. Both are **unchecked**.

## Check

Run `python3 -B lab/test_rearranged_dial.py` (plain python3, under one second). The [checker](../../lab/rearranged_dial.py) rebuilds the housing for unequal line lengths, reconstructs every admitted pair and triple from the fixed rows, eliminates generators, and confirms the orders at every position. It checks the identity for radix up to four, bit reversal for $L\le7$ (every interval through $L\le4$), random rearrangements on four shapes, additive orders with random integer weights on three shapes up to radix three, and the rank-two sign pattern for all lists of length at most five. Outside the test, bit reversal was also checked through $L=11$ (fixed rows through $L=10$). This is finite corroboration. No Lean proof is claimed.

## Earlier work

[Forster](https://doi.org/10.1016/S0022-0000(02)00019-3) bounds sign rank by the spectral norm. The sign-rank and dimension observations above are standard facts. For this model no earlier result was found in a short search.
