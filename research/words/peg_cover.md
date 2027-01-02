# A lower bound for the third peg without a pass schedule

In [The third peg](hand_gap.md), leaving **any two** pegs must release the thread and leaving **any three** must hold it. Count one turn for one trip around a single peg from home and back. Deleting a peg erases all its turns. Adjacent inverse turns can cancel. The model permits mixed directions, partial passes, repeated turns and unequal use of the pegs. There is no assumption of a common visit order.

**Theorem.** For the unrestricted minimum length $L(n)$ on $n$ pegs, with logarithms base two,

$$
L(n)\ \ge\ \frac{9}{\log 88} n\big(\log\log n-\log\log\log n-O(1)\big).
$$

Together with the [balanced construction](peg_orders.md), this puts the lower and upper limiting ratios to $n\log\log n$ between **1.3933 and 2**. The ratio need not be assumed to converge. The new ingredient is a short list of possible cancellation certificates for **weighted passes with arbitrary directions**. A selection argument handles words without passes. In contrast, for actual alternating full passes the [golden ratio bound](peg_codes.md#a-lower-bound-even-without-a-tree) gives a larger lower coefficient.

## The intermediate problem

Take $s$ passes over a set of pegs. In pass $i$ each peg appears in a consecutive block with common nonzero signed exponent $t_i$. The permutation is arbitrary and may vary each time. The observed order bit on a pair is which peg actually comes first. Define the type of position $i$ by

$$
\tau_i=(-1)^i t_i.
$$

**Pair criterion.** Two pegs clear if and only if their positions in the list of passes admit a noncrossing perfect matching that joins equal types and opposite order bits.

For pegs $x,y$ write $P_u=x^u y^u$ for every signed nonzero integer $u$. These freely generate a subgroup as in the [packet argument](hand_gap.md#why-no-bounded-turns-per-peg-can-work). In a reduced string of these generators and their inverses, a seam between powers of the same peg can combine but cannot disappear, since that would require inverse generators. The two ends of each packet use different pegs, so these combinations are disjoint. The original word is empty after reduction exactly when the packet string is.

A pass restricted to this pair is $P_{t_i}$ or $P_{-t_i}^{-1}$. Cancellation therefore matches opposite exponents and opposite orders. A word reduces away precisely when it has a noncrossing matching of inverse letters, by recording cancellations in one direction and removing innermost chords in the other. A noncrossing perfect matching always joins opposite parities, since the intervening positions are paired internally. This turns opposite exponents into equal types.

If the same matching works for all three pairs in a triple, the whole triple clears. Indeed, on each matched pair of passes all three comparisons reverse, and the exponents negate. Cancel from innermost chords outwards.

## Cover lemma for any type list

For a fixed list of $s$ types, consider every bit string admitting a noncrossing perfect matching of equal types and opposite bits. There is a list of at most

$$
2^{3s/4}
$$

matchings covering all those strings, in the sense that each string admits one of the listed matchings. The list may depend on the types. We need only one witness per string and several strings can use the same witness.

Treat each type as a free generator and the bit as its sign. The strings in question are exactly those reducing to the identity. The following algorithm deletes adjacent inverse letters or merges adjacent equal letters into a packet, remembering the original positions. Whenever opposite packets meet, match their touching ends and remove equal amounts from both. If unequal in size, keep the excess of the larger. This is still ordinary free reduction. Every resulting matching is noncrossing.

### First compress each run separately

Split the list into $u$ maximal constant-type runs. Inside a run compare signs only **relative** to one another. We record enough information to determine every deletion and the positions left over as one packet of equal signs. No absolute sign is recorded.

* At even length $2p$, compare the signs within each consecutive pair. Cancel unlike signs and retain equal signs as double letters. If $j$ double letters remain, apply the same procedure to those $j$ units. Expand each matched pair of units as nested chords.
* At odd length $2p+1>1$, process the first $2p$ positions, then compare their residual packet to the last letter if that packet is nonempty. At length zero or one there is no comparison.

Let $h(L)$ count possible records at length $L$ and $z(L)$ those with empty result. Each surviving packet has a freely reversible sign, because complementing all signs preserves the record. Thus $h(0)=h(1)=1$, $z(0)=1$, $z(1)=0$, and for $p\ge1$

$$
h(2p)=\sum_{j=0}^p\binom pj h(j),\quad
z(2p)=\sum_{j=0}^p\binom pj z(j),\quad
h(2p+1)=2h(2p)-z(2p),\quad z(2p+1)=0.
$$

For $L\ge1$ we have

$$
h(L)\le 2^{3L/4-1/2}.
$$

To see this put $b=2^{3/4}$. For lengths one through seven the counts are $1,2,3,5,8,13,22$. Inductively

$$
\sqrt2\,h(2p)\le \sqrt2-1+(1+b)^p.
$$

Twice the right side is at most $b^{2p+1}$ for $p\ge4$. It suffices to check $p=4$ and use $1+b<b^2$ thereafter. For instance $1.681<b<1.682$ gives $2(\sqrt2-1+(1+b)^4)<105< b^9$. Since $b<2$ this proves the even bound as well as the odd one.

### Then compare surviving packets

While possible take the leftmost two adjacent packets of equal type and ask whether their signs agree. Combine if so, otherwise cancel as far as possible. In a successful string this finishes empty. Indeed, unresolved packets with no such neighbors expand to a freely reduced word. The prior record and these yes-or-no answers determine every matched pair of original positions.

Start each run as a separate component, with a run that already vanished regarded as finished. Each comparison in this second stage joins two live components. The union becomes one live component or a finished one. At the end the components form a noncrossing partition of the original $u$ runs. One way to see this is to draw each join between representatives of its two consecutive live components, keeping one representative if the union survives. No live representative remains strictly inside a drawn arc, so later arcs cannot cross it. Connected components on the ordered line consequently do not interlace. Each component has one type, so it contains no two consecutive run indices.

For example, take types $1,1,2,3,3,2,1,1$ and order bits $0,0,1,1,0,0,1,1$. The two 3s cancel internally. The two 2s become neighbors and cancel. Finally the two double packets of type 1 cancel. The result on the eight pass positions is the fully nested matching. These five runs require exactly two second-stage comparisons.

Such a partition has at least $(u+1)/2$ components when $u>0$. For a quick induction, take the block containing index one, of size $j$. Its $j-1$ internal gaps are nonempty and its final gap may be empty. The remaining blocks lie individually within these gaps by noncrossing. Apply induction to each nonempty gap, adding one for the first block, to get at least $1+(u-j+j-1)/2$.

So a successful second stage uses at most $(u-1)/2$ comparisons. With the first-stage records fixed, successful answer strings are prefix-free because the procedure itself determines when it is done. For run lengths $L_1,\ldots,L_u$ the number of resulting matchings is bounded by

$$
2^{(u-1)/2}\prod_{i=1}^u h(L_i)
\ \le\ 2^{3s/4-1/2}.
$$

The empty list needs just one matching. This proves the cover lemma. Using only this estimate in the final argument would already give a lower coefficient of $4/3$.

## Counting empty runs improves the coefficient

Here is a stronger version of the cover lemma. Put

$$
b=88^{1/9},\qquad \gamma=b^2-1-\sqrt2>0.
$$

**There is a cover by at most $b^s$ matchings.** We count the same procedure more carefully, because disappearing runs reduce the number of later comparisons.

Fix all first-stage records. Delete the empty results. Let $v$ be the number of surviving packets and $w$ the number of consecutive pairs in this shortened list with equal type. Group consecutive equal types, giving $v-w$ groups. In stage two the components still form a noncrossing monochromatic partition on the $v$ survivors. Merge each consecutive group into one vertex in this partition, uniting blocks as needed. This preserves noncrossing since the additional joins are adjacent, and preserves monochromaticity. By the preceding block count at least $(v-w+1)/2$ components remain if $v>0$. Before merging there were at least as many. Therefore the second stage needs at most $(v+w)/2$ comparisons, including $v=0$. The number of successful continuations is at most $(\sqrt2)^v(\sqrt2)^w$.

Summing this estimate over records is a small weighted counting problem. Process the original runs in order, multiplying by the following factors at a run of length $L$. Write $z=z(L)$ and $d=h(L)-z$.

* An empty result gets factor $z$.
* A surviving result gets factor $\sqrt2\,d$, increased to $2d$ if the preceding **surviving** result has the same type.

Let $F$ denote the sum of weights after a prefix and $V$ the part ending with an empty result. Initially $(F,V)=(1,0)$. For the next run,

$$
F'\le (z+\sqrt2\,d)F+(2-\sqrt2)dV,\qquad V'=zF.
$$

The surcharge requires the immediately preceding run to be empty because neighbors in the original list had distinct types. Also $F'\ge(z+\sqrt2\,d)F$. We always have $z\le d$ at positive lengths. For odd lengths this is immediate. In the even recurrence for $h(2p)-2z(2p)$ the $j=0$ contribution is $-1$, offset by $p$ from $j=1$, and all later terms are nonnegative by induction. Hence $0\le V/F\le\sqrt2-1$.

We claim the potential $F+\gamma V$ grows by at most $b^L$ per run. Divide by $F$ and check the two endpoints of the interval for $V/F$, since both sides are affine. They require respectively

$$
\begin{aligned}
(b^2-\sqrt2)z+\sqrt2\,d &\le b^L,\\
(1+\sqrt2)(b^2-\sqrt2)z+4d &\le b^{L+2}.
\end{aligned}
$$

In the second line we used $1+(\sqrt2-1)\gamma=(\sqrt2-1)b^2$. At lengths two and four substitute $(z,d)=(1,1),(2,3)$ directly. Everywhere else it suffices that

$$
4h(L)\le b^{L+2},
$$

because $b^2<2\sqrt2$ and $(1+\sqrt2)(b^2-\sqrt2)<4$.

For completeness, at lengths one through nineteen the recurrence gives

~~~text
1 2 3 5 8 13 22 34 59 89 157 233 416 611 1102 1605 2920 4221 7736
~~~

Compare $(4h(L))^9$ with $88^{L+2}$, omitting two and four. Equality at seven explains the constant. For $p\ge10$ the even recurrence, with explicit corrections at zero, two and four, gives

$$
h(2p)\le B_p=
\frac{b^2}{4}(1+b)^p+
1-\frac{b^2}{4}
+p\left(2-\frac{b^4}{4}\right)
+\binom p2\left(5-\frac{b^6}{4}\right).
$$

Here $2B_{10}<22700<23100<b^{23}/4$ using $1.644<b<1.645$. Each positive term in $B_p$ grows by a factor at most $b^2$ per step, since $1+b<b^2$ and $(p+1)/(p-1)\le11/9$. Hence $2B_p\le b^{2p+3}/4$. This proves the bound for both $2p$ and $2p+1$ by induction. The potential estimate follows. Multiplying over runs gives $F\le b^s$, as required.

## Counting pegs in arbitrary words

First, for $s$ weighted passes with all pairs clearing and all triples catching, color each pair by a compatible matching from the cover. There can be no monochromatic triangle. With $c$ colors a complete graph of this kind has at most $e\,c!$ vertices by the [elementary neighborhood recurrence](peg_codes.md#a-lower-bound-even-without-a-tree). In particular for at most $j$ passes, including the empty case, we can use a bound $M_j$ with

$$
\log M_j=O(j\,b^j).
$$

Now group pegs by their multiplicity $r$ and their exact chronological sign sequence. Retain one such class. Deletion preserves every required pair and triple test. Its position sets form a matching of disjoint $r$-element subsets of the time line. We use the interval selection argument of [Sauermann and Zakharov, Definition 3.1 and Proposition 3.3](https://arxiv.org/pdf/2309.04813#page=7), giving the details to show how the pass estimate replaces a homogeneous-pattern estimate.

Suppose gaps in the line divide it into $j$ intervals in which every retained peg has respectively $\lambda_1,\ldots,\lambda_j$ turns, each $\lambda_i>0$. Write $N_j$ for the maximum number of pegs under such a division for this $r$, taking all positive compositions and common sign sequences over retained words satisfying the pair and triple requirements. Finiteness follows backwards from the next two observations.

1. If the first-to-last spans of distinct pegs in each interval are disjoint, that interval becomes one weighted pass. Indeed, each peg's signs there form the same consecutive substring of the common sign sequence. Sum the signs to get the exponent, discarding the interval if it is zero. There are at most $M_j$ pegs. In particular $N_r\le M_r$.
2. Otherwise draw a conflict edge between two pegs if their spans overlap in any interval. At any point in interval $i$, the number of spans with that point strictly inside is at most $(\lambda_i-1)N_{j+1}$ for $j<r$. Cut there, or perturb slightly off the integer positions preserving the strict inclusions. Group the spanning pegs by how many turns they made before the cut within the interval. Each class has the required finer division. Orient each conflict toward the earlier starting span in one witnessing interval. The later start is strictly inside that earlier span since occurrence positions are distinct. Thus outdegree is at most $(r-j)N_{j+1}$, using the bound at the start of each span.

Every induced subgraph has a vertex of degree at most twice that outdegree bound by averaging. Each color class is independent, so its restriction meets case 1 and contains at most $M_j$ pegs. Greedy coloring in reverse deletion order gives

$$
N_j\le M_j\big(1+2(r-j)N_{j+1}\big).
$$

Starting with the undivided line, this implies $\log N_1=O(r\log r+\sum_{j=1}^r j\,b^j)=O(r\,b^r)$. There are at most $2^r$ sign sequences. Summing over multiplicities up to $R$ gives at most $2^{O(R\,b^R)}$ such pegs. Every peg must appear, since adding it to a pair changes the answer.

Put $D=\log\log n$ and $R=\lfloor(D-\log D)/\log b-C\rfloor$. For sufficiently large absolute $C$ and large $n$, the count above is at most $\sqrt n$. At least $n-\sqrt n$ pegs each cost at least $R+1$ turns, proving the theorem.

**Other fixed thresholds.** The same lower bound holds when the threshold is any fixed $k\ge3$, so every smaller set clears and every $k$-element set catches. A monochromatic set of size $k$ would again reverse all comparisons simultaneously. The graph bound changes to $\log M_j=O_k(j\,b^j)$. Indeed in a $c$-colored complete graph repeatedly select a vertex and keep its largest single-color neighborhood, recording that color. At each step at least $(N-1)/c$ vertices remain from $N$. Starting with $(c+1)^{c(k-1)+1}$ vertices permits $c(k-1)+1$ steps. Some color is recorded at least $k$ times, giving a monochromatic set from those selected vertices. In applying the count, each peg must appear if exactly $k$ survivors are required, because every $(k-1)$-subset must then clear.

## Checks and scope

The [finite checks](../../lab/test_peg_cover.py) compare the record procedure with literal two-peg cancellation for every zero-sum list of two, four or six exponents of magnitude one or two, and eight exponents of magnitude one, testing every orientation string. They verify the number of second-stage comparisons, noncrossing certificates and the numerical record bound. Run `python -B lab/test_peg_cover.py`.

For prior work on the individual matching sets see [Kemp, Mahlburg, Rattan and Smyth](https://arxiv.org/abs/0906.2183) and [Black, Drellich and Tymoczko](https://arxiv.org/abs/1501.03238). A cover here works across many candidate sign strings with a fixed type list. Neither the cover size nor the asymptotic coefficient is asserted optimal. The argument concerns the ideal thread model, independent of packing, friction or print costs. There is no claim of historical priority, formal proof or physical testing.
