# How many turns can one prefix table remember?

A binary prefix table with $n$ rows can cycle a point through at most $2^{n-1}$ distinct positions. Binary increment attains the bound. The consequence for the [fixed $V$ panel](fixed_v.md) is a sharp growth rate for a physical puzzle family. In **every** faithful encoding of the finite three-peg Hanoi move group into a fixed nonempty finite product of Thompson groups $V$, the longest of the three switch words costs at least a constant times the number of disks. An explicit encoding attains linear cost.

Here cost counts letters in a fixed finite generating set, with inverses allowed. The player applies switches to a disk configuration. The panel encodes the algebra of these switches by marked loops. This count concerns the encoded loop words. It says nothing about the distance a player moves a piece, the shortest solution of Hanoi, or the print cost of the housing.

## A sharp period bound

A table bijects the leaves of two finite full binary trees, replacing input prefix $u$ by its matched output prefix $v$ and leaving the infinite tail untouched. A point of least period $N$ is **neutral** here if the sum of $|v|-|u|$ along the period is zero. Equivalently the $N$th power fixes a whole neighborhood of the point. Indeed, on some sufficiently small cylinder the sequence of rows is predetermined and the composite replaces one prefix by another. Equal lengths and a fixed point force equal prefixes.

**Theorem.** Any such neutral orbit has $N\le 2^{n-1}$ for the original table, even if it has not been reduced. For every $n\ge1$ equality is attainable.

**Proof.** One row gives the identity. For $n>1$, execute repeated table lookups as a reversible stack machine. The first bit of the infinite string is on top.

* Each internal input vertex is a pop state. Pop one bit and descend accordingly. On reaching an input leaf, enter the matched output leaf instead.
* Each nonroot output vertex is a push state. Push the bit on its incoming edge and go to its parent. Identify the output root with the input root.

The machine is deterministic in both directions. At a nonroot input state the incoming edge recovers the popped bit. At an output leaf the matched input leaf does the same. At an internal output vertex, including the shared root, the top bit identifies which child just pushed. Each row use includes exactly one pop from the shared root.

Follow one period starting at that root. No control and stack configuration repeats before the very end. Otherwise shifting the trajectory by the gap would give a shorter return to the same root and stack, contradicting least period. Record height changes $+1$ for each push and $-1$ for each pop. The total is zero. Cut the cyclic trajectory at minimum height to get balanced parentheses. A push and everything through its matching pop form an excursion.

**What can repeat?** For every push state $s$ used, let $F(s)$ be the control just after its matching pop. Until and including this pop the machine reads no bit of the old stack. Thus the whole excursion is determined by $s$ and restores the old stack. Also $F$ is injective. Starting at $F(s)$ with an arbitrary stack, run backwards to the first return to the starting height. This reverses exactly the excursion and recovers $s$. This argument uses reversibility, since different pushes in a general stack machine could return to the same control.

Let $K$ be the cyclic list of top-level excursions, recorded by starting state. Each starts at an output **leaf** since a pop has just occurred and only a leaf can be entered directly from a pop state as the next push. These states are distinct because the underlying stack is the same between top-level excursions. They form a cycle of $F$. Put $k=|K|\ge1$.

**Counting root visits.** For each internal output vertex $v$ whose child occurs as a push, let $w(v)$ count root pops inside one excursion starting at such a child. Both children give the same count if both occur. They push different bits but enter the same control $v$, and that bit is first read on the final pop, after the control of that pop is already determined.

Write $r$ for the root and $p$ for the output parent map. Then $w(r)=1$. For $v\ne r$ the first immediate subexcursion starts at the push state $v$ itself. Every later immediate subexcursion starts at a leaf. Write $B_v$ for the list of these later leaf states. It is obtained by following $F$ from $v$ until a pop state is reached. That last pop closes the surrounding excursion and cannot be a root pop, since the preceding move was itself a pop and only a push can enter the root. Consequently

$$
w(v)=w(p(v))+\sum_{\ell\in B_v} w(p(\ell)),\qquad
N=\sum_{\ell\in K} w(p(\ell)).
$$

The lists $B_v$ are disjoint, contain no repetitions and avoid $K$. Indeed each starts after a distinct nonleaf state and traverses only leaves up to its exit. By injectivity of $F$ two such paths cannot merge, and neither can enter the top cycle. The recursion shows that all weights are positive and that every term $w(p(\ell))$ in the sum for $v$ is strictly smaller than $w(v)$.

Order all leaves occurring in the $B_v$ by nondecreasing weight $w(p(\ell))$. There are $m\le n-k$ of them. Starting with a running total of one, add their weights in order. Each weight is at most the running total just before its addition. To see this, expand from $p(\ell)$ up its ancestor path to the root. The result is one plus a sum of distinct list entries of strictly smaller weight, all already added. Each addition thus at most doubles the total. The same ancestor expansion bounds each top-cycle weight by the final total. Hence

$$
N\le k\,2^m\le k\,2^{n-k}\le 2^{n-1}.
$$

For equality, increment the first $n-1$ bits as a little-endian binary counter. Use $1^i0\mapsto 0^i1$ for $0\le i<n-1$ and $1^{n-1}\mapsto0^{n-1}$. Every point has period $2^{n-1}$. $\square$

**Scope.** If the element has finite order then every orbit is neutral. If its order is a prime power, some orbit has the full order, since otherwise the order divided by the prime already fixes every point. For general finite order the least common multiple of different periods need not be an individual period. The theorem bounds each period separately.

## Points with nonzero prefix change

**Sharp bound for isolated orbits.** Let $h>0$ be the absolute value of the sum of $|v|-|u|$ over one least period. Then
$$
1\le h\le n-2,\qquad N\le 2^{n-h-2}.
$$
Every permitted pair $(n,h)$ attains equality in the period bound, with either sign of the change.

**Proof.** Invert the table if necessary to make the net height change $+h$. Repeat the periodic machine trajectory in both directions. A push is unmatched if the height never returns to its starting level. Every pop has a matching push, since the height tends to $-\infty$ in the past. Take the last upward departure from the pop's destination level before that pop. Matching commutes with translation by a whole period, so matched pushes and pops pair off modulo the period. Exactly $h$ push occurrences per period remain unmatched. Matching status depends only on the push state. Even siblings have the same status, since the bit distinguishing them cannot be read until the closing pop. All matched excursions still obey the weight recursion above.

The parents of the unmatched push states within one period are distinct. Otherwise just after two such pushes the control is identical and neither future ever reads the bit just pushed. Thus both futures have identical control sequences and identical operations on the stacks above the two starting levels. After many whole periods the two stacks agree on arbitrarily long prefixes, since the height gain grows without bound. But each initial stack recurs exactly at those times. They therefore agreed from the start, a repeated configuration within the least period.

**How many rows can the orbit use?** Keep just the visited branches of each tree. Let $L$ be the number of distinct rows used, hence the leaf count of each pruned tree. Let $I,O$ count their internal vertices on the input and output sides, including each root. There are $O-1+L$ visited push states. Exactly $h$ of them are unmatched by the distinct-parent argument. On the other hand the controls seen immediately after a pop are the $I-1$ nonroot internal input vertices and the $L$ output leaves. The injective map $F$ from visited matched push states reaches all these controls because every pop is matched. Therefore
$$
O-1+L-h=I-1+L,\qquad O-I=h.
$$
The sibling of any unmatched push state goes unvisited, since it too would be unmatched with the same parent. Its entire output branch is missing, so $L<n$. The pruned input tree thus has at least one vertex with just one child. Counting its $I+L-1$ edges gives $I+L-1\le 2I-1$. Consequently
$$
L\le I=O-h\le n-1-h.
$$
In particular $h\le n-2$.

**Counting root visits.**
Consider a gap between consecutive unmatched pushes, starting just after the first. Its initial control $v$ is the output parent of that push. It cannot be the root, which would immediately pop. If $v$ itself is an unmatched push, the gap contains no root visit. Otherwise the gap consists of the matched excursion from $v$, followed by a list of matched leaf excursions and ending just before an unmatched **leaf** push. Indeed, at this level a pop would close the original unmatched push. So after each excursion the next control must be a leaf until the next unmatched push.

These paths from $v$ through successive $F$ values to the terminal unmatched leaf are disjoint in their leaf entries, and disjoint from the lists $B_v$ of the matched recursion. They start at distinct internal vertices, none of which can start a matched list because siblings share matching status. Injectivity of $F$ again rules out merging.

Write $t$ for the number of gaps with a matched excursion, $a$ for their total number of matched leaf excursions at this level, and $m$ for the number of leaves in the matched lists $B_v$. There is one terminal unmatched leaf for each of those $t$ gaps. All counted leaves are visited, so $t+a+m\le L$. By the same running-total argument every matched excursion contributes at most $2^m$ root pops. All root pops belong to these gaps, hence $t+a\ge1$ and

$$
N\le(t+a)2^m\le 2^{t+a+m-1}\le 2^{L-1}\le 2^{n-h-2}.
$$

**Equality.** Put $d=n-h-2$. Use the $d$-bit counter above, replacing only its wrap row $1^d\mapsto 0^d$. On that row apply a further suffix table sending $0\mapsto 0^{h+1}$. Split the input branch $1$ into $h+1$ leaves and match them arbitrarily to the complementary output leaves $0^i1$ for $0\le i\le h$. This replaces one row by $h+2$ rows, giving $d+h+2=n$ in total. The point $0^\infty$ cycles through every counter value with an all-zero tail. It gains exactly $h$ bits at the one wrap per period and returns in $2^d$ steps. This includes $d=0$, when the sole original row maps the empty prefix to itself. Inverting gives the negative sign. $\square$

## Linear cost for Hanoi switches

Following [Grigorchuk and Šunić, pp. 5–6](https://arxiv.org/pdf/0711.0068#page=5), list the pegs of $d\ge1$ disks from smallest to largest. A switch for two pegs exchanges the first occurrence of either peg with the other, doing nothing if neither occurs. This is the unique legal disk move on that pair when one exists. The usual goal is to move the stack from peg 0 to peg 1. Let $H_d$ be the permutation group on all $3^d$ configurations generated by the three switches.

**Lower bound.** A product of two distinct switches has order $3^d$. It cycles the first peg through all three values. Over three repetitions, each switch acts on the suffix just once, when the first peg is its omitted peg. Thus the cube fixes the first peg and acts on each suffix by the two switches in one order or the other. Induction from order one on zero disks gives the claim.

Consider any injection $H_d\hookrightarrow V^t$ for fixed $1\le t<\infty$. Some coordinate of this product has order $3^d$, since the order is a least common multiple of powers of three. Let $C$ be the maximum number of internal input vertices among tables chosen for the individual coordinates of the fixed generators and inverses. A word of length $L$ has coordinate tables with at most $CL$ internal vertices. Indeed, to multiply tables refine their middle trees by taking the union of internal vertices and apply matching refinements on the outside. Compare [Birget, Corollary 3.7](https://arxiv.org/pdf/math/0204292#page=10).

If the switch words have maximum length $M$, the product has length at most $2M$. Its distinguished coordinate has a neutral orbit of period $3^d$, so

$$
3^d\le 2^{2CM},\qquad M\ge\frac{d\log_2 3}{2C}.
$$

This works even if the injection is chosen afresh for every disk count.

**Upper bound.** Code the pegs by the complete binary prefix code $0,10,11$. Each configuration determines a cylinder by concatenation, and permuting these cylinders with unchanged tails embeds $H_d$ faithfully in one factor. For the switch omitting codeword $c$, write $u,v$ for the two others. Its entire table swaps $c^iu$ with $c^iv$ for $0\le i<d$ and fixes $c^d$, using $2d+1$ rows.

A linear word bound needs more than just the table size. Let $\tau_i$ denote the individual swap at depth $i$ in that list, acting identically elsewhere. Fix $g\in V$ sending $c\xi$ to $cc\xi$ for every tail $\xi$. Extend on the complementary clopen sets by splitting their prefix codes to equal sizes and matching them. For right actions $\tau_i=g^{-(i-1)}\tau_1 g^{i-1}$ for $i\ge1$. Multiply $\tau_0,\ldots,\tau_{d-1}$ in order. The adjacent powers of $g$ cancel down to a single letter in $g^{\pm1}$ at each boundary, followed by a final power of length at most $d$. Only three choices of $c$ occur, so all these fixed elements cost bounded length in the chosen alphabet. This gives $M=O(d)$.

**Limit.** The finite level actions are quotients of the infinite Hanoi Towers group. They are not an ascending chain of subgroups describing the full action. [Bodart, D’Angeli, Perego and Rodaro, 2026 preprint, Corollary 7.4](https://arxiv.org/pdf/2608.02111#page=38) exclude the infinite Hanoi Towers groups on at least three pegs from $V$, hence from any fixed finite product by placing its factors on disjoint cylinders. The linear-cost result concerns the separate finite images.

## Prior work and a bounded check

[Bleak and collaborators](https://ems.press/content/serial-article-files/29667#page=18) analyze periodic neutral leaves using revealing pairs. [Birget, Theorem 3.8](https://arxiv.org/pdf/math/0204292#page=11) compares reduced table size to word length up to a logarithmic factor. The question here is how much period can be hidden in the **input** table before expanding to see its cycles. The reversible excursion count and its Hanoi application are mathematical arguments in this note. A targeted search did not establish priority. Neither result has been checked in Lean or on a physical mechanism.

The following independent finite check enumerates all tables through five rows. For neutral points it follows finite prefixes of length at most $n-1$, stopping whenever a row cannot be read or the output becomes too long. Each cycle detected this way works with an arbitrary infinite suffix. The table counts were $1,2,24,600,23520$ and the largest neutral periods found were $1,2,4,8,16$.

For positive change, start at each input leaf $w$ and follow its finite prefix for at most sixteen steps without reading any tail. Stop at the first return of the form $w\mapsto wz$. If $z$ is nonempty, $wzzz\cdots$ is periodic with change $|z|$. It cannot return earlier, since every intermediate prefix starts with an input leaf distinct from $w$. At five rows the largest periods found for $h=1,2,3$ were respectively $4,2,1$. Both searches can miss orbits. The proofs supply the upper bounds.

~~~python
from itertools import permutations, product
from functools import cache

@cache
def codes(n):
    if n == 1:
        return [('',)]
    return [tuple('0'+p for p in x)+tuple('1'+p for p in y)
            for i in range(1,n) for x in codes(i) for y in codes(n-i)]

for n in range(1,6):
    words = {''.join(w) for i in range(n) for w in product('01', repeat=i)}
    tables = best = 0
    drift = {}
    for a in codes(n):
        split = {p+t:(j,t) for j,p in enumerate(a) for t in words if len(p+t)<n}
        for b in codes(n):
            for perm in permutations(b):
                tables += 1
                for w in a:
                    x = w
                    for k in range(1,17):
                        j = next((i for i,p in enumerate(a) if x.startswith(p)), None)
                        if j is None:
                            break
                        x = perm[j]+x[len(a[j]):]
                        if x.startswith(w):
                            h = len(x)-len(w)
                            if h:
                                drift[h] = max(drift.get(h,0), k)
                            break
                unseen = set(split)
                while unseen:
                    seen = {}
                    x = next(iter(unseen))
                    while x in unseen:
                        unseen.remove(x)
                        seen[x] = len(seen)
                        j,t = split[x]
                        x = perm[j]+t
                    if x in seen:
                        best = max(best, len(seen)-seen[x])
    print(n, tables, best, drift)
    assert best == 2**(n-1)
    assert drift == {h: 2**(n-h-2) for h in range(1,n-1)}
~~~
