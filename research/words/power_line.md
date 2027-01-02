# A line of almost linear length for an arbitrary permutation table

For $n$ requested permutations of $q$ letters, two controls on

$$2q\,n\exp(O(\sqrt{\log n}))$$

slots suffice. One request repeats the **same** three scans twice. The six scans return the requested permutation on two copies of the letters at home, fixing every other slot. This version of the [two-dimensional tape](power_tape.md) uses a single cyclic line. The saving in cells comes at the cost of longer addresses. The line also has a sharp limitation. Erasing all unintended effects in one query is impossible for this choice of lamps.

Use traversal order throughout. $XY$ means $X$ followed by $Y$. A permutation acts on the letter occupying a slot and the entire permutation is observed. All moves have inverses for reset. Write

$$D_d=X^dY^d(XY)^{-d}.$$

The output is $D_d^2$. If $XY$ is provided as a separate instruction the cost is $6d$ individual steps, otherwise $8d$ steps using $X,Y$ and their inverses.

## The line

Choose $n$ distinct integers $B\subseteq[0,L]$. Form

$$m=7(2L+1),\qquad T=\{7b+2:b\in B\}.$$

The cells are $\mathbb Z/m$ with home $0$. To each request at $t\in T$ assign involutions $a_t,b_t$ on the letters of one cell, allowing identity. For a permutation $\pi_t$ use $2q$ letters and choose them so $(a_t b_t)^2$ applies $\pi_t$ on both copies. Explicitly double every cycle, interleaving its two copies. On its new cyclic list of positions take $i\mapsto-i$ followed by $i\mapsto1-i$. The product advances one place and its square advances two.

Define a function $A$ on cells by $A(t)=a_t$, $A(1-t)=b_t$, with identity elsewhere. The two types of marked positions have residues $2,-1$ modulo seven. No two adjacent positions are marked. The actual lamp at $k$ is $F(k)=A(k)A(k+1)$.

* $X$ applies $F(k)$ then moves one place forward.
* $Y$ moves two places backward, leaving the letter alone.

Thus $XY$ applies the same lamp then moves one place backward. A query returns each cell to itself. The product of the forward lamps telescopes to $A(k)A(k+d)$. The backward lamps telescope in reverse order because adjacent $A$ values commute. Undoing the backward run gives the full query at cell $k$ as

$$D_d(k)=A(k)\,A(k+d)\,A(k+1-d)\,A(k+1). \tag{1}$$

The possible residues of $k$ in the four factors are, in order,

$$\{2,-1\},\qquad \{0,-3\},\qquad \{3,0\},\qquad \{1,-2\}.$$

The only overlap occurs in the two middle factors at residue zero. There they supply $a_t,b_u$ together exactly when

$$k=t-d=d-u,\qquad t,u\in T.$$

Equivalently $t+u=2d$ in the integers. Indeed division by seven leaves a congruence modulo $2L+1$ with both sides between zero and $2L$. At home the pair is $a_d,b_d$. At a cell with at most one marked factor the square is identity.

**Exact criterion.** For given labels, the line realizes every request without any other motion after the two queries if and only if $a_t$ commutes with $b_u$ for every nonconstant ordered progression $t,d,u$ of addresses. This follows because $(a_t b_u)^2=1$ is equivalent to commutation. For arbitrary tables on at least two letters, the necessary and sufficient condition on $B$ is therefore absence of nonconstant three-term arithmetic progressions. Necessity holds even for the interleaved reflections. Request the same transposition everywhere, so every such extra pair has a nontrivial square.

For example $B=\{0,1,3\}$ gives addresses $2,9,23$ on 49 cells. Replacing $3$ by $2$ gives $2,9,16$ on 35 cells. At the middle request the extra pair $a_2,b_{16}$ acts at $k=-7$, cell 28, and the reversed pair acts at cell 7. Direct replay of the repeated transposition table finds exactly these two incorrect cells. The same check agreed with the criterion on all 119 nonempty subsets of $\{0,\ldots,6\}$ of size at most five. To reproduce, use four letters with $a_t=(1\ 3)$ and $b_t=(0\ 1)(2\ 3)$ in cycle notation. For each start $k$, apply the lamps at $k,\ldots,k+d-1$ and then $k-d+1,\ldots,k$ in ascending order, twice. Only the home permutation should differ from identity, by $(0\ 2)(1\ 3)$.

## Size and the cost of avoiding overlaps

For a quick deterministic choice, take the binary digits of $0,\ldots,n-1$ and read them in base three. There is no carry in adding two of these numbers. A sum equal to twice another forces equality digit by digit. This gives $O(n^{\log_2 3})$ cells.

For the stronger bound use [Behrend's sphere construction](https://doi.org/10.1073/pnas.32.12.331). For $n\ge2$ set

$$r=3+\lceil\sqrt{\log_2 n}\rceil,\quad Q=\left\lceil(rn)^{1/(r-2)}\right\rceil.$$

Group the $Q^r$ vectors in $\{0,\ldots,Q-1\}^r$ by squared length. There are at most $rQ^2$ lengths, so one class has at least $Q^{r-2}/r\ge n$ members. Take the first $n$ in a largest class, breaking ties by smaller squared length and using lexicographic order. Interpret the vectors as base $2Q$ numerals. An arithmetic progression of three such numbers yields a vector midpoint by the absence of carries. Equal squared lengths force the endpoints to coincide. We can take $L=(2Q)^r-1$. Since $\log((2Q)^r)\le \log n+O(\sqrt{\log n})$, both the number of cells and the largest address are at most $n\exp(O(\sqrt{\log n}))$. For $n=1$ use $B=\{0\}$.

In fact an $O(n)$ cell guarantee fails even in a broader version of this layout. Keep (1) and the two positions $t,1-t$ per address on an arbitrary cycle. Require all $2n$ positions distinct, none at $0,1$, no two adjacent, with **independent arbitrary involution choices** on at least three letters. Write $S=T\cup(1-T)$. The exact conditions for universal isolation are, for each $d\in T$,

1. neither $d$ nor $d-1$ belongs to $S-S$,
2. the only ordered representation of $2d-1$ as a difference in $S-S$ is $d-(1-d)$.

Here all differences are modulo the cycle length. Indeed condition 1 excludes collisions of an outer and a middle position in (1), and condition 2 excludes collisions of the middle positions except at home. The two outer positions cannot both be marked. Conversely two marked factors off home suffice for failure by placing two noncommuting transpositions there and identities everywhere else. The positions in (1) are distinct since $d\ne0,1$ and $2d\ne1$ modulo the cycle length.

In particular a nonconstant progression $t,d,u$ would give $t-(1-u)=2d-1$. Thus the integer representatives of $T$ are progression-free. [Roth's theorem](https://doi.org/10.1112/jlms/s1-28.1.104) rules out positive density, and the [Bloom–Sisask bound](https://arxiv.org/abs/2309.02353) gives the quantitative lower bound

$$m\ \ge\ n\exp(c(\log n)^{1/9})$$

for some $c>0$ and sufficiently large $n$. In the residue-seven layout this same bound already applies to arbitrary interleaved permutation tables on $q\ge2$, by the earlier exact criterion. It does not apply to arbitrary finite controls.

## What goes wrong with one query

There are two separate obstructions.

**Isolation.** Allow any length cycle, with any involutive lamp $F(k)$ and the same two shifts. Put $P_k=F(k)\cdots F(k+d-1)$. Then $D_d(k)=P_k P_{k+1-d}$ since the second product comes from undoing a backward run. If all cells except home see identity, $P_{k+1-d}=P_k^{-1}$ whenever $k\ne0$. Follow the cycle of the translation $k\mapsto k+1-d$ from $1-d$ back to zero. This gives $P_{1-d}=P_0^{\pm1}$, including the fixed-point case. Consequently $D_d(0)$ can only be identity or $P_0^2$. For $F(k)=A(k)A(k+1)$ with neighboring commuting involutions and $A(0)=1$, we have $P_0=A(d)$, which rules out every nonidentity isolated result.

**Even if the other cells are allowed to participate**, for the progression-free residue-seven construction, each nontrivial pair of labels has a private parity test. At $k=2d-1$ the query $D_d$ applies $a_d$. Another query $D_e$ could act there only through an address $t$ satisfying $t+e=2d$, which forces $t=e=d$. Likewise at $k=1-2d$ the only possible action is $b_d$ from $D_d$. For each $d$ with at least one nonidentity label, choose the corresponding cell. Restriction to those cells maps the group generated by the single queries onto a product of one order-two group per chosen address, taking each such query to its own basis vector. In particular every identity word uses each active query an even number of times. No nontrivial full multiplication table of single queries is possible here. Even the relation $D_i^2=D_j$ forces $D_j=1$.

Run `python -B lab/power_line.py` and `python -B lab/test_power_line.py`. The [compiler](../../lab/power_line.py) chooses the smaller span from the ternary and sphere constructions. It counts suffixes of each squared length to unrank just the selected sphere points, then subtracts the smallest selected number. The [tests](../../lab/test_power_line.py) compare the interference formula to full permutations, including all 119 layouts and the private parity checks.

The [five-letter alternating example](power_simple.md) shows why the scope matters. Three powers alone can realize a nonabelian simple group in a different finite construction. The results here concern symbolic permutations and make no assertion of a manufactured kit or measured playing difficulty.
