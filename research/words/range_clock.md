# When must a quotient repeat each answer twice?

One pair of controls can enumerate the integers exactly once. If each dial in an unbounded chain of finite observations visits its values once per period, the same controls necessarily generate extra elements that **no finite test can separate from the integers**. If we require every outsider to be distinguishable, two visits per value suffice. Among balanced periods that factor of two is sharp.

We prove this for every countably infinite residually finite answer group, with a chosen chain of finite tests. We can even prescribe the group of indistinguishable elements. The essential construction uses the same finite [periodic permutation tape](power_period.md), with a particular ordering of the letters.

## Statement

Use the [range theorem](power_range.md) and write products in traversal order. In a residually finite group $G=\langle X,Y\rangle$ set

$$
W_i=\big(X^{6i+3}Y^{6i+3}(XY)^{-(6i+3)}\big)^2.
$$

The playable indices are $i\in\mathbb N$ starting at zero. The same word makes sense for $i\in\mathbb Z$ by reversing moves. For a subgroup $H\le G$, its **closure in $G$** consists of elements $g\in G$ for which every homomorphism $\phi$ to a finite group satisfies $\phi(g)\in\phi(H)$. This is the profinite topology on the abstract group. Its completion can contain further elements.

Fix an infinite profinite group $K$ given by a nested separating chain of continuous finite quotients $q_j:K\to Q_j$ of orders $m_j$, starting with $m_0=1$. Use surjective maps and drop repeated levels, so $m_j$ strictly increase and divide their successors. Take any countable groups $H\le J\le K$ with $H$ dense. Such a setup is available for every countably infinite residually finite $H$ by taking its closure in a countable separating product. Both cases below are available. An infinite profinite group with this chain is uncountable by repeated branching, so one can enlarge $H$ by adjoining any one point of $K$ outside it.

**Theorem.** There exists a two-generator residually finite $G$ containing a copy of $J$ such that

* $i\mapsto W_i$ enumerates $H$ bijectively on $\mathbb N$.
* The closure of $H$ in $G$ is exactly $J$. The topology induced on $J$ by all finite maps of $G$ is exactly its topology from $K$. Thus the closure of $H$ in the profinite completion of $G$ is a copy of $K$.
* If $J>H$, the negative indices enumerate $J\setminus H$ bijectively. At every level $q_j(W_i)$ has least period $m_j$, visiting each value once per period.
* If $J=H$, the negative indices repeat the nonnegative list by $W_{-1-i}=W_i$. At every nontrivial level the least period is $2m_j$ with exactly two visits per value.

These are periods of the **answers** in the chosen chain. Every $q_j$ restricts onto $Q_j$ on $H$ by density. The controls implementing an individual period $n$ still use side $6n$ and $72m_j n^2$ slots with the regular action. There is no claim of minimum slot count.

## Why closedness costs a second visit

In any residually finite host, every $W_i$ with $i<0$ is in the closure of the nonnegative range. In each finite projection the sequence is periodic on all of $\mathbb Z$. In particular an enumeration closed in $G$ must have $W_{-1}=W_c$ for some fixed $c\ge0$.

Take any surjective finite quotient $q:H\to Q$ continuous for the topology from $G$. It factors through the image of $H$ in some finite quotient of $G$ because its kernel contains the intersection with a finite-index normal subgroup of $G$. Consequently the projected list is periodic, and its periodic continuation at $-1$ equals its value at $c$. If all $m=|Q|$ outputs occurred once per period, this would force $m\mid c+1$. Thus for $m>c+1$ the period exceeds $m$. If every value occurs equally often the period is at least $2m$. Without balance this argument only gives the strict inequality.

In fact, if arbitrarily large observations have a single visit per value, *all* negative indices give distinct outsiders. Any equality to a nonnegative index or to another negative index would force the same fixed nonzero index difference to be divisible by arbitrarily large orders.

For example take $H=\mathbb Z$ with the factorial quotient chain and $K=\widehat{\mathbb Z}$. The folded enumeration $0,-1,1,-2,\ldots$ realizes the closed case by the construction below with $b$ the identity. Requiring one visit simultaneously for every quotient would be stronger even without closedness. A bijection $\mathbb N\to\mathbb Z$ with period $m$ modulo **every** $m$ would preserve congruence in both directions at every modulus. The absolute differences of any two indices and of their outputs would have identical positive divisors, hence would be equal. No isometry of a ray onto the entire integer line exists.

## Matching residues to elements

Write $D=\varprojlim_j\mathbb Z/m_j$. Its finite partitions by residues and those of $K$ by the $q_j$ have the same branching numbers $m_{j+1}/m_j$. Integers inject into $D$, and either half of the integer line is dense there. We build a homeomorphism $b:D\to K$ matching each level bijectively. No group homomorphism is required. It preserves normalized Haar measure since corresponding cells have mass $1/m_j$.

For the single-visit enumeration alone there is an elementary recipe. Fix a listing of $H$. Give the first $m_j$ positions the first representative in this listing of each $Q_j$ value. On refinement keep old positions. Their occupants are still first in their refined fibers. For each old residue put the first representatives of its remaining child fibers into the remaining positions congruent to it modulo $m_j$. This gives compatible bijections. Every listed element occurs because some level separates it from all its predecessors. The rule is effective with a computable listing, effective quotient evaluations and complete finite image lists.

For the theorem require the following additional matches.

| Case | Domain dense subsets | Corresponding target subsets | Answer at integer $i$ |
| --- | --- | --- | --- |
| $J>H$ | $\mathbb N$, negative integers | $H$, $J\setminus H$ | $b(i)$ |
| $J=H$ | $\mathbb Z$ | $H$ | $b(\theta(i))$ |

Here $\theta(2r)=r$ and $\theta(2r+1)=-1-r$ for all integers $r$. This maps the nonnegative integers bijectively onto $\mathbb Z$ and satisfies $\theta(-1-i)=\theta(i)$. Its period modulo $m>1$ is exactly $2m$. An even period $2s$ requires $m\mid s$. An odd period $2s+1$ at indices zero and one would require both $s+1$ and $s+2$ divisible by $m$.

When $J>H$, the complement $J\setminus H$ contains a whole translate of the dense subgroup $H$. To match the indicated sets, keep bijections through a finite level together with finitely many permanently matched points agreeing in exactly the same levels on either side. To match a new point, refine far enough to distinguish it from all previously marked points on its side. At each refinement pair the children of corresponding cells, honoring existing matches. Agreement at exactly the same levels makes these requirements consistent. In the new point's paired cell choose a point from the required dense subset. This works from either side. Alternate through all lists, increasing the level without bound. The nested assignments define $b$.

## Preventing extra finite observations

Periods measured in the constructed finite coordinates alone need not account for all finite maps of an abstract subgroup. We add a requirement during the matching. Put $A=\mathbb N$ for $J>H$ and $A=\mathbb Z$ otherwise, so $b(A)=H$.

Require every periodic function $a:\mathbb Z\to F$ into a finite group such that $b(s)\mapsto a(s)$ on $s\in A$ defines a homomorphism on $H$ to factor through a residue modulo some $m_j$. This is automatic when every positive integer divides some $m_j$, as in the factorial example.

There are countably many periodic tables into finite groups up to relabeling. Interleave the following step once per candidate, retaining every earlier point match. If the table already factors there is nothing to do. Otherwise let $n$ be a period. Refine until $\gcd(n,m_j)$ has stabilized at $d$. Some residue modulo $d$ contains two classes modulo $n$ with different table values. In **every** deeper residue inside it both values remain available on $A$, by the Chinese remainder theorem.

Choose one corresponding target cell and an unmatched $z\in H$ in it other than identity. Choose unmatched $u,v\in H$, distinct from each other and from $z$, with $uv=z$. Indeed take $u$ in the kernel of a level detecting $z$, and set $v=u^{-1}z$. The kernel in $H$ is infinite, the two elements have different images and only finitely many choices are forbidden. Match $u,v$ to $s,t\in A$ as above. Now refine to separate $z$ from all marked points. Its partner cell still permits both table values. Match it to a $w\in A$ with $a(w)\ne a(s)a(t)$. This permanently rules out the table as a homomorphism.

This argument is existential. We do not use an algorithm for deciding that the gcd has stabilized.

## Keeping outsiders distinguishable

Write $f(i)$ for the integer answer specified by the table of matches. For every $j$ compile one period of $q_j f$ by the periodic tape. Put the component controls together in the product of the finite permutation groups and let $G$ be the **abstract** subgroup generated by the two resulting tuples. As in [the range proof](power_range.md#when-the-output-list-is-prescribed), embed $K$ diagonally by right multiplication on both home copies of $Q_j$, fixing all other slots. This is a closed embedding by compactness and separation. The coordinate projections also separate points of $G$, giving residual finiteness. Then $W_i=f(i)$ there for every integer, including negative indices by periodicity. In particular $J\le G$.

The main issue is to ensure $G\cap K=J$. We use the compiler's freedom to choose the starting point on each cycle.

Assign weight $1+|i|$ to $f(i)$ and its inverse. In $Q_j$ let $\ell_j(x)$ be minimum total weight of an expression for $x$ in these projected letters. All values occur, so lengths are finite. Only the cheapest index of each residue in a period is needed. Order the labels by increasing length, breaking ties arbitrarily. This makes the compiler start every right-multiplication cycle at a minimum-length element $c$ on it.

For an address $i$, let $g=q_j f(i)$. Write a cycle label as $x=cg^k$ and the copy bit as $\epsilon$. Its doubled position is $2k+\epsilon$. The two [reflections](power_tape.md#how-to-operate-it) send this position to its negative or to one minus itself. The resulting underlying labels are respectively

$$
c x^{-1} c\,g^{-\epsilon},\qquad c x^{-1}c.
$$

The multiplication order here matters even for a single cycle in a nonabelian group. Both lengths are at most $3\ell_j(x)+1+|i|$ since $\ell_j(c)\le\ell_j(x)$.

Now let a word of length $L$ in $X,Y$ and their inverses represent $k\in G\cap K$. Follow one label starting at identity at home. Lift the grid walk to integer coordinates. Every lamp read occurs in $[-L,L]^2$, including the landing point of a reverse east step. A left square uses columns $6i+2,6i+3$ and a right square uses rows $6i+2,6i+3$ modulo the side $6n$ for period $n$. Adding a period to the index shifts that coordinate by the whole side. Thus any lamp read has a signed representative with $|i|\le L+1$, uniformly over all levels.

Starting at length zero, at most $L$ reflections give

$$
\ell_j(q_j k)\le (L+2)(3^L-1)/2 .
$$

There are only finitely many signed words within this weight bound, independently of $j$. One of them represents $q_j k$ for arbitrarily large $j$. By nesting and separation the same word represents $k$ in $K$. Its letters belong to $J$, proving the intersection claim.

Every element of $G$ outside $K$ is excluded from the closure of $H$ by finite product coordinates since $K$ is closed there. All of $J$ belongs to that closure by the negative-index argument. Finally take an arbitrary homomorphism $\phi$ from $G$ to a finite group. Apply the preceding table requirement to $a(s)=\phi(W_s)$ if $J>H$ and $a(s)=\phi(W_{2s})$ in the folded case. Both are periodic and represent $\phi$ on $H$ under $b$. Hence $\phi|_H$ factors through some $Q_j$. This factorization extends to $J$ since $H$ is dense there in the induced topology and the coordinate maps are continuous. Conversely the coordinates give all the chosen $Q_j$ on $J$. This proves the asserted topology and completion.

## An outsider that looks like an answer on every finite dial

Use additive groups $K=\mathbb Z_3$ (the 3-adic integers), $J=\mathbb Z$, $H=2\mathbb Z$, with the quotients modulo $3^j$. Each parity class is dense by the Chinese remainder theorem. Seed the point matching with $b(-1)=1$ and $b(0)=2$, which agree at level zero and separate at every later level on both sides. Put $g=W_{-1}$. Then $g$ has infinite order, $W_0=g^2$, and the playable list enumerates **all even powers of $g$ exactly once**, including negative ones and identity. The cyclic subgroup generated by $g$ is closed, while that generated by $g^2$ has closure $\langle g\rangle$. In any finite projection $g$ has order a power of three. If its order there is $3^a$, that projection identifies $g$ with $g^{1+3^a}$. No even power equals it in $G$.

## Comparisons and checks

* [Amice, §§1–2, especially pp. 126 and 131](https://www.numdam.org/article/BSMF_1964__92__117_0.pdf#page=11) studies regular inverse systems and representative blocks, including choices from a dense subset. [Chabert, Fan and Fares, §3.2](https://doi.org/10.3934/dcds.2009.25.777) relate minimal isometries to strong orderings on valued sets. In the single-visit case our index congruences are that same type of distance constraint. We additionally prescribe the sets visited by the two halves of the orbit and enforce the multiplication test on periodic tables.
* [Wilson, Theorem A](https://doi.org/10.1007/BF01293535) already gives two-generator residually finite embeddings. [Kionke and Schesler, Additio 1.5 and its proof](https://arxiv.org/pdf/2212.07165#page=3) prescribe the induced profinite topology for finitely generated inputs in finitely generated branch groups. Our assertion specifies both the completion and which elements of it occur inside the abstract host under the fixed power formula. Historical priority is unverified.
* Run `python -B lab/test_range_clock.py` for the [finite check](../../lab/test_range_clock.py) on all $720$ orders of $S_3$, first directly and then folded with $\theta$ modulo six. For each table sort labels by $\ell_j$ using shortest paths with edge costs $1+\min(i,n-i)$ for a letter and its inverse. Apply [the tape reflections](../../lab/power_tape.py) to each right translation. The least periods were six and twelve. The doubled products on every slot and all $311{,}040$ single-reflection length inequalities passed. This checks the local calculation.
* [TapeRange](../../proofs/TapeRange.lean) covers the earlier marked criterion. The matching, closure and weighted-length arguments here are mathematical proofs outside Lean. Any finite set of these permutation tests can run together on [one shared plate](../universal/lane_plate.md) by using a display for each starting slot and applying the same two commands to every display of that test. No finite mechanism or finite test observes the entire infinite range.
