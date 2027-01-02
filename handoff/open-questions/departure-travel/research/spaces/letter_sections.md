# One travel meter and any number of levels: a sphere never stands alone when holes are filled one by one

Move a point in a solid and charge only its total up-and-down travel. The solid may have any number of levels and openings, the cap may be as large as you like and the player may turn around as often as it allows. Can the set of affordable motions be a single sphere of dimension two or more?

**Not if every connected piece of a critical horizontal section has at most one hole.** In such a solid the motions either contain a loop of infinite order in homology, or every homology group in positive degree is zero or needs infinitely many generators. In fact the homology is written down completely by small finite complexes, each repeated infinitely often. The same holds for sections with many holes as long as each hole behaves like its own letter, a condition stated below. Together with [one opening between two rooms](one_opening.md), where the holes may be tangled but there is only one opening, this covers all devices with one meter for which the question is settled so far.

Status:
* Theorem 1 and its two corollaries: written.
* Nothing here is Lean-accepted. An exact program checks the algebra on random small cases.

## Statement

Let $Q\subset\mathbb R^3$ be a compact polyhedron, $a,b\in Q$ and $L\ge0$. Let $P_L$ be the space of continuous paths $[0,1]\to Q$ from $a$ to $b$ whose height has total variation at most $L$, with the uniform topology. Waiting, contact and reversal are legal.

Triangulate $Q$ with $a,b$ among the vertices. The *critical sections* are those at vertex heights. Between two consecutive ones lie open bands. As in [the exact words for housings](single_meter.md#exact-words-for-every-finite-polyhedral-housing), $Q$ is a graph of spaces. It has one vertex space $V$ for each component of a critical section, one edge space $E$ for each component of a band, and closed cylinders $E\times[0,1]$ attached by the line structure of the simplices. An edge has the height gap as its length. All groups $\pi_1(V)$ and $\pi_1(E)$ are free, since planar polyhedra are homotopy equivalent to graphs.

**Letter condition.** One can choose free bases and connecting paths such that at each end of each edge every basis element of $\pi_1(E)$ goes to a basis element of $\pi_1(V)$ or its inverse or to $1$, and different elements that do not go to $1$ go to different basis elements up to inverse.

**Theorem 1.** Assume the letter condition. For every $L$ and every component $K$ of $P_L$ one of these holds.

1. $H_1(K;\mathbb Z)$ has an element of infinite order.
2. For every $i\ge1$ the group $H_i(K;\mathbb Z)$ is zero or not finitely generated.

In particular $K$ is not homotopy equivalent to $S^n$ for any $n\ge2$.

**Corollary 2.** The conclusion holds whenever each component of each critical section has at most one hole.

*Proof.* Take the loops around the holes of $E$ as its basis. Near the critical height the loop around a hole of $E$ becomes, in $\pi_1(V)$, the class of a curve around the holes of $V$ that lie in the limit of that hole. Different holes of $E$ are disjoint, so at most one of them contains the only hole of $V$. That one gives a generator, all others give $1$. The group $\pi_1(V)$ is cyclic, so connecting paths do not matter. $\square$

**Corollary 3.** If moreover the complement of $Q$ in space is connected, as for a housing made of one connected solid, then the second statement holds for every component.

Corollary 3 is proved in step 4.

## Step 1. Plays as walks

This step works for every graph of spaces with connected vertex and edge spaces that have contractible universal covers. Edges have lengths $\ell_e\ge0$, and no edge is a loop.

The *itinerary* of a path is the sequence of vertex spaces it meets, without immediate repetitions. It is finite by uniform continuity, and it is a walk in the graph. Its price is the sum of its edge lengths. Let $P'_L$ be the space of all paths from $a$ to $b$ whose itinerary costs at most $L$. In $Q$ the variation of height is at least the price, so $P_L\subset P'_L$.

A path close to $\gamma$ has an itinerary obtained from that of $\gamma$ by leaving out some visits and cancelling $v\,e\,v'\,\bar e\,v$ to $v$. So price and number of edges do not rise nearby. For a walk $w$ with edges $e_1,\ldots,e_n$ and vertices $v_0,\ldots,v_n$ let $D_w$ be the space of paths with $n$ marked times $t_1<\cdots<t_n$ such that the path is in the open edge $e_i$ at $t_i$, and on $[t_i,t_{i+1}]$ stays in the open star of $v_i$. Let $S$ be a set of interior stays at which $w$ turns back, $e_{i+1}=\bar e_i$. Write $D_w^S$ for the open part where each stay in $S$ remains in the open edge $e_i$.

**Lemma 4.** Let $P_{(n)}$ be the part of $P_L$ or of $P'_L$ where the itinerary has at most $n$ edges. Then $P_{(n)}$ is the homotopy pushout of $P_{(n-1)}$ and the disjoint union of the $D_w$, over the walks $w$ with $n$ edges and price at most $L$, along the parts $\bigcup_{S\neq\emptyset}D_w^S$. The space $D_w^S$ is homotopy equivalent to the space of tuples of points $c_i\in E_i$ and paths joining their images, the $i$th path in the vertex space of $v_i$, or in $E_i$ for $i\in S$.

*Proof.* This is the argument for two rooms in [Lemmas A and B](one_opening.md#step-1-only-the-number-of-crossings-matters). The set $Z_w$ of paths with itinerary exactly $w$ is closed in $P_{(n)}$, and the sets for different $w$ are disjoint and have disjoint neighborhoods. Over $Z_w$ the possible marks form a product of open intervals. So near $Z_w$ one can choose marks continuously, and marked paths near $Z_w$ retract to this choice. Both spaces are glued from the same pieces there. A marked path fails to have itinerary $w$ exactly when some interior stay misses its vertex space. It then remains in one open edge, so that stay turns back. For the second claim move each stay along the cylinder lines to its vertex space, or to the middle of the edge for $i\in S$, and concentrate crossings near the marks. In $P_L$ the variation is convex under this linear change of height, and it ends at most at the price of $w$. $\square$

Hence $P_L\subset P'_L$ is a homotopy equivalence, by induction on $n$ and the gluing lemma. Every path has a finite itinerary and the stages are open, so the union causes no trouble. By the same induction **$P'_L$ depends only on the graph of spaces up to equivalences of its vertex and edge spaces that commute with the attaching maps up to homotopy.** To see that such data induce a map, use the outer thirds of each cylinder for the homotopies and count a visit to a vertex space as soon as an outer third is entered.

Lemma 4 is the capped form of a known description. For a pushout of spaces without prices, [Wärn](https://arxiv.org/abs/2402.12339) builds the path spaces by the same alternating steps (Construction 3.8 and Theorem 3.6 there).

Take homology with integer coefficients. Write $G_v,H_e$ for the groups and let $N_v(e,e')$ be $\mathbb Z[G_v]$ if $e'\ne\bar e$ and the mapping cone of $\mathbb Z[H_e]\to\mathbb Z[G_v]$ if $e'=\bar e$. Then
$$
H_*(P_{(n)},P_{(n-1)})=\bigoplus_w H_*\bigl(\mathbb Z[G_{v_0}]\otimes_{H_{e_1}}N_{v_1}(e_1,e_2)\otimes_{H_{e_2}}\cdots\otimes_{H_{e_n}}\mathbb Z[G_{v_n}]\bigr) \tag{1}
$$
with derived tensor products.

## Step 2. Letters in the universal cover

Let $M$ be the component of $Q$ containing $a$ and $b$, and $\widetilde M$ its universal cover with the induced graph of spaces. Fix a lift of $a$. Then $P_L$ is the disjoint union, over the lifts of $b$, of the corresponding spaces in $\widetilde M$. So we may study one lift of $b$.

Call letters of $Q$ related if an edge basis element goes to one and the next. A letter is *dead* if it is related, through any chain, to one that goes to $1$. Dead letters are trivial in $\pi_1(M)$. After deleting them all edge maps are injective, since different live letters go to different live letters. Thus the free groups on live letters embed in $\pi_1(M)$, and the kernel of $\pi_1(V)\to\pi_1(M)$ is the normal closure of the dead letters of $V$. This kernel is free on the elements $gzg^{-1}$, with $z$ dead and $g$ in the free group on the live letters. The same holds for $E$. An edge map takes such a basis element to another one or to $1$, again injectively on those that survive. Passing to another lift multiplies $g$ on the left. So **the letter condition also holds for $\widetilde M$, with these conjugates as letters.** The graph $T$ underlying $\widetilde M$ is a tree, since $\pi_1(\widetilde M)=1$ maps onto its fundamental group.

Follow one letter through $T$. Distinct letters at a place stay distinct, so the places where it lives map injectively to $T$ and form a subtree $Y$. At some edges $e$ of $Y$ the letter goes to $1$ at the end $v$. Call $v$ a *filling vertex* of $Y$. Let $Y^+$ be $Y$ with its filling vertices.

Each vertex space of $\widetilde M$ is equivalent to a wedge of circles, one for each letter with $v\in Y^+$, together with a disk on each circle whose letter is filled at $v$. Each edge space is a wedge of circles that includes in both ends. By step 1 we may use this model. Let $M^\circ$ be the model without the centers of the disks. It is a tree of free groups with injective maps that send letters to letters, so
$$
F=\pi_1(M^\circ)\ \text{ is free with one generator } z_Y \text{ for each letter } Y .
$$

**Prices.** An element $g\in F$ determines the class of a path in $M^\circ$ between the chosen lifts. Write $g$ as a reduced word with syllables $z_{Y_1}^{k_1}\cdots z_{Y_n}^{k_n}$, where neighbors have different letters. The least price of a walk in this class is the length of the shortest walk in $T$ from $a$ to $b$ that passes vertices $v_1,\ldots,v_n$ in this order with $v_i\in Y_i^+$. Such a walk can carry the syllables. Conversely, a walk for $g$ gives a product of letters, each used at a vertex of $Y^+$. The occurrences that survive free reduction are in order. Two consequences will be used.

* The price depends only on the *type* $\tau=(Y_1,\ldots,Y_n)$ and not on the exponents.
* A walk that carries the type $\tau$ also carries **every** choice of exponents, zero included, after all cancellations.

## Step 3. A chain complex for all budgets

Regard the center of each disk as an additional vertex, joined to the vertex below it by an edge of length zero with group $\langle z_Y\rangle$. This changes neither paths nor prices. Filter the affordable paths by the number $j$ of visits to centers. Nearby paths have at most as many visits, so Lemma 4 applies to each stage and its walks.

In (1) a visit to a center always turns back and contributes the cone of $\mathbb Z[z,z^{-1}]\to\mathbb Z$. This is the ideal $(z-1)$ shifted by one. As a bimodule it is $\mathbb Z[z,z^{-1}]X$ with $X$ in degree one, $Xz=zX$ and boundary $X\mapsto z-1$. All other edge maps are injective. Their turning terms are free on the remaining cosets and lie in degree zero. So the $j$th relative homology is concentrated in degree $j$. As for cellular homology, **$H_*(P_L)$ is the homology of a complex $B_L$ whose degree $j$ part is the $j$th relative group.** By normal forms in the tree of groups $M^\circ$ it is free on the expressions
$$
g_0X_1g_1X_2\cdots X_jg_j,\qquad g_i\in F,
$$
where $X_i$ belongs to a disk $v_i$ of a letter $Y_i$, powers of $z_{Y_i}$ may move across $X_i$, and $X_iz^kX_{i+1}$ with the same disk does not occur. The price is the least length of a walk from $a$ to $b$ that carries the $g_i$ and visits the filling vertices $v_i$ in between. Only expressions of price at most $L$ are used.

The boundary replaces one $X_i$ by $z_{Y_i}-1$, with sign $(-1)^{i-1}$, and then reduces in $F$. If two visits to the same disk thereby become neighbors, they merge to one visit, the family has at most $j-2$ visits and the term is zero.

Write each basis element as a reduced word whose syllables are either $z_Y^k$ with $k\ne0$, or $z_Y^k$ with $k\in\mathbb Z$ times a nonempty product of letters $X_v$ for filling vertices of $Y$. Its type is the sequence of letters $Y_i$, where a syllable with an $X$ counts even if $k=0$.

## Step 4. A letter that can be filled in two ways

Suppose that for some type $\tau$ and some syllable $i$ there are two different filling vertices $v\ne v'$ of $Y_i$ such that the words of type $\tau$ with one $X_v$, or one $X_{v'}$, at syllable $i$ are affordable, and that a word $g$ of this type lies in $K$. Going from $g$ through the disk at $v$ raises the exponent by one and going through the disk at $v'$ lowers it again. This is a loop $\lambda$ in $K$. Sweeping gives a map from a sphere to $\widetilde M$, and a homomorphism $H_1(K;\mathbb Z)\to H_2(\widetilde M;\mathbb Z)$. The sphere meets the center $c$ of the disk at $v$ once and transversally, so its image in $H_2(\widetilde M,\widetilde M\setminus c)\cong\mathbb Z$ is a generator. Thus $\lambda$ has infinite order, which is statement 1.

*Proof of Corollary 3.* If the complement of $Q$ is connected, $M$ has $\pi_2(M)=0$. Otherwise the sphere theorem gives an embedded two-sphere in a thin regular neighborhood of $M$ that does not bound a ball there. In space it bounds a ball, which then contains points outside $Q$, and so does its exterior. This separates the complement. Hence $H_2(\widetilde M)=\pi_2(M)=0$ and the loop $\lambda$ cannot occur. $\square$

## Step 5. The complex splits by types

Assume from now on that the situation of step 4 does not occur for $K$. Then in words belonging to $K$ every syllable has at most one $X$, and for each type $\tau$ and syllable $i$ the possible $X$ is the same one. Write $c(\tau,S)$ for the price of the words of type $\tau$ with $X$ at the syllables in $S$. It does not decrease as $S$ grows. Put
$$
\mathcal K_\tau=\{S:\ c(\tau,S)\le L\},\qquad N(\tau)=\{i:\{i\}\in\mathcal K_\tau\}.
$$
This is a finite simplicial complex with vertex set $N(\tau)$.

**Lemma 5.** If $i\in N(\tau)$, then for all exponents $y_1,\ldots,y_n\in\mathbb Z$, zeros included, the words with exponents $y$ and with $y$ changed in the place $i$ lie in the same component of $P_L$.

*Proof.* Take a walk of price at most $L$ that carries $\tau$ and visits the filling vertex at syllable $i$. It carries all exponents. At the disk turn the remaining path to change the exponent in place $i$. $\square$

Let $x=(x_1,\ldots,x_n)$ be exponents and $S\in\mathcal K_\tau$, with $x_i\ne0$ for $i\notin S$. Consider words of type $\tau$ in $K$ with $X$ at $S$ and define
$$
\beta(x,S)=\sum_{E\subset N(\tau)\setminus S}(-1)^{|E|}\,\bigl(\text{the word with exponents } x \text{ and } X \text{ at } S, \text{ with the syllables in } E \text{ deleted}\bigr).
$$
In other words, each syllable $z^{x_i}$ with $i\in N(\tau)\setminus S$ is replaced by $z^{x_i}-1$. Deleting syllables does not raise the price, and by Lemma 5 all these words are in $K$. If a deletion makes two $X$ of one disk neighbors with only a power of $z$ between them, the term is zero as in step 3. All terms except the one for $E=\emptyset$ have fewer syllables. So the elements $\beta(x,S)$ are another basis of the part $B(K)$ of $B_L$ that belongs to $K$.

Replacing $X$ by $z-1$ at a syllable $i\in S$ turns $z^{x_i}X$ into
$$
z^{x_i+1}-z^{x_i}=(z^{x_i+1}-1)-(z^{x_i}-1).
$$
Therefore the boundary of $\beta(x,S)$ is a combination of elements $\beta(x',S\setminus i)$ **of the same type and with the same exponents outside $N(\tau)$.** Let $J$ be the free group of infinite rank with basis $z^k-1$, $k\ne0$. The map $z^kX\mapsto(z^{k+1}-1)-(z^k-1)$ is an isomorphism from the span of all $z^kX$ to $J$. With this identification
$$
B(K)\cong\bigoplus_{(\tau,\,x')}\ J^{\otimes N(\tau)}\otimes\widetilde C_{*-1}(\mathcal K_\tau),
$$
where $x'$ runs over the exponents outside $N(\tau)$ that occur in $K$, and $\widetilde C$ is the augmented simplicial chain complex. By Lemma 5 it does not matter which exponents stand inside $N(\tau)$. Hence
$$
\boxed{\;H_i(K;\mathbb Z)\cong\bigoplus_{(\tau,\,x')}J^{\otimes N(\tau)}\otimes\widetilde H_{i-1}(\mathcal K_\tau;\mathbb Z)\;} \tag{2}
$$
Types with $N(\tau)=\emptyset$ contribute one $\mathbb Z$ in degree zero. All others have a nonempty complex and contribute nothing in degree zero. As $K$ is connected, there is exactly one word in $K$ of the first kind. In degree $i\ge1$ each nonzero summand has the factor $J^{\otimes N(\tau)}$ with $N(\tau)\ne\emptyset$, which is free of infinite rank. So $H_i(K;\mathbb Z)$ is zero or not finitely generated. This proves Theorem 1. $\square$

With coefficients in any field the same formula shows that each reduced homology group of $K$ is zero or infinite-dimensional.

## An example

[Two capped rings](single_meter.md#a-housing-that-changes-its-answer-infinitely-often) stand on a common floor, three units above it, with caps one unit higher. Both ends are on the floor. There are two letters. One trip to a ring costs six, and two more units reach the cap. For $12\le L<14$ the type with both letters costs $12$ and cannot be filled, so there are infinitely many components. For $14\le L<16$ either cap can be reached but not both in one play. Then $\mathcal K_\tau$ is two points for the two types with one visit to each ring, and the single component has a first homology group of infinite rank. At $L=16$ it vanishes again.

## What was checked

`python3 -B lab/test_letter_sections.py` takes a few seconds. It builds the complex of step 3 for the two rings and for 400 random trees with up to three letters that may share vertices, with prices computed from the tree. It keeps nonnegative exponents of total weight at most four, which is a subcomplex. For each of its 2069 components it compares the Betti numbers modulo a large prime, computed from the original boundary, with the sum in (2) over the same exponents. It also confirms that the boundary of a boundary is zero and that prices never rise along it. The topology of steps 1 to 4 is a proof without a program.

## Open steps

**What is missing.**

* *A second reading.* The steps most worth checking are Lemma 4 for general graphs of spaces, the statement after it that only the equivalence type of the vertex and edge spaces matters, and the identification of the relative groups in step 3 with words of price at most $L$.
* *Tangled holes together with several openings or several heights.* A section with many holes can receive curves from different bands that are not part of one common basis. For example two rings may surround the two rows of four holes and two other rings the two columns. Then the words of step 5 have no basis that respects all prices. Two rooms and one opening are settled by a [different argument](one_opening.md), also when the holes are tangled. Two rooms with two openings and no common basis are covered by neither note.
* *Components that satisfy statement 1.* They can have finitely generated homology. [The shell](one_opening.md#the-shell-exactly-one-class-and-a-loop-that-never-leaves) has one class in each degree up to a bound. Without the letter condition it is not known whether a component that uses a floating core can be simply connected.

**What to do next.**

1. Extend step 5 to filled loops that are products of letters but still form a free basis together, possibly a different one at each budget. The prices must not rise when a filled syllable is deleted. That is the only property of the basis that step 5 uses.
2. For truly tangled holes the filled loops at one level present a trivial group without being a basis. A housing with a knotted pillar whose top is free gives such examples. The module argument of Case III in the note on one opening handles them for one opening. The first test is a pillar with two local tops and one local bottom, next to a second opening.

**A route that fails.** One would like to define, for a word $x$ in $K$, the set of syllables that can be removed at some later stage, and use all of them in $\beta$. This is not consistent. In $u\,z^aw\,z^{-a}v^bw'v^{-b}u^{-1}$ with $w,w'$ removable it can happen that each of the exponents of $z$ and $v$ can be changed alone but not both together. Using only the syllables in $N(\tau)$, which are removable at the type itself, avoids this.

## Sources

[One travel limit and the obstruction to finite mergers](single_meter.md) treats components, with a slightly weaker condition on letters. [Nested rooms](roof_forests.md) have the analogous alternative for independent prices. David Wärn, [Path spaces of pushouts](https://arxiv.org/abs/2402.12339), contains the alternating construction without prices. The sphere theorem, normal forms for graphs of groups and the gluing lemma are standard. A search for path spaces with a cap on the variation of one function found no earlier result of this kind.
