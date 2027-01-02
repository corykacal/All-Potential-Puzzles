# Every finite group has a table in one pass

**For every finite group $G$ there are a finite set of slots, two permutations $X,Y$ of it and lengths $t_g$ such that**

$$D(t)=X^tY^tZ^t,\qquad Z=(XY)^{-1},$$

**returns at the length $t_g$ the permutation belonging to $g$, for all $g\in G$ at once. Different elements give different permutations, and the answers multiply as the elements do.** This answers with yes the question left by [finite tables in one pass](pass_gap.md), whether every finite group has such a table at lengths of our choice.

The lengths can be fixed before the group is known. For a group of order $n$ one may take $0,4,12,36,\ldots,4\cdot3^{n-2}$, with $0$ for the identity and the others in any order. Much shorter lists work too, and there is always one below $4n^2$. The proof gives a finite set of slots but no upper bound on its size. A lower bound and the smallest tables of fourteen groups are [below](#how-many-slots). More explicit tables are in [two quaternion groups](two_quaternions.md) and [groups with cyclic Sylow subgroups](swapped_blocks.md).

A [second reading](every_group_review.md) has checked the theorem for lengths that are multiples of 4. The wider condition on the lengths and the sections on short lists and on slots were added with that reading and have been read once.

## Try it on six slots

Number two rows of three slots $1,2,3$ and $4,5,6$ and put a token on each slot.

* Move $X$ exchanges $2$ and $3$ and sends $4\to5\to6\to4$.
* Move $Y$ sends $1\to4\to2\to5\to3\to6\to1$.

Choose a length $t$. Undo "first $Y$, then $X$" $t$ times, which is the move $Z:\ 1\to6\to2\to5\to1,\ 3\leftrightarrow4$. Then do $Y$ $t$ times and $X$ $t$ times. The upper row ends like this:

| $t$ | 0 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| Upper row | unchanged | $1\leftrightarrow3$ | $2\leftrightarrow3$ | $1\to3\to2\to1$ | $1\to2\to3\to1$ | $1\leftrightarrow2$ |

These are all six orders of three tokens. At the three exchanges $5$ and $6$ change places as well. The run with $t=3$ followed by the run with $t=2$ has the same effect as the run with $t=4$, and so on for all 36 products. This is a table in one pass for the group $S_3$. No table for a group of order 6 has a smaller longest length, because $D(0)=D(1)=1$ and the five other answers need five different lengths from $2$ on.

**The quaternion units on eight slots.** Put tokens on $1,\ldots,8$. Move $X$ turns $3\to4\to5\to3$ and $6\to7\to8\to6$. Move $Y$ sends $1\to3\to4\to2\to6\to7\to1$ and exchanges $5$ and $8$. The move $Z$ is then $1\to7\to2\to4\to1,\ 3\to8\to6\to5\to3$.

| Answer | $1$ | $i$ | $j$ | $k$ | $-1$ | $-i$ | $-j$ | $-k$ |
|---|---|---|---|---|---|---|---|---|
| $t$ | 0 | 2 | 3 | 5 | 6 | 8 | 9 | 11 |

Here $i$ is $1\to6\to2\to3\to1,\ 4\to5\to7\to8\to4$, and $j$ is $1\to7\to2\to4\to1,\ 3\to8\to6\to5\to3$. At $t=6$ every token changes places with its partner in the pairs $1\,2$, $3\,6$, $4\,7$, $5\,8$. That is $-1$, and adding $6$ to any length changes the sign. Every length shows one of the eight units. Fewer than eight slots are impossible, since the quaternion group of order eight cannot move fewer points faithfully.

## The theorem

**Theorem.** Let $G$ be a finite group and give every $g\in G$ an integer $t_g\ge0$, with $t_1=0$. Suppose that no $t_g$ is $3$, and that $1$ and the numbers $t_g$ are different and have different pair sums: among these numbers $a+b=c+d$ happens only for $\{a,b\}=\{c,d\}$. Then there are a finite group $H$, elements $X,Y\in H$ and an injective homomorphism $\varphi:G\to H$ with

$$X^{t_g}Y^{t_g}(XY)^{-t_g}=\varphi(g)\qquad\text{for all }g\in G.$$

To get permutations let $H$ act on itself by multiplication from the left.

Multiples of 4 with different pair sums always qualify, because $1+t$ and $1+1$ are not multiples of 4. This gives $0,4,12,36,\ldots$ above.

The proof defines a group $\Gamma$ by generators and relations so that the equations hold, shows that $\Gamma$ acts on a space made of squares without positive curvature, and then uses a theorem of Agol to pass to a finite quotient that still contains $G$.

## The group

Choose an integer $m$ larger than $3(t_g+1)$ for every $g$. Use three finite groups: the cyclic groups $\langle X\rangle$ and $\langle Z\rangle$ of order $m$, and the direct product $U=\langle Y\rangle\times G$ with $Y$ of order $m$. Let $\Gamma$ be their free product with the relations

$$R_g:\qquad X^{t_g-1}\;Y^{t_g}\;Z^{t_g-1}\;Y^{-1}g^{-1}=1\qquad(g\in G).$$

**These relations say what we want.** For $g=1$ we have $t_1=0$ and $R_1$ reads $X^{-1}Z^{-1}Y^{-1}=1$, so $YZX=1$. Hence $Z=(XY)^{-1}$ and $Y^{-1}=ZX$. Insert this into $R_g$:

$$g=X^{t_g-1}Y^{t_g}Z^{t_g-1}\,ZX=X^{-1}\left(X^{t_g}Y^{t_g}Z^{t_g}\right)X .$$

So $D(t_g)=XgX^{-1}$ in $\Gamma$ and in every quotient of $\Gamma$. If a finite quotient $H$ is injective on $G$, then $\varphi(g)=XgX^{-1}$ proves the theorem. It remains to find such a quotient.

## The squares

Take three kinds of vertices with the groups $\langle X\rangle$, $U$, $\langle Z\rangle$, an edge $f_1$ between the first two and an edge $f_2$ between the last two, both with trivial group. For each $g$ attach one unit square with trivial group. Its boundary runs along $f_1,f_2,f_2,f_1$ and its four corners carry the four factors of $R_g$:

| Corner at | $\langle X\rangle$ | $U$ | $\langle Z\rangle$ | $U$ |
|---|---|---|---|---|
| Element | $X^{t_g-1}$ | $Y^{t_g}$ | $Z^{t_g-1}$ | $Y^{-1}g^{-1}$ |

This is a finite complex of finite groups, and its fundamental group is $\Gamma$. Spelled out, the space it describes has the vertices $\gamma\langle X\rangle,\gamma U,\gamma\langle Z\rangle$, the edges $\gamma f_1,\gamma f_2$ and the squares $\gamma R_g$ for $\gamma\in\Gamma$.

The **link** of a vertex is the graph whose points are the edges at the vertex and whose lines are the corners of squares between them. A space made of unit squares has no positive curvature exactly when every closed walk without backtracking in every link has length at least four.

**Link at $\langle X\rangle$ and at $\langle Z\rangle$.** The points are the residues $k$ modulo $m$, and $R_g$ gives the lines from $k$ to $k+t_g-1$. A closed walk gives a sum of terms $\pm(t_g-1)$ that is $0$ modulo $m$. For at most three terms the sum is smaller than $m$ in size, so it is $0$.

| Closed walk | Equation | Why it is impossible |
|---|---|---|
| one line | $t_a=1$ | $1$ is not a length |
| two lines, same direction | $t_a+t_b=1+1$ | pair sums |
| two lines, opposite directions | $t_a=t_b$ | the same line twice, which is backtracking |
| three lines, same direction | $t_a+t_b+t_c=3$ | $1$ is not a length, so this is $3+0+0$, and $3$ is not used |
| three lines, one against the others | $t_a+t_b=t_c+1$ | pair sums |

All closed walks have length at least four.

**Link at $U$.** The points are $uf_1$ and $uf_2$ for $u\in U$. A square $R_g$ gives two kinds of lines:

* a **turn**, from $uf_1$ to $uY^{t_g}f_2$,
* an **answer**, from $uf_1$ to $ugYf_2$.

The $2n$ factors $Y^{t_g}$ and $gY$ are different elements of $U$: the $t_g$ are different modulo $m$, and $Y^{t_g}=hY$ would need $t_g=1$. So there are no double lines. Every closed walk has even length, hence at least four.

Therefore the complex of groups has no positive curvature. By the theorem that such complexes are developable, [Bridson and Haefliger](https://doi.org/10.1007/978-3-662-12494-9), chapter III.C, Theorem 4.17, the three vertex groups embed in $\Gamma$, and $\Gamma$ acts on a simply connected space $E$ of squares, which is then CAT(0). The stabilizers are finite and there are finitely many squares up to the action, so the action is proper and cocompact. Edges and squares have trivial stabilizers.

## No flat planes

**Claim.** No closed walk of length four in the link at $U$ contains a turn.

Such a walk gives $\sigma_1\sigma_2^{-1}\sigma_3\sigma_4^{-1}=1$, where each $\sigma_i$ is one of the factors $Y^{t_g}$ or $gY$ and neighbors in the cyclic order are different. Compare the exponents of $Y$ modulo $m$. Both sides of each equation below are smaller than $m$, so the congruences are equations.

| Turns in the walk | What the exponents say | Why it is impossible |
|---|---|---|
| four | $t_a+t_c=t_b+t_d$ | then $\{a,c\}=\{b,d\}$, so two neighbors are equal |
| three | $t_a+t_c=t_b+1$ | pair sums, since $1$ is not a length |
| two, adjacent | $t_a=t_b$ | two neighbors are equal |
| two, opposite | $t_a+t_c=1+1$ | pair sums, since $1$ is not a length |
| one | $t_a=1$ | $1$ is not a length |

This proves the claim.

Suppose $E$ contained a flat plane $P$. Where $P$ meets the inside of a square it contains a neighborhood in that square, because a copy of the plane inside a plane is open. It is also closed, so it contains the whole square. Hence $P$ is a union of squares, and since their angles are right angles there are exactly four at each vertex. Every square has a corner that is a turn. At the vertex of that corner the four squares form a closed walk of length four in the link that contains a turn, against the claim. So $E$ contains no flat plane, and by the flat plane theorem, Bridson and Haefliger, chapter III.H, Theorem 1.5, the group $\Gamma$ is hyperbolic.

The [second reading](every_group_review.md#the-two-book-theorems-replaced-by-one-count) derives both facts taken from the book, the embedding of the vertex groups and the hyperbolicity, from one count of angles.

## The finite quotient

[Agol, The virtual Haken conjecture, Theorem 1.1](https://arxiv.org/pdf/1204.2810) says: a hyperbolic group that acts properly and cocompactly on a CAT(0) cube complex has a subgroup $F$ of finite index that acts specially. A space of squares is a cube complex of dimension two, so this applies to $\Gamma$ and $E$.

**The subgroup $F$ has no elements of finite order.** Let $f\in F$ fix a vertex $v$, let $e$ be an edge at $v$ and let $W$ be the wall that crosses $e$. The neighborhood $W\times[0,1]$ has two boundary copies of $W$. Let $W^+$ be the one through $v$. Then $fW^+$ is a boundary copy of the wall $fW$ and passes through $fv=v$. So $W^+$ and $fW^+$ meet, and then a special action has $fW=W$ ([Haglund and Wise, Definitions 9.8 and 9.11](https://www.imo.universite-paris-saclay.fr/~frederic.haglund/special%28corrected%29.pdf)). A wall crosses only one edge at $v$, so $fe=e$. Edges have trivial stabilizers, so $f=1$. Edges and squares are not fixed by any element other than $1$ either. So $F$ acts freely, and a finite subgroup, which always fixes a point of a CAT(0) space, is trivial.

**The group $\Gamma$ is residually finite,** which means that every element other than $1$ stays different from $1$ in some finite quotient. The quotient $E/F$ is a compact special cube complex with fundamental group $F$, so $F$ is isomorphic to a group of integer matrices, by Theorem 1.1 of Haglund and Wise. An integer matrix other than $1$ stays different from $1$ modulo a large number, so $F$ is residually finite. Let $F_0$ be the intersection of the finitely many conjugates of $F$ in $\Gamma$, a normal subgroup of finite index. An element outside $F_0$ survives in $\Gamma/F_0$. For $\gamma\ne1$ in $F_0$ take a normal subgroup of finite index in $F_0$ that does not contain $\gamma$. The intersection of its finitely many conjugates in $\Gamma$ is normal, has finite index and does not contain $\gamma$.

For groups that are not virtually cyclic, Agol's Corollary 1.2 states directly that the group is linear.

So for every $g\ne1$ in $G$ some finite quotient of $\Gamma$ keeps $g$ different from 1. The image of $\Gamma$ in the product of these finitely many quotients is a finite group $H$ into which $G$ embeds. $\square$

## Short lists of lengths

The condition of the theorem says that $0$, $1$ and the other lengths are the marks of a Golomb ruler and that $3$ is not a mark. These lists are short. Up to order 6 a complete search shows that no list has a smaller longest length.

| Order | Lengths |
|---:|---|
| 2 | 0, 4 |
| 3 | 0, 4, 6 |
| 4 | 0, 4, 9, 11 |
| 5 | 0, 4, 10, 12, 17 |
| 6 | 0, 4, 10, 18, 23, 25 |
| 8 | 0, 5, 12, 25, 27, 35, 41, 44 |

**For every order $n\ge2$ there is a list below $4n^2$.** Take a power of two $q$ with $n\le q<2n$ and put $v=q^2+q+1$. By a theorem of Singer there is a set $S$ of $q+1$ residues modulo $v$ in which every residue other than $0$ is the difference of exactly one ordered pair. One pair has difference $1$. Shift $S$ so that this pair is $0,1$. If $3$ is in $S$, replace $S$ by $1-S$. This set also contains $0$ and $1$. It does not contain $3$, since otherwise $-2$ would be in $S$, and $2=3-1=0-(-2)$ would be a difference of two pairs. Write the residues as integers from $0$ to $v-1$. Two pairs with the same sum would give two pairs with the same difference, so all pair sums are different. Leave out $1$ and keep $0$ and any $n-1$ of the others. All are at most $q^2+q<4n^2$.

For large $n$ take a prime $q\ge n$ close to $n$. Then the longest length is $n^2$ up to a factor that tends to $1$. The theorem allows nothing better, because $n+1$ integers from $0$ to $M$ with different pair sums satisfy $n\le\sqrt{M+1}+\sqrt[4]{M+1}$ by [Lindström's bound](https://arxiv.org/pdf/2103.15850).

## How many slots

**Lower bound.** *If a group of order $n$ has a table in one pass on $N$ slots, then $n<g(3N)$. Here $g(M)$ is the largest order of a permutation of $M$ things, which is Landau's function. In particular*

$$3N\ln(3N)>0.9\,(\ln n)^2 .$$

*Proof.* Let $L$ be the least common multiple of the orders of $X$, $Y$ and $XY$. The answers repeat after $L$ lengths and $D(0)=D(1)$, so $n\le L-1$. Let $X$, $Y$ and $XY$ act side by side on three copies of the slots. This is one permutation of $3N$ things and its order is $L$. So $n<L\le g(3N)$. The second statement follows from $\ln g(M)\le1.0532\sqrt{M\ln M}$, a theorem of [Massias](https://arxiv.org/pdf/0803.2160), by squaring. $\square$

So slots are dearer than points. The group of $k$ independent switches moves $2k$ points, but its tables need $N$ slots with $3N\ln(3N)>0.43\,k^2$, which is more than any fixed multiple of $k$ when $k$ is large. For the positions of a Rubik's cube the first statement gives at least 122 slots, while the cube has 48 moving stickers. No upper bound is known here that holds for all groups.

**Smallest tables.** A complete search over all pairs $X,Y$ on at most nine slots found every nonabelian group that is generated by two elements and has a table there. These are the fourteen groups below. The lengths belong to the table with the smallest longest length on that number of slots.

| Group | Order | Least slots | Longest length | $X$ | $Y$ |
|---|---:|---:|---:|---|---|
| $S_3$ | 6 | 5 | 13 | $(3\,4\,5)$ | $(1\,2\,3\,4\,5)$ |
| $D_5$ | 10 | 5 | 48 | $(2\,3\,4\,5)$ | $(1\,2\,4)(3\,5)$ |
| $D_6$ | 12 | 7 | 39 | $(1\,2)(3\,4)(5\,6\,7)$ | $(1\,3\,7\,4\,6\,2\,5)$ |
| $\mathrm{Dic}_3$ | 12 | 7 | 50 | $(3\,4\,5\,6\,7)$ | $(1\,3)(2\,4\,7\,5\,6)$ |
| $D_4$ | 8 | 7 | 74 | $(2\,3)(4\,5\,6\,7)$ | $(1\,2\,4)(3\,5\,6)$ |
| $C_7$ with a turn of order 3 | 21 | 7 | 180 | $(1\,2)(3\,4\,5\,6\,7)$ | $(1\,3\,5\,6\,2\,4)$ |
| $Q_8$ | 8 | 8 | 11 | $(3\,4\,5)(6\,7\,8)$ | $(1\,3\,4\,2\,6\,7)(5\,8)$ |
| $C_2^2$ with a turn of order 4 | 16 | 8 | 56 | $(2\,3)(4\,5\,6\,7\,8)$ | $(1\,4\,7\,5\,8)(2\,3\,6)$ |
| $A_4$ | 12 | 8 | 151 | $(3\,4\,5\,6\,7\,8)$ | $(1\,2\,3\,6\,8\,4\,7)$ |
| $C_5$ with a turn of order 4 | 20 | 8 | 336 | $(2\,3)(4\,5\,6\,7\,8)$ | $(1\,2\,4)(5\,6\,8\,7)$ |
| $C_3\times D_5$ | 30 | 8 | 392 | $(2\,3\,4\,5\,6\,7\,8)$ | $(1\,2\,3\,8)(4\,7)$ |
| $D_7$ | 14 | 9 | 48 | $(3\,4\,5\,6\,7\,8\,9)$ | $(1\,3\,7\,6\,2\,5\,8\,9)$ |
| $D_{10}$ | 20 | 9 | 54 | $(2\,3)(4\,5\,6)(7\,8\,9)$ | $(1\,4)(2\,5\,8\,3\,7\,6)$ |
| $D_9$ | 18 | 9 | 60 | $(3\,4\,5\,6\,7\,8\,9)$ | $(1\,2\,3\,5\,8\,4\,6)$ |

Here $D_k$ has order $2k$, and the lists of lengths are in [the program](../../lab/every_group_review.py). So $S_4$ and the nonabelian groups of order 27 need at least ten slots.

## What the result says and what it does not say

* **One list of lengths serves all groups of order $n$.** Only the controls depend on the group and on the order in which its elements are listed.
* The table can be found by a search that is certain to stop: run through all pairs of permutations of $1,2,3,\ldots$ slots and compare $D(t_g)$ with the multiplication table. The theorem gives no estimate for the time or the number of slots.
* If only some elements are requested, use only their squares together with the one for the identity. The proof does not change.
* For a finite list of groups apply the theorem to their direct product. One pair of controls then returns every element of every group on the list.
* The theorem concerns tables with lengths of our choice. The [challenge with six prescribed lengths](power_barrier.md) asks for the identity at $0,1,3,8,30$ and is not covered, for two reasons. First $3=3+0+0$ produces a closed walk of length three in the first link. Second, the lengths $0,3,8,30$ share one answer, so their answer lines coincide and give closed walks of length two in the link at $U$.

## Reproduce

`python -B lab/test_every_group.py` builds the links for groups of order 2, 3, 4, 6 and 8 at multiples of 4, with a smaller modulus that suffices for them, and checks by listing all short closed walks that none is shorter than four and that none of length four contains a turn. It also checks the word identity $X^{t-1}Y^tZ^{t-1}Y^{-1}=X^{-1}D(t)X$ in the free group and in random permutations, and it confirms that lengths violating the hypothesis are detected. [The program](../../lab/every_group.py) uses the standard library.

`python -B lab/test_every_group_review.py` is an independent check. It builds the links from the four corner words alone, compares the condition on the lengths with the links for every short list, checks all tables above against the definition one move at a time, and checks finite quotients of $\Gamma$ itself in the smallest cases. [That program](../../lab/every_group_review.py) uses the standard library too. The complete search on at most nine slots is [a separate program in C](../../lab/every_group_tables.c). It takes about a minute for nine slots.

The passage to a finite quotient in general rests on the cited theorem and is not checked by a program. There is no Lean proof of the theorem.

## Prior work

The theorems on complexes of groups and on flat planes are in the book of Bridson and Haefliger, and the finite quotient comes from Agol's theorem, which rests on work of Haglund, Wise and others. The statement about flat planes is also the main theorem of [Bridson 1995](https://www.ams.org/journals/proc/1995-123-01/S0002-9939-1995-1273477-8). The [substitution theorem](power_relations.md#the-substitution-theorem) had already produced infinite groups with the required equations, out of triangles and with any list of answers. This note adds the choice of relations $R_g$. They let $Y$ commute with the answer group and cut the pieces into squares, and that is the form to which Agol's theorem applies. Singer's difference sets are from 1938, and the bound on Golomb rulers is due to Erdős, Turán and Lindström. We did not find the statement about one pass in a targeted search.
