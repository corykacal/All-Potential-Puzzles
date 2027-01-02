# Every finite group has a table in one pass

**For every finite group $G$ there are a finite set of slots, two permutations $X,Y$ of it and lengths $t_g$ such that**

$$D(t)=X^tY^tZ^t,\qquad Z=(XY)^{-1},$$

**returns at the length $t_g$ the permutation belonging to $g$, for all $g\in G$ at once. Different elements give different permutations, and the answers multiply as the elements do.** This would answer with yes the question left by [finite tables in one pass](pass_gap.md), whether every finite group has such a table at lengths of our choice. The proof below is complete and awaits a second reading.

The lengths can be fixed before the group is known. For a group of order $n$ one may take $0,4,12,36,\ldots,4\cdot3^{n-2}$, with $0$ for the identity and the others in any order. The proof gives a finite set of slots but no bound on its size. Explicit tables for small groups are in [two quaternion groups](two_quaternions.md) and [groups with cyclic Sylow subgroups](swapped_blocks.md).

**Theorem.** Let $G$ be a finite group and let $t_g\ge0$ be different multiples of 4, with $t_1=0$, such that $t_a+t_b=t_c+t_d$ happens only for $\{a,b\}=\{c,d\}$. Then there are a finite group $H$, elements $X,Y\in H$ and an injective homomorphism $\varphi:G\to H$ with

$$X^{t_g}Y^{t_g}(XY)^{-t_g}=\varphi(g)\qquad\text{for all }g\in G.$$

To get permutations let $H$ act on itself by multiplication from the left.

The proof defines a group $\Gamma$ by generators and relations so that the equations hold, shows that $\Gamma$ acts on a space made of squares without positive curvature, and then uses a theorem of Agol to pass to a finite quotient that still contains $G$.

## The group

Choose a multiple $m$ of 4 larger than twice every $t_g$. Use three finite groups: the cyclic groups $\langle X\rangle$ and $\langle Z\rangle$ of order $m$, and the direct product $U=\langle Y\rangle\times G$ with $Y$ of order $m$. Let $\Gamma$ be their free product with the relations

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

**Link at $\langle X\rangle$ and at $\langle Z\rangle$.** The points are the residues $k$ modulo $m$, and $R_g$ gives the lines from $k$ to $k+t_g-1$. All steps $t_g-1$ are $-1$ modulo 4. In a closed walk the number of steps taken forwards minus the number taken backwards is therefore divisible by 4. So there is no closed walk of length one or three, and in one of length two a line is followed forwards and another one backwards. Both then have the same step, and since the $t_g$ are different modulo $m$ they are the same line, which is backtracking. All closed walks have length at least four.

**Link at $U$.** The points are $uf_1$ and $uf_2$ for $u\in U$. A square $R_g$ gives two kinds of lines:

* a **turn**, from $uf_1$ to $uY^{t_g}f_2$,
* an **answer**, from $uf_1$ to $ugYf_2$.

The $2n$ factors $Y^{t_g}$ and $gY$ are different elements of $U$: the $t_g$ are different modulo $m$, and $Y^{t_g}=hY$ would need $t_g\equiv1$. So there are no double lines. Every closed walk has even length, hence at least four.

Therefore the complex of groups has no positive curvature. By the theorem that such complexes are developable, [Bridson and Haefliger](https://doi.org/10.1007/978-3-662-12494-9), chapter III.C, Theorem 4.17, the three vertex groups embed in $\Gamma$, and $\Gamma$ acts on a simply connected space $E$ of squares, which is then CAT(0). The stabilizers are finite and there are finitely many squares up to the action, so the action is proper and cocompact.

## No flat planes

**Claim.** No closed walk of length four in the link at $U$ contains a turn.

Such a walk gives $\sigma_1\sigma_2^{-1}\sigma_3\sigma_4^{-1}=1$, where each $\sigma_i$ is one of the factors $Y^{t_g}$ or $gY$ and neighbors in the cyclic order are different. Compare the exponents of $Y$ modulo $m$ and the parts in $G$.

| Turns in the walk | What the exponents say | Why it is impossible |
|---|---|---|
| four | $t_a-t_b+t_c-t_d=0$ | then $\{a,c\}=\{b,d\}$, so two neighbors are equal |
| three | $t_a-t_b+t_c-1=0$ | the left side is $-1$ modulo 4 |
| two, adjacent | $t_a-t_b=0$ | two neighbors are equal |
| two, opposite | $t_a+t_c-2=0$ | the left side is 2 modulo 4 |
| one | $t_a-1=0$ | the left side is $-1$ modulo 4 |

In the first row both sums lie between $0$ and $m$, so the congruence is an equation and the hypothesis on the $t_g$ applies. This proves the claim.

Suppose $E$ contained a flat plane. It would be a union of squares with exactly four squares at each vertex. Every square has a corner that is a turn. At the vertex of that corner the four squares form a closed walk of length four in the link that contains a turn, against the claim. So $E$ contains no flat plane, and by the flat plane theorem, Bridson and Haefliger, chapter III.H, Theorem 1.5, the group $\Gamma$ is hyperbolic.

## The finite quotient

[Agol, The virtual Haken conjecture, Theorem 1.1 and Corollary 1.2](https://arxiv.org/pdf/1204.2810), proves that a hyperbolic group acting properly and cocompactly on a CAT(0) cube complex has a subgroup of finite index that acts specially, and that the whole group is linear. A space of squares is a cube complex of dimension two, so $\Gamma$ is a group of matrices over a field. It is finitely generated, and by Malcev's theorem finitely generated linear groups are residually finite: every element other than 1 stays different from 1 in some finite quotient.

So for every $g\ne1$ in $G$ some finite quotient of $\Gamma$ keeps $g$ different from 1. The image of $\Gamma$ in the product of these finitely many quotients is a finite group $H$ into which $G$ embeds. $\square$

## What the result says and what it does not say

* **One list of lengths serves all groups of order $n$.** Only the controls depend on the group and on the order in which its elements are listed.
* The table can be found by a search that is certain to stop: run through all pairs of permutations of $1,2,3,\ldots$ slots and compare $D(t_g)$ with the multiplication table. The theorem gives no estimate for the time or the number of slots.
* If only some elements are requested, use only their squares together with the one for the identity. The proof does not change.
* For a finite list of groups apply the theorem to their direct product. One pair of controls then returns every element of every group on the list.
* The theorem concerns tables with lengths of our choice. The [challenge with six prescribed lengths](power_barrier.md) asks for the identity at $0,1,3,8,30$ and is not covered, because $3=3+0+0$ produces a closed walk of length three in the first link.

## Reproduce

`python -B lab/test_every_group.py` builds the links for groups of order 2, 3, 4, 6 and 8 and checks by listing all short closed walks that none is shorter than four and that none of length four contains a turn. It also checks the word identity $X^{t-1}Y^tZ^{t-1}Y^{-1}=X^{-1}D(t)X$ in the free group and in random permutations, and it confirms that lengths violating the hypothesis are detected. [The program](../../lab/every_group.py) uses the standard library. The passage to a finite quotient rests on the cited theorem and is not checked by a program. There is no Lean proof of the theorem.

## Prior work

The theorems on complexes of groups and on flat planes are in the book of Bridson and Haefliger, and the finite quotient comes from Agol's theorem, which rests on work of Haglund, Wise and others. We read the statements in Agol's paper and quote the book from memory. The [substitution theorem](power_relations.md#the-substitution-theorem) had already produced infinite groups with the required equations, out of triangles and with any list of answers. This note adds the choice of relations $R_g$. They let $Y$ commute with the answer group and cut the pieces into squares, and that is the form to which Agol's theorem applies. We did not find the statement about one pass in a targeted search.
