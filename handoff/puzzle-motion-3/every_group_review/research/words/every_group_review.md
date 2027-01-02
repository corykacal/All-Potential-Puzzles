> A second written check of the proof, not in Lean. The [index](../../index/theorems.md) gives the current status.

# Review of [every finite group has a table in one pass](every_group.md)

**Verdict: RIGHT AFTER REPAIRS.** The theorem is true as it was stated, for lengths that are multiples of 4, and every step of the proof holds or is repaired below. The repairs are small: one quoted corollary carries a hypothesis that was left out, the passage over elements of finite order needs a paragraph, one sentence on flat planes needs its reason, and one remark about six prescribed lengths gave only half of the obstruction. The status is `reviewed`.

The reading also adds four things to the note. They have been read once, so their status is `written`, and `computed` for the complete search.

* The lengths need not be multiples of 4. Lists below $4n^2$ serve all groups of order $n$, and for large $n$ the best longest length in this theorem is $n^2$ up to a factor that tends to $1$.
* The two theorems quoted from a book can be replaced by one count of angles.
* A table for a group of order $n$ on $N$ slots needs $n<g(3N)$, where $g$ is Landau's function.
* The smallest tables of fourteen nonabelian groups are known. The quaternion units fit on eight slots with lengths up to 11, where the earlier table had 48 slots.

## The statement in my own words

**A table in one pass** for a finite group $G$ consists of a finite set of slots, two permutations $X,Y$ of it and one whole number $t_g\ge0$ for each $g\in G$. A run of length $t$ undoes "first $Y$, then $X$" $t$ times, then does $Y$ $t$ times, then $X$ $t$ times. The result is the permutation $D(t)=X^tY^t(XY)^{-t}$, and the run takes $4t$ moves. The table is correct when $g\mapsto D(t_g)$ is one-to-one and $D(t_g)\,D(t_h)=D(t_{gh})$ for all $g,h$. The moves are the same for all requests, and the one number $t$ is used three times. The lengths may be chosen freely, and lengths that are not on the list may show anything. This is the definition in [finite tables in one pass](pass_gap.md).

**Theorem.** Every finite group has such a table. The lengths can be any different multiples of 4, with $0$ for the identity, whose sums of two are all different. So they can be fixed before the group is known.

What must be shown is the existence of one finite group $H$ with two elements $X,Y$ for which the equations hold and $G$ is not crushed. Letting $H$ act on itself from the left turns this into permutations with the same $t$ on every slot. So the last step needs no synchronization.

## Every step

| Step | Verdict | Own reason |
|---|---|---|
| $R_1$ gives $Z=(XY)^{-1}$, and $R_g$ gives $D(t_g)=XgX^{-1}$ | OK | $R_1$ is $X^{-1}Z^{-1}Y^{-1}=1$, so $YZX=XYZ=1$. Replace $Y^{-1}$ by $ZX$ in $R_g$. Only the relations are used, so this survives in every quotient. The orders of $X,Y,Z$ in the quotient do not matter |
| $\Gamma$ is the fundamental group of the complex | OK | The three vertices and two edges form a tree with trivial edge groups, which gives the free product. Each square adds the product of its corners along its boundary, which is $R_g$ |
| Links at $X$ and $Z$ | OK | Checked by hand and by listing closed walks |
| Link at $U$ | OK | The corner $Y^{-1}g^{-1}$ leads from $uf_2$ to $uY^{-1}g^{-1}f_1$. Read backwards it is the line from $vf_1$ to $vgYf_2$. The $2n$ factors are different, so there are no double lines |
| Vertex groups embed, $E$ is CAT(0) | OK | The book theorem says this. A direct proof is below |
| The action is proper and cocompact | OK | Stabilizers of vertices have order $m$, $mn$, $m$. Edges and squares have trivial stabilizers. There are $n$ squares up to the action |
| No closed walk of length four at $U$ contains a turn | OK | All five rows of the table recomputed, and all cyclic orders and inverses lead to them. Closed walks of length four made of answers alone do exist for every $n\ge2$, and at $X$ there are some too. So the space is not negatively curved vertex by vertex, and the argument has to use turns |
| No flat plane | **REPAIR 2** | True. The note did not say why a plane is a union of whole squares |
| $\Gamma$ is hyperbolic | OK | Flat plane theorem, or the count below |
| Agol's theorem applies, $\Gamma$ is residually finite | **REPAIR 1** | True. The quoted corollary excludes virtually cyclic groups, and a special action is not free by definition |
| A finite quotient that is injective on $G$ | OK | Only the $n-1$ elements of $G$ other than 1 must survive, and the product of $n-1$ quotients does it |
| One list for all groups of order $n$ | OK | The hypothesis mentions only the numbers. Base 3 shows that $0,4,12,36,\dots$ has different pair sums |
| Search that is certain to stop, requests for some elements only, direct products | OK | Each follows from the theorem in one line |
| Remark on the six prescribed lengths | **REPAIR 3** | The conclusion is right. Half of the reason was missing |

## Repairs in full

The [repaired note](every_group.md) contains all of them. The texts are given here so that the changes can be read on their own.

### Repair 1: the finite quotient

Agol's Corollary 1.2 begins "Let G be a non-elementary word-hyperbolic group". The note left out "non-elementary". The case left out is harmless, since finite and virtually cyclic groups are residually finite. There is a second point. Theorem 1.1 gives a subgroup that acts *specially*, and this word does not include that the action is free. The group $\Gamma$ has elements of finite order, so one has to say why the subgroup has none. Replacement for the first paragraph of the section:

> Agol, The virtual Haken conjecture, Theorem 1.1, says: a hyperbolic group that acts properly and cocompactly on a CAT(0) cube complex has a subgroup $F$ of finite index that acts specially. A space of squares is a cube complex of dimension two, so this applies to $\Gamma$ and $E$.
>
> **The subgroup $F$ has no elements of finite order.** Let $f\in F$ fix a vertex $v$, let $e$ be an edge at $v$ and let $W$ be the wall that crosses $e$. The neighborhood $W\times[0,1]$ has two boundary copies of $W$. Let $W^+$ be the one through $v$. Then $fW^+$ is a boundary copy of the wall $fW$ and passes through $fv=v$. So $W^+$ and $fW^+$ meet, and then a special action has $fW=W$ (Haglund and Wise, Definitions 9.8 and 9.11). A wall crosses only one edge at $v$, so $fe=e$. Edges have trivial stabilizers, so $f=1$. Edges and squares are not fixed by any element other than $1$ either. So $F$ acts freely, and a finite subgroup, which always fixes a point of a CAT(0) space, is trivial.
>
> **The group $\Gamma$ is residually finite.** The quotient $E/F$ is a compact special cube complex with fundamental group $F$, so $F$ is isomorphic to a group of integer matrices, by Theorem 1.1 of Haglund and Wise. An integer matrix other than $1$ stays different from $1$ modulo a large number, so $F$ is residually finite. Let $F_0$ be the intersection of the finitely many conjugates of $F$ in $\Gamma$, a normal subgroup of finite index. An element outside $F_0$ survives in $\Gamma/F_0$. For $\gamma\ne1$ in $F_0$ take a normal subgroup of finite index in $F_0$ that does not contain $\gamma$. The intersection of its finitely many conjugates in $\Gamma$ is normal, has finite index and does not contain $\gamma$.

### Repair 2: a flat plane is a union of whole squares

Replacement for "It would be a union of squares with exactly four squares at each vertex":

> Where the plane $P$ meets the inside of a square it contains a neighborhood in that square, because a copy of the plane inside a plane is open. It is also closed, so it contains the whole square. Hence $P$ is a union of squares, and since their angles are right angles there are exactly four at each vertex.

### Repair 3: the six prescribed lengths

Replacement for the last bullet under "What the result says and what it does not say":

> The theorem concerns tables with lengths of our choice. The challenge with six prescribed lengths asks for the identity at $0,1,3,8,30$ and is not covered, for two reasons. First $3=3+0+0$ produces a closed walk of length three in the first link. Second, the lengths $0,3,8,30$ share one answer, so their answer lines coincide and give closed walks of length two in the link at $U$.

Dropping the length $3$ from the challenge would therefore not bring it under the theorem. A deeper reason is in the [section on six lengths](#why-the-six-prescribed-lengths-stay-out-of-reach).

### Repair 4: what was read

The note quoted the book from memory. The numbers III.C.4.17 and III.H.1.5 and the statements are correct, see [the sources](#how-the-sources-were-read).

## Which lengths the proof needs

**Sharper theorem.** Give every $g\in G$ an integer $t_g\ge0$ with $t_1=0$. Suppose that no $t_g$ is $3$ and that the $n+1$ numbers $1$ and $t_g$ are different and have different pair sums. Then the conclusion of the theorem holds.

*Proof.* Take the same group $\Gamma$ with any $m>3(\max t_g+1)$. Then every congruence modulo $m$ that occurs in the links is an equation between integers.

* *Links at $X$ and $Z$.* A closed walk of length at most three says $t_a=1$, or $t_a+t_b=1+1$, or $t_a=t_b$, or $t_a+t_b=t_c+1$, or $t_a+t_b+t_c=3$. The first, second and fourth contradict the hypothesis on pair sums and the third is backtracking. In the fifth no term is $1$, so it is $3+0+0$, which is excluded.
* *Link at $U$.* A double line would need $t_a=1$. A closed walk of length four with a turn says $t_a+t_c=t_b+t_d$, $t_a+t_c=t_b+1$, $t_a=t_b$, $t_a+t_c=1+1$ or $t_a=1$. Each contradicts the hypothesis or makes two neighbors equal.

The rest of the proof is unchanged. $\square$

**For this complex the condition cannot be weakened.** If it fails, one of the equations above has a solution without backtracking, and the corresponding closed walk exists in the link. At $U$ use the answer of the identity wherever an answer is needed. The program compares both sides for every list of two, three and four lengths in a range and finds no exception.

Multiples of 4 with different pair sums satisfy the condition, because $1+t$ and $1+1$ are not multiples of 4. By a complete search the longest length is least in the lists $0,4$ for order 2, $0,4,6$ for order 3, $0,4,9,11$ for order 4, $0,4,10,12,17$ for order 5 and $0,4,10,18,23,25$ for order 6.

**Lists below $4n^2$.** Singer's difference set for a power of two $q$ with $n\le q<2n$ has $q+1$ residues modulo $q^2+q+1$ with every difference once. After a shift it contains $0$ and $1$, after a reflection it does not contain $3$, and leaving out $1$ gives the list. The full argument and the reason why $n^2$ is best for large $n$ are in [the note](every_group.md#short-lists-of-lengths). The program builds the sets for $q$ up to 32 and checks the lists for every order up to 32.

## The two book theorems replaced by one count

This makes the proof independent of the theorems on developability and on flat planes.

**The vertex groups embed.** Suppose an element $u\ne1$ of a vertex group is $1$ in $\Gamma$. Then $u$ is a product of conjugates of the relations in the free product, and this gives a sphere tiled by squares with the corner elements above, such that the corners around each vertex multiply to $1$ with one exception, where they multiply to a conjugate of $u^{\pm1}$. Take as few squares as possible. Then the corners around an ordinary vertex form a closed walk without backtracking in a link, because two neighboring mirror images could be removed. So there are at least four of them. Give every corner the angle $\pi/2$. The total curvature of a sphere is $4\pi$. It is the sum over the vertices of $2\pi$ minus the angles there, since a square with right angles contributes $0$. Ordinary vertices contribute at most $0$ and the exception contributes less than $2\pi$. This is a contradiction. So the vertex groups embed, and $E$ can be written down from cosets as in the note. It is simply connected because $\Gamma$ has no other relations, and it is CAT(0) because closed walks in the links have length at least four.

**The group is hyperbolic.** Give the corner at a turn the angle $\pi/3$ and the other three corners $\pi/2$. The angles of each square now add up to $2\pi-\pi/6$. Consider a disk of squares in $E$ without backtracking, with $A$ squares and boundary length $L\ge1$. The angles around an inner vertex add up to at least $2\pi$: without a turn there are at least four corners of $\pi/2$. With a turn there are at least six corners, because the walk is even and length four is excluded by the claim, and $6\cdot\pi/3=2\pi$. The theorem of Gauss and Bonnet for such disks says

$$2\pi=\sum_{\text{squares}}(\text{angle sum}-2\pi)+\sum_{\text{inner}}(2\pi-\text{angle sum})+\sum_{\text{boundary}}(\cdots)\ \le\ -\frac{\pi}{6}A+\pi L,$$

since a boundary vertex contributes at most $\pi$. Hence

$$A\le 6L-12 .$$

Every closed walk of length $L$ in $E$ is filled by at most $6L-12$ squares. A simply connected complex with a linear bound of this kind is hyperbolic, and $\Gamma$ acts on it properly and cocompactly.

## Small cases

Each table was checked against the definition by following every slot one move at a time. Slots are numbered from 1.

| Group | Slots | $X$ | $Y$ | Lengths |
|---|---:|---|---|---|
| $C_2$ | 4 | $(2\,4\,3)$ | $(1\,2)(3\,4)$ | 0, 4 |
| $C_3$ | 9 | $(3\,6\,9)$ | $(1\,3\,8\,5\,9\,7\,4\,6\,2)$ | 0, 4, 6 |
| $C_3$ | 27 | $s\mapsto a^2s$ on the field with 27 elements, $a^3=a+2$ | $s\mapsto(a^2+a)s+1$ | 0, 4, 12 |
| $S_3$ | 5 | $(3\,4\,5)$ | $(1\,2\,3\,4\,5)$ | 0, 3, 5, 8, 10, 13 |
| $S_3$ | 6 | $(2\,3)(4\,5\,6)$ | $(1\,4\,2\,5\,3\,6)$ | 0, 2, 3, 4, 5, 6 |
| $Q_8$ | 8 | $(3\,4\,5)(6\,7\,8)$ | $(1\,3\,4\,2\,6\,7)(5\,8)$ | 0, 2, 3, 5, 6, 8, 9, 11 |
| $Q_8$ | 48 | [from the earlier note](pass_gap.md#small-certificates) | | 0, 32, 43, 74, 84, 116, 127, 158 |

* **These hosts come from $\Gamma$ itself:** the first two rows, and a host on nine slots for the three elements $1,a,b$ of $S_3$ at the lengths $0,4,6$, where $a,b$ are two exchanges and $X,Y$ generate all even permutations of nine slots. In each the answers stay different while $Y$ commutes with $G$ and every relation $R_g$ holds, so the passage to a finite quotient can be seen at work.
* In the group for $C_2$ with $m=12$ the actions on at most nine slots together already show $X,Y,Z$ with their full order 12 and all 24 elements of $U$ different. So nothing collapses there.
* The tables for $S_3$ and $Q_8$ use other lengths than the theorem. They illustrate the definition and are not quotients of $\Gamma$.
* A complete search on at most nine slots gives the least number of slots for [fourteen nonabelian groups](every_group.md#how-many-slots). The fourteen tables found were checked again against the definition by a second program. That nothing smaller exists rests on the search alone.
* The links were checked for $C_2,C_3,C_4,C_2^2,C_5,C_6,S_3,D_4,Q_8$.

No explicit table is known here for a nonabelian group at the lengths of the theorem. The theorem says that it exists.

## Why the six prescribed lengths stay out of reach

The [challenge](power_barrier.md) asks for the answer $1$ at the five lengths $0,1,3,8,30$. **Four different lengths with the same answer force a flat plane, so the group of the challenge contains two independent commuting elements of infinite order and is not hyperbolic.** Agol's theorem cannot be applied to it, whatever complex is chosen.

*Proof.* Use the triangles of the [substitution theorem](power_relations.md#a-midpoint-carrying-the-group), with corners $X,Y,Z$, turns $X^t,Y^t,Z^t$ and the answer at the middle of the side from $Z$ to $X$. Let $p,q,r,s$ be the four lengths. Color the points $(i,j)$ of the triangular lattice with $X,Y,Z$ by $i-j$ modulo 3. Let $\ell(i,j)$ depend on $i,j$ modulo 2 and take the four values. Give the triangle on $(i,j),(i+1,j),(i,j+1)$ the length $\ell(i,j)$ and the triangle on $(i+1,j),(i,j+1),(i+1,j+1)$ the length $\ell(i+1,j+1)$. Then triangles on a common side have different lengths, and triangles that lie opposite each other at a point have the same length. Around a point the turns are $t_1-t_2+t_3-t_1+t_2-t_3=0$, so the six triangles close up with angle $6\cdot\pi/3=2\pi$. At the middle of a side from $Z$ to $X$ two different triangles with the same answer close up with angle $2\cdot\pi$. So the pattern maps to the space of the substitution theorem and bends nowhere, which makes it a flat plane. It is unchanged by the translations $(i,j)$ with $i,j$ even and $i-j$ divisible by 3. Edges have trivial stabilizers, so each of these translations is carried out by one element of the group. They form a copy of $\mathbb Z^2$. $\square$

With $\ell=0,1,3,8$ at $(0,0),(1,0),(0,1),(1,1)$ the translations $(-4,2)$ and $(2,2)$ are the elements $X^3Y^{-7}X^{-3}Y^7$ and $Y^{-8}X^2Y^8X^{-2}$. They must commute in every group in which the lengths $3$ and $8$ return the identity. This was confirmed for all such pairs $X,Y$ on eight slots and in the two simple groups $\mathrm{PSL}_3(3)$ and $\mathrm{PSL}_3(4)$. In each of these small hosts one of the two elements happens to be $1$, so the independence rests on the proof. The plane is also there if $X,Y,Z$ are given a large finite order. To use hyperbolic groups for the challenge one would first have to add relations that remove these planes.

## How the sources were read

| Source | Seen | Exact content used |
|---|---|---|
| [Agol, The virtual Haken conjecture](https://arxiv.org/pdf/1204.2810) | Theorem 1.1 and Corollary 1.2 in the paper | 1.1: a word-hyperbolic group acting properly and cocompactly on a CAT(0) cube complex has a finite index subgroup acting specially. Elements of finite order are allowed. 1.2: a *non-elementary* such group is linear and large and its quasi-convex subgroups are separable |
| [Haglund and Wise, Special cube complexes](https://www.imo.universite-paris-saclay.fr/~frederic.haglund/special%28corrected%29.pdf) | Theorem 1.1, Definitions 9.8 and 9.11, Lemma 9.16 in the paper | The fundamental group of a compact special complex is a group of integer matrices. Special actions are defined by walls, not by freeness. Lemma 9.16 gives a subgroup of finite index that acts freely, a second way to close Repair 1 |
| Bridson and Haefliger, III.C.4.17 | Not in the book itself. Quoted word for word as Theorem 1.10 in [Essert](https://arxiv.org/pdf/0908.2713) | A non-positively curved complex of groups is developable |
| Bridson and Haefliger, III.H.1.5 | Not in the book itself. Quoted with its number as Theorem 2.2.15 in [this paper](https://arxiv.org/pdf/2505.07873) | A proper CAT(0) space with a cocompact group of isometries is hyperbolic exactly when it contains no flat plane |
| [Bridson, On the existence of flat planes](https://www.ams.org/journals/proc/1995-123-01/S0002-9939-1995-1273477-8) | Abstract only | The same flat plane theorem with a proof |

The two book theorems are also replaced by the count above, so nothing depends on the secondary quotations.

## What stays unproved

* There is no upper bound on the number of slots. Agol's theorem gives none, and the lower bound $n<g(3N)$ may be far from the truth.
* The proof rests on the theorems of Agol and of Haglund and Wise, which were quoted and not checked. There is no Lean proof.
* The condition on the lengths is exact for this complex. Other tables exist at other lengths, such as $0,2,3,4,5,6$ for $S_3$, so it is not a necessary condition for tables.
* The challenge with six prescribed lengths remains open.

## What it means for a puzzle reader

Take any finite group, for example the 24 rotations of a cube or the 43,252,003,274,489,856,000 positions of a Rubik's cube. Then there is a paper puzzle with finitely many numbered seats, one token on each, and two fixed shuffles $X$ and $Y$, each drawn as one arrow per seat. The player chooses a single number $t$. Undo "$Y$ then $X$" $t$ times, do $Y$ $t$ times, do $X$ $t$ times, and look at the seats. Every element of the group has its own number, and at that number the seats show exactly this element. Doing the run for one element and then the run for another shows their product. Nothing else is set and the arrows never change. The numbers can be printed on the box before anyone says which group of that size is inside. Two of these puzzles fit on a card. Six seats and the numbers $0,2,3,4,5,6$ give all six orders of three tokens. Eight seats and the numbers $0,2,3,5,6,8,9,11$ give the quaternion units $1,i,j,k,-1,-i,-j,-k$ in this order, so that adding $6$ changes the sign. For large groups the theorem promises the puzzle but does not say how many seats it has. The Rubik's cube group needs at least 122.

## Reproduce

`python -B lab/test_every_group_review.py` runs in about two seconds and uses only the standard library. [The program](../../lab/every_group_review.py) builds the links from the four corner words, finds the shortest closed walk through each kind of corner, compares the links with the condition on the lengths for every short list, and checks all tables and finite quotients above. The complete search on at most nine slots is [a program in C](../../lab/every_group_tables.c) that takes about a minute for nine slots. The tests of the note, `python -B lab/test_every_group.py`, pass as well.
