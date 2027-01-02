# Groups with cyclic Sylow subgroups fit one short pass

**Let $G$ be a finite group whose Sylow subgroups are all cyclic, for example any group whose order has no repeated prime factor. Two fixed permutations $X,Y$ return every element of $G$ in one pass, at the lengths $t=0,2,4,\ldots,2|G|-2$, each element once:**

$$D(t)=X^tY^tZ^t,\qquad Z=(XY)^{-1}.$$

The answers form a faithful copy of $G$, products included, which is the definition used in [finite tables in one pass](pass_gap.md). The groups of order 20 and 21 with a turn of order four and three are new compared with the rotation groups treated there.

## Try it by hand

Take two rows of seven places, numbered 0 to 6 in each row, and count modulo 7.

* $X$: every token changes row and moves from $p$ to $p+1$.
* $Y$: a token at $p$ in row 1 goes to $4p-1$ in row 2. A token at $p$ in row 2 goes to $2p-2$ in row 1.

Doing $Y$ and then $X$ keeps every token in its row, and $p$ in row 1 goes to $4p$. Two moves $X$ add 2, and two moves $Y$ add $-4$ in row 1. So for even $t$ row 1 shows

$$D(t):\ p\longmapsto 2^t p-t.$$

The factor $2^t$ depends on $t$ modulo 3 and the shift on $t$ modulo 7. The 21 lengths $0,2,\ldots,40$ therefore give all 21 maps $p\mapsto cp+d$ with $c\in\{1,2,4\}$, each once. They form the nonabelian group of order 21. Order 21 also fits on [seven slots](every_group.md#how-many-slots), with lengths up to 180.

## The general table

By a classical theorem of Hölder, Burnside and Zassenhaus such a group has the form

$$G=\langle a,b\mid a^m=b^n=1,\ bab^{-1}=a^r\rangle,\qquad |G|=mn,\quad \gcd(m,n(r-1))=1,\quad r^n\equiv1\pmod m.$$

It is Theorem 9.4.3 in M. Hall, The Theory of Groups. Here $m$ is odd, since for even $m$ both $r$ and $r-1$ would be odd.

**The ring.** If $r$ has a square root $\kappa$ modulo $m$, let $R=\mathbb Z/m$. Otherwise let $R$ consist of the $m^2$ expressions $u+v\kappa$ with $u,v\in\mathbb Z/m$ and $\kappa^2=r$. In both cases $\kappa$ is invertible because $r$ is, and $1-\kappa$ is invertible because $(1-\kappa)(1+\kappa)=1-r$ is. Put $c=(1-\kappa)^{-1}$.

**Two rows of $R$.** The slots are two copies of $R$, called row 1 and row 2. Both controls exchange the rows.

$$X:\ p\mapsto p+c\ \text{ in both directions},\qquad
Y:\ \begin{cases}p\mapsto \kappa^{-1}p-c&\text{from row 1 to row 2},\\ p\mapsto\kappa(p-c)&\text{from row 2 to row 1}.\end{cases}$$

| | Row 1 | Row 2 |
|---|---|---|
| $X^2$ | $p+2c$ | $p+2c$ |
| $Y^2$ | $p-2\kappa c$ | $p-2c$ |
| $XY$, $Y$ first | $\kappa^{-1}p$ | $c+\kappa(p-c)$ |

Let $t=2j$. In row 1 the product $X^tY^t$ adds $2j(1-\kappa)c=2j$, and in row 2 it adds zero. Hence

$$D(2j):\quad p\mapsto r^jp+2j\ \text{ in row 1},\qquad p\mapsto c+r^{-j}(p-c)\ \text{ in row 2}.$$

**Two turning rows.** If $r$ has order less than $n$ modulo $m$, add rows 3 and 4 with $n$ slots each, counted modulo $n$. Both controls exchange them. $X$ adds 1 on the way from row 3 to row 4 and nothing on the way back, and $Y$ adds nothing. Then $X^2$ adds 1, $Y^2$ is the identity, and $XY$ is the identity on row 3 and adds 1 on row 4. So $D(2j)$ adds $j$ on row 3 and $-j$ on row 4.

**The answers.** Let $a^ub^v$ act by

$$p\mapsto r^vp+u,\qquad p\mapsto c+r^{-v}(p-c),\qquad p\mapsto p+v,\qquad p\mapsto p-v$$

on rows 1, 2, 3 and 4. In row 1 conjugation by $b$ turns $p+1$ into $p+r$, and in the other rows $a$ acts trivially while the action of $b$ has order dividing $n$. So this is an action of $G$. It is faithful, because row 1 shows $u$ at $p=0$ and $r^v$ at the other points, and rows 3 and 4 show $v$ whenever $r^v$ does not determine it. By the formulas above

$$D(2j)=a^{2j}b^j .$$

Since $m$ is odd and prime to $n$, the pair ($2j$ modulo $m$, $j$ modulo $n$) runs through all pairs exactly once for $0\le j<mn$. Thus every element occurs at exactly one even length below $2|G|$. This proves the theorem.

The number of slots is $2|R|$, which is $2m$ or $2m^2$, plus $2n$ if the turning rows are needed.

| Group | $m,r,n$ | Slots | Longest length |
|---|---|---:|---:|
| order 20, turn of order four | 5, 2, 4 | 50 | 38 |
| order 21 | 7, 2, 3 | 14 | 40 |
| order 24, $C_3$ with $C_8$ | 3, 2, 8 | 34 | 46 |
| order 42, turn of order six | 7, 3, 6 | 98 | 82 |
| order 55 | 11, 3, 5 | 22 | 108 |

## Reproduce

`python -B lab/swapped_blocks.py 7 2 3` prints the two permutations for $m=7$, $r=2$, $n=3$. `python -B lab/test_swapped_blocks.py` computes the answers of fourteen tables by repeated multiplication, checks the relations of $G$, counts the elements and compares every answer with its normal form. The programs are [the constructor](../../lab/swapped_blocks.py) and [its test](../../lab/test_swapped_blocks.py).

## Limits

* All $|G|$ even lengths are used, so the shift and the turn follow one clock. Two such tables side by side are not independent if their orders share an odd prime. The direct product of two groups of order 21 is not covered.
* We do not claim that the number of slots or the lengths are least.
* [Every finite group has some table in one pass](every_group.md), but the general proof gives no slots to write down and much longer lengths. The turning rows also serve as the clock in [the tables of order 16](two_quaternions.md#merging-the-sign-with-a-clock).

## Prior work

The structure theorem is classical. A recent paper that works with such groups is [Generation of finite groups with cyclic Sylow subgroups](https://arxiv.org/abs/2005.02569), which we have only seen in search results. We did not find a theorem on tables in one pass in a targeted search.
