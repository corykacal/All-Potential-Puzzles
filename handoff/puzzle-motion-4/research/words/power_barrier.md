# A two-element answer group that defeats every solvable kit

Use the same two moves $X,Y$ throughout. At address $t$ test
$$
D(t)=X^tY^t(XY)^{-t}
$$
for return to identity. There is a six-address challenge with a single failed test of order two.

| Address | 0 | 1 | 3 | 8 | 12 | 30 |
|---|---:|---:|---:|---:|---:|---:|
| Required order | 1 | 1 | 1 | 1 | 2 | 1 |

The fifteen positive differences are distinct. Thus the [substitution theorem](power_relations.md#the-substitution-theorem) realizes this table in a finitely presented group, with a translating solid and nine fixed travel readings. For a small input presentation add $Z=(XY)^{-1}$ as a generator, impose $X^tY^tZ^t=1$ at $3,8,30$, and square that expression at $12$. The theorem ensures that it is nonidentity there.

**No solvable group, finite or infinite, realizes the table.** This holds even if the required failure at 12 is allowed any nonidentity value. The same impossibility holds in any group of projective transformations of a line over a field. A finite search also excludes every rearrangement kit with at most eight slots. Whether *some* larger finite group realizes the table remains open here.

These exclusions concern the displayed power expression. An arbitrary finite-state recognizer, or a test using more scans or different constants, has different constraints. Even for three unary scans the obstruction applies to every program that hits its fixed target at zero and one. Moving all constants to the right by conjugation and cancelling the target at zero leaves $X^tY^tZ^t$. The hit at one forces $Z=(XY)^{-1}$. With freedom to choose the addresses, even [all sixty elements of a nonsolvable group](power_simple.md) can be read on 110 slots.

## Why the three hits force commutation

Let $K=\langle X,Y\rangle$. Write $K'$ for its commutator subgroup and $K''$ for the commutator subgroup of $K'$. We prove
$$
D(3)=D(8)=D(30)=1\quad\Longrightarrow\quad K'=K''.
$$
This makes the derived series stationary after its first step. In a solvable group it must end at the identity, so $X,Y$ commute and every test succeeds.

Work modulo $K''$. The group $A=K'/K''$ is abelian, written additively. Conjugation by $X,Y$ acts on it by commuting automorphisms $x,y$ because their commutator is inner by a member of $A$. Thus $A$ is a module over $R=\mathbb Z[x^{\pm1},y^{\pm1}]$. It is generated as a module by the image $c$ of $[X,Y]=XYX^{-1}Y^{-1}$, since killing this one commutator makes the two-generator group abelian.

Let $h_n$ be the complete homogeneous polynomial of degree $n$ in $1,x,xy$. In the module the exact output at $t\ge2$ is
$$
D(t)=x h_{t-2}c,\qquad
h_n=\sum_{r+s\le n,\ r,s\ge0} x^r(xy)^s.
$$
Indeed $D(j+1)=X^j[X,Y^j]X^{-j}D(j)$, so the increment is $x^j(1+y+\cdots+y^{j-1})c$. Summing from $j=1$ gives the formula. This is the triangular region in the grid description of the [winding invariant](https://arxiv.org/pdf/1904.10072#page=10).

Let $e_1,e_2,e_3$ be the elementary symmetric polynomials in the same three arguments. In the ring modulo $(h_1,h_6,h_{28})$ we have $e_1=h_1=0$ and
$$
\sum_{n\ge0}h_n z^n
=\frac1{1+e_2 z^2-e_3 z^3}.
$$
Thus $0=h_6=e_3^2-e_2^3$. Since $e_3=x^2y$ is a unit, so is $e_2$. But the coefficient of degree 28 now gives
$$
0=h_{28}=\sum_{2i+3j=28}(-1)^i\binom{i+j}{i}e_2^i e_3^j
=e_2^2e_3^8(45-462+495-78+1)=e_2^2e_3^8.
$$
A unit has vanished. Hence the three polynomials generate the unit ideal over the integers. The three hits annihilate $c$ by all three polynomials, so $c=0$ and $A=0$. No restriction on characteristic, finiteness or torsion entered the argument.

## A complete test for metabelian realizations

The calculation gives a general decision procedure for this class. Take any finite list of addresses $t_i\ge2$ and prescribed generators $a_i$ of a finite abelian group $H$. A metabelian group has abelian commutator subgroup, so only abelian answer groups can occur in it. No Sidon condition is needed here.

Put $p_i=xh_{t_i-2}$ and let $L$ be the kernel of $\mathbb Z^r\to H$ sending the $r$ basis vectors to the $a_i$. Generate an ideal $J$ of $R$ by all $\sum_i l_i p_i$ with $l\in L$. A lattice generating set suffices.

**Criterion.** The prescribed elements occur faithfully in a finite metabelian group exactly when the additive map
$$
H\longrightarrow R/J,\qquad a_i\longmapsto p_i+J
$$
is injective. The same test works if the ambient metabelian group may be infinite.

Necessity follows since the module map $f\mapsto fc$ kills $J$. For sufficiency start with the free metabelian group on $X,Y$. Its commutator subgroup is a free $R$-module on $c$, by [Conway–Lagarias as presented by Barmak, Theorem 14](https://arxiv.org/pdf/1904.10072#page=10). One can also see this in the universal abelian cover of the two-loop graph. The cover is the square grid. Its first homology is the abelianization of the free group's commutator subgroup. Boundaries of unit squares give a basis since filling the squares gives the contractible plane. Translations move one square to every other. Now quotient by the normal subgroup $Jc$. The commutator subgroup becomes $R/J$ and the prescribed images are exactly as displayed.

This quotient is finitely generated and metabelian, hence residually finite by [P. Hall](https://doi.org/10.1112/plms/s3-9.4.595). For each nonidentity element of $H$ take a finite quotient retaining it and combine the finitely many maps. Their joint image is a finite metabelian witness. For a terminating search one can dovetail enumeration of finite witnesses with enumeration of ideal membership certificates killing a nonzero element of $H$. Precisely one search will succeed.

**When do hits force commutation in every solvable group?** For hits alone at $t_1,\ldots,t_r$ the exact criterion is $(p_1,\ldots,p_r)=R$. The forward obstruction uses $K'/K''$ as above. Conversely, for a proper ideal the free metabelian quotient just constructed retains $c$, the element corresponding to the class of one. Hall's theorem therefore gives even a finite metabelian counterexample. This decides the commutation question without a bound on derived length. It does not decide the general realization problem in solvable groups when specific nonidentity outputs are required.

## Two-dimensional linear representations

Over any field suppose $X,Y$ are represented by invertible two-by-two matrices, with the three hits imposed even just projectively. Pass to an algebraic closure. If the matrices have a common invariant line they are simultaneously triangular and generate a solvable group. Otherwise $I,X,Y,XY$ are linearly independent. Indeed a dependence would say $P(X)+Q(X)Y=0$ for linear or constant polynomials. The matrix $X$ is nonscalar. An invertible $Q(X)$ forces $Y$ to commute with $X$, and $Q(X)=0$ forces the relation to be trivial. In the remaining case $Q(X)$ has rank one. The image of $P(X)$ lies in that of $Q(X)$, so the polynomials must be proportional since independent ones would span the constant one. Then $Y$ preserves the kernel line of $Q(X)$.

Write $X^3=aX+bI$ and $Y^3=cY+dI$ by Cayley–Hamilton. The hit at three makes their product a scalar multiple of $(XY)^3$, in the span of $I,XY$. Independence forces $ad=bc=0$. If $b=d=0$ then $X,Y,XY$ all square to scalars, so their projective images commute. Otherwise $a=c=0$ and all three cube to scalars. The hit at eight now reduces to the hit at two projectively, again forcing commutation. In particular every two-dimensional linear solution generates a solvable group because its commutator subgroup consists of scalars. The previous obstruction applies.

## What would settle the unrestricted finite case?

For any finite Sidon list $P$ containing zero and one and any finite answer group $H$ generated by the specified marks, form $G(P,H)$ as in the [substitution theorem](power_relations.md). The following are equivalent.

1. A finite group realizes the marked elements faithfully.
2. Some finite quotient of $G(P,H)$ is injective on $H$.
3. $G(P,H)$ has a torsion-free subgroup of finite index.

The first equivalence is the universal property of the presentation. For the next, the kernel in (2) is torsion-free because every finite subgroup is conjugate into $H$. Conversely take the action on the finitely many left cosets of a torsion-free subgroup. Its kernel lies in that subgroup and so misses every nonidentity element of $H$.

There is a version with finite vertex groups. For $m$ large enough that $P$ remains Sidon with distinct entries modulo $m$, add $X^m=Y^m=Z^m=1$. Condition (1) is equivalent to **some** such quotient having a torsion-free subgroup of finite index. In one direction choose $m$ also divisible by the three orders in a witness. Combine the witness with the map to $(\mathbb Z/m)^2$ sending $X,Y$ to the basis vectors, $Z$ to their negative sum and $H$ to zero. This protects all three cyclic vertex groups. The midpoint construction now uses cyclic groups of order $m$ there. Its link proof is unchanged by the modular Sidon assumption. All torsion lies in conjugates of the four vertex groups, so the joint kernel is torsion-free. The coset argument proves the converse. Compare [Essert, Theorem 5.8](https://arxiv.org/pdf/0908.2713#page=25) for cyclic vertex groups and perfect difference sets. Developability alone supplies no finite quotient in this argument.

When $3\notin P$ and the marks at the addresses other than $0$ and $1$ are different and not $1$, a finite quotient always exists, see [every finite group](every_group.md). The six addresses above fail both conditions, and [their group is not hyperbolic](every_group_review.md#why-the-six-prescribed-lengths-stay-out-of-reach).

## Reproduce the eight-slot exclusion

Up to simultaneous relabeling of slots the first move can be chosen by its cycle partition. Enumerate every second move. The successive counts of noncommuting pairs before filtering and after imposing the hits at three, eight and thirty are **843834, 1114, 14, 0**. A smaller kit would extend to eight by adding fixed points.

~~~python
from itertools import permutations
from math import comb

assert sum((-1)**i * comb(i+(28-2*i)//3,i) for i in range(2,15,3)) == 1
P = (0,1,3,8,12,30)
assert len({b-a for a in P for b in P if b>a}) == 15

def partitions(n, k=1):
    if not n:
        yield ()
    for i in range(k,n+1):
        for rest in partitions(n-i,i):
            yield (i,)+rest

def cycles(parts):
    p = []
    for k in parts:
        i = len(p)
        p.extend(range(i+1,i+k))
        p.append(i)
    return bytes(p)

def mul(x,y):
    return y.translate(x + bytes(256-len(x)))

def power(p,n):
    out = bytes(range(len(p)))
    while n:
        if n%2:
            out = mul(out,p)
        p = mul(p,p)
        n //= 2
    return out

n = 8
seen = [0,0,0,0]
for parts in partitions(n):
    x = cycles(parts)
    tests = [(t,power(x,t)) for t in (3,8,30)]
    for perm in permutations(range(n)):
        y = bytes(perm)
        z = mul(x,y)
        if z == mul(y,x):
            continue
        seen[0] += 1
        for k,(t,a) in enumerate(tests,1):
            if mul(a,power(y,t)) != power(z,t):
                break
            seen[k] += 1
print(seen)
assert seen == [843834, 1114, 14, 0]
~~~

The test concerns permutations and an integer coefficient certificate. The general group arguments have no Lean verification or physical trials. No historical priority is claimed.
