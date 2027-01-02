# One run for all abelian tables and products of rotation groups

At a chosen length $t$ read the entire permutation

$$D(t)=X^tY^tZ^t,\qquad Z=(XY)^{-1}.$$

Use the same controls for every request. Apply the rightmost factor first, count $4t$ moves with inverses, and reset by undoing them. The answers must represent the requested group faithfully, including their products. We choose lengths freely and allow other answers in between. Any repeated requests can use later periods.

**Every finite abelian group works. So do arbitrary finite products of dihedral groups, $A_4,S_4,A_5$, and their subgroups, even with one extra binary rotation group such as the quaternion group $Q_8$.** All hosts are finite. This extends the [single $A_5$ certificate](power_simple.md) to a class with arbitrarily many nonabelian simple factors. The issue in taking products is synchronization. The periods in that construction are always even and divisible by three.

There is an exact boundary for the following family. In each coordinate take a prime $p\ge5$ and the controls of [the projective construction](power_simple.md#how-to-find-all-the-addresses). Use either their action on lines or their linear action on nonzero vectors, combining coordinates on disjoint slot sets. The same $t$ drives all slots.

* With lines alone the possible groups are exactly the subgroups of finite products of cyclic, dihedral, $A_4,S_4,A_5$ groups.
* With both options one may additionally include **one** binary factor, the double cover of a dihedral group, $A_4,S_4$ or $A_5$ specified below. This list is exact even with arbitrarily many vector coordinates.

In particular $Q_8$ works on 48 slots, but $Q_8\times Q_8$ is impossible in this family. Controls of smaller order do read it, see [two quaternion groups](two_quaternions.md). With arbitrary controls [every finite group has a table](every_group.md), and $Q_8$ alone needs only [eight slots](every_group.md#try-it-on-six-slots). The [six prescribed lengths](power_barrier.md) present a separate question, which remains open here. No claim about other controls or historical priority follows.

## One coordinate

Write $n=(p-1)/2$, $m=(p+1)/2$, $T=npm$. Choose traces $x,z$ of generators of the split and nonsplit determinant-one tori. Their eigenvalues have orders $p-1$ and $p+1$. Use

$$Z=\begin{pmatrix}0&-1\\1&z\end{pmatrix},\qquad
Y=\begin{pmatrix}1&x-z\\0&1\end{pmatrix},\qquad X=(YZ)^{-1}.$$

This normalization also covers traces giving the full **projective** orders $n,m$. If one eigenvalue order is half the desired one, negate both traces. This corrects the odd half-order and preserves the other full order, divisible by four. It conjugates the controls by $\operatorname{diag}(-1,1)$ up to signs on $X,Z$, which cancel in every answer.

Projectively their orders in the order $X,Y,Z$ are $n,p,m$, pairwise coprime. With $v=(1,0)^t$, a projective target $g$ occurs at exponents $(a,b,c)$ for some $b$ exactly when $g Z^{-c}v=\pm X^a v$. Indeed $Y$ generates the stabilizer of $v$ up to sign in $\mathrm{PSL}_2(p)$. The three exponents combine into one address modulo $T$.

Use the two eigenvectors of $X$ as coordinates, scaling them so $v=(1,1)^t$. Both entries can be made nonzero since $Xv$ is off its line. The norm forms preserved by $X,Z$, respectively, normalized to one at $v$, are

$$Q_X(u,w)=uw,\qquad Q(u,w)=Au^2+Buw+Cw^2,\quad d=B^2-4AC\ \text{nonsquare}.$$

For instance take $Q(s)=\det(s,Zs)/\det(v,Zv)$. The orbit of $v$ under $Z$ up to sign is the entire conic $Q=1$ up to sign, by the norm-one group of $\mathbb F_{p^2}$. Similarly the $X$ orbit fills $uw=1$. Thus $g$ occurs exactly when

$$Q(g^{-1}(s,s^{-1})^t)=1\quad\text{for some }s\in\mathbb F_p^\times.$$

Each target has at most two addresses modulo $T$. The difference of the two forms has at most two zero directions and each determines the matched vectors up to sign and all three exponents uniquely. In particular the identity occurs exactly at $0,1$ modulo $T$.

## A simultaneous choice of conjugate

**Lemma.** Fix positive integers $M,k$. For all sufficiently large primes $p\equiv1\bmod 2M$, any set of at most $k$ projective targets has a simultaneous conjugate by $\mathrm{PGL}_2(p)$ all of whose members occur at multiples of $M$. More generally, in place of residue zero one may prescribe individual residues for the distinct nonidentity members, one choice $e_j$ modulo $M$.

Discard the identity, which can use zero. Write the remaining distinct projective matrices as $h_j$, choosing determinant-one representatives. Let $G$ vary over $\mathrm{PGL}_2$ and $g_j=Gh_jG^{-1}$. Write

$$Q(g_j^{-1}(u,w)^t)=A_j u^2+B_j uw+C_j w^2.$$

With $U=s^2$ the equation to be solved becomes

$$A_j U^2+(B_j-1)U+C_j=0,\qquad
\Delta_j=d+1-2B_j.$$

Here $\Delta_j$ is its discriminant. If $\lambda$ is the first eigenvalue of $X$, we want one root $U_j$ of the form $\lambda^{2e_j}r_j^{2M}$ with $r_j\ne0$. Indeed this places $a$ in the desired residue class since $\lambda$ generates $\mathbb F_p^\times$. Also $M\mid n$, so combining $a,b,c$ keeps that residue.

We prove the equations have a geometrically irreducible family of solutions defined over $\mathbb F_p$, of bounded complexity for fixed $k,M$. The next two steps address possible dependencies between targets.

### Square roots of the discriminants

Work in the rational function field of $G$. On a dense chart write

$$G=\begin{pmatrix}1&0\\t&1\end{pmatrix}
\begin{pmatrix}1&r\\0&u\end{pmatrix},\qquad u\ne0.$$

Conjugate $h_j^{-1}$ by the second matrix to obtain entries $a,b,c,f$ in row order. Its upper right entry $b$ is generically nonzero since $h_j$ is nonscalar. Conjugation by the first gives

$$\begin{pmatrix}a-bt&b\\c+(a-f)t-bt^2&f+bt\end{pmatrix}.$$

Consequently $\Delta_j$ is cubic in $t$ with leading coefficient $4Cb^2$. In particular each is nonsquare even over the algebraic closure of the **constant** field. Also any product of distinct $\Delta_j$ that becomes a square there is already a square over $\mathbb F_p(r,u,t)$. Its degree in $t$ must be even, hence its leading coefficient is a square over $\mathbb F_p(r,u)$. The square root with a specified rational leading coefficient is unique and therefore fixed by Frobenius on the constants.

Choose a basis of size $b_0$ from the $\Delta_j$ for their square classes after extending constants. Adjoin square roots of just this basis. They give a field of degree $2^{b_0}$ even after extending constants. Indeed by induction the independent sign changes at each stage have the square-root monomials as distinct simultaneous eigenvectors. Any nonzero element squaring into the base is a base scalar times one such monomial, so the next independent square class still requires a quadratic extension. The product argument supplies every other square root over this same field without extending constants. Fix one choice for each and set

$$U_j=(1-B_j+\sqrt{\Delta_j})/(2A_j).$$

### A separate simple zero for each chosen root

Extend constants algebraically. We show that one can adjoin the roots $r_j$ successively, each of degree $2M$, in any order.

Write $P,Q',R,S$ for the pullbacks by $G^{-1}$ of the two zero lines of $Q$ followed by the lines of $(0,1)^t,(1,0)^t$. These four lines are distinct. The first three points are free distinct parameters for $G$ because three correspondences determine a projectivity. The fourth is determined by their fixed cross ratio. In particular

$$C_j=0\iff R=h_jP\text{ or }R=h_jQ',\qquad
A_j=0\iff S=h_jP\text{ or }S=h_jQ'.$$

Fix $i$ and restrict to the divisor $R=h_iP$, with $P$ generic. Then $C_i$ has a simple zero, since the two distinct linear factors of $Q$ vanish on separate lines and $R$ is a free coordinate transverse to this divisor. More explicitly the first factor vanishes to first order in $R-h_iP$ in a local affine chart, while the second is generically nonzero.

For clarity, change coordinates on the source projective line over the field of $P$ so $P=\infty$, $R=0$. Write $Q'=w$, hence $S=\kappa w$ with fixed $\kappa\ne0,1$. The maps $h_j$ in these coordinates are independent of $w$. No $h_j$ fixes $P$ or $R$ since both are generic points in the original coordinates. Only $h_i$ sends $P$ to $R$. Thus generically all $C_j$ for $j\ne i$ are nonzero, and so are all $A_j$. In particular $h_jw=\kappa w$ cannot hold identically since that would fix $P$.

All $\Delta_j$ are generically nonzero on this divisor too. When $C_j=0$ we have $B_j^2=d\ne1$, hence $\Delta_j=(B_j-1)^2\ne0$. This handles $i$ directly. For each other $j$ specialize $w=h_j^{-1}R$, a finite nonzero point in the changed coordinates. The four points remain distinct and $C_j=0$, proving the claim.

Take Laurent series in a local parameter transverse to the divisor with algebraically closed residue field, for example in $R-h_iP$ with $P,Q'$ generic in the original affine chart. All discriminants are units. Their square roots exist in the series field, by choosing a constant root and solving coefficients successively. Since $\Delta_i$ is nonsquare in the original geometric function field, we can embed the multiquadratic field with either choice for its square root, extending that embedding through the other square roots. Choose the sign making $U_i$ vanish. The other root of its quadratic is a unit, so $U_i$ has order exactly one by the product $C_i/A_i$. Both roots for every other index are units.

Any previously adjoined $r_j$ for $j\ne i$ can likewise be embedded in this series field, since roots of units of degree $2M$ exist there and $p\nmid 2M$. Now $V^{2M}-\lambda^{-2e_i}U_i$ is Eisenstein in the series parameter. Its irreducibility there proves the required degree at step $i$.

### From functions to finite slots

Restrict to the open chart where denominators, $A_j,C_j$ and discriminants are nonzero. Use the equations for the basis square roots and then for the $r_j$. Each equation is monic, giving a finite free algebra over the chart. Its generic fiber remains a field over algebraically closed constants by the two steps above. Freeness injects the algebra into the generic fiber. Thus this three-dimensional family is geometrically integral.

All equation counts and degrees are bounded in terms of $k,M$ alone. For the dependent square roots this follows by reducing the bounded-degree products to lowest terms and taking polynomial square roots of numerator and denominator up to constants. Nonzero conditions can use inverse variables. The coefficients therefore range in finitely many finite-type parameter families. By [Lang and Weil, Theorem 1](https://doi.org/10.2307/2372655), in the [uniform form of Poonen, Theorem 7.7.1](https://math.mit.edu/~poonen/papers/Qpoints.pdf#page=236), the point count is $p^3+O_{k,M}(p^{5/2})$. A rational point gives the required simultaneous conjugate. This proves the lemma.

## Synchronizing many coordinates

Use [Dickson's list, recorded by Guralnick and Zieve, Theorem A.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n2-p11-p.pdf#page=41). For $p\equiv1$ modulo a suitable fixed integer, all the required cyclic, dihedral, $A_4,S_4,A_5$ groups embed projectively. Choose $M$ divisible by $120$ and the orders of all requested cyclic and dihedral groups. Choose one sufficiently large prime per factor so the corresponding $T$'s have pairwise gcd exactly $M$.

Indeed take $p\equiv1+2M\bmod 2M^2$. Then $n/M\equiv1\bmod M$ and $p,m$ are coprime to $M$. For each prime $\ell$ outside $M$ dividing a previous $T$, impose $p\equiv2\bmod\ell$. These primes are at least five, so none divides the new $p(p-1)(p+1)$. The conditions combine by CRT and [Dirichlet's theorem](https://arxiv.org/abs/0808.1408) supplies arbitrarily large primes. Apply the lemma with residues zero on each factor. Any chosen tuple of answers now has pairwise compatible addresses, hence one simultaneous address. Restricting the table to any subgroup preserves the multiplication. In particular the finite abelian case follows by decomposition into cyclic factors.

For a vector coordinate, $D(t+T)=-D(t)$ in $\mathrm{SL}_2(p)$. Indeed $X^n=Z^m=-I$, $Y^p=I$ and $n,m$ have opposite parity. Both lifts of every covered element occur at multiples of $M$, with linear period $2T$. Using just one such coordinate leaves all pairwise gcds equal to $M$ by the choice of primes, since $2\mid M$ and every other $T/M$ is odd.

For precision, the binary groups here have presentations

$$\langle a,b,c\mid c^2=1,\ c\text{ central},\ a^2=b^j=(ab)^k=c\rangle,$$

where $(j,k)=(2,k)$ for the dihedral group of order $2k$ with $k\ge2$, or $(3,3),(3,4),(3,5)$ for $A_4,S_4,A_5$. Killing $c$ gives the [usual spherical triangle presentations](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/769A5F1258F0762A573A7CBA9DE00D39/S0008439500001351a.pdf#page=1). These presentations give exactly the full inverse images. For an element of even projective order the corresponding power of either lift is $-I$, since $-I$ is the unique linear involution. When $j$ is odd choose the sign of $b$ to give $b^j=-I$, and when $k$ is odd adjust the sign of $a$ for $(ab)^k$. This maps onto the full inverse image and the presentation has size at most twice the projective order.

## Why no other groups occur here

The projection of a covered subgroup into any line coordinate is proper, since the period $T$ is half the order of $\mathrm{PSL}_2(p)$. In Dickson's list over a prime field only the point stabilizer needs further work. A subgroup thereof meeting its translation subgroup trivially embeds in the cyclic quotient. Otherwise it contains every translation since $p$ is prime. We show the answer set cannot contain two full translation cosets at the same point.

Use coordinates with that point at infinity. Write $Q_X=a u^2+buw+c w^2$, $Q=A u^2+Buw+C w^2$, with respective discriminants $d_X$ a nonzero square and $d_Z$ a nonsquare. In particular $A\ne0$. The inverses of the elements in one coset have the form

$$(u,w)\longmapsto (ru+tw,r^{-1}w),\qquad t\in\mathbb F_p,$$

where $r^2$ identifies the coset. For a hit the difference $Q_X-Q\circ g^{-1}$ has a zero direction, so its discriminant must be square or zero. As a polynomial in $t$ this discriminant is

$$4aAt^2-4(Arb-aB/r)t+(b-B)^2-4(a-Ar^2)(c-C/r^2).$$

If $a=0$ it is nonconstant linear. Otherwise to take only square or zero values a quadratic must have zero discriminant. Indeed for any nonzero $h$ the sum of quadratic characters of $t^2-h$ is $-1$ by counting factorizations $(t-y)(t+y)=h$, which excludes this possibility for a nondegenerate quadratic when $p\ge5$. The discriminant of the displayed polynomial simplifies to

$$16(Ar^2-a)(Ar^2d_X-a d_Z)/r^2.$$

The two candidate values for $r^2$ have nonsquare ratio. At most one coset works. This proves the line-coordinate necessity.

Now project every vector coordinate to lines. For a table member in the kernel all coordinates read projective identity. Thus its address is $0$ or $1$ modulo each $T$. All these choices must agree because every $T$ is even. Writing their common choice as $e$ and $L$ for the lcm of all $T$, its address is $e+jL$. The sign in vector coordinate $i$ is therefore $(-1)^{jL/T_i}$. There is at most one nontrivial sign tuple. Retaining one vector coordinate detecting it and projecting all others to lines still embeds the group. A lift of a cyclic subgroup is cyclic, since it is generated by one lift and $-I$ with a unique involution. The remaining lifts are the binary groups above.

For example any homomorphism from $Q_8$ to a line factor on the list kills its central involution. Otherwise it would be injective, but dihedral subgroups are cyclic or dihedral, and the other three groups have no quaternion subgroup by their orders or the dihedral Sylow two-group of $S_4$. Thus the two independent central involutions in $Q_8\times Q_8$ cannot both survive in the indicated architecture.

## Small certificates

The rows specify $p,x,z$ and local addresses. In the first pair use the order $1,a,b,ab,ba,aba$ for two distinct transpositions of $S_3$. In the second pair use consecutive powers from the identity.

| Target | $p$ | $x$ | $z$ | Addresses |
|---|---:|---:|---:|---|
| $S_3$ | 37 | 4 | 3 | 0, 8412, 4194, 4218, 8436, 12630 |
| $S_3$ | 97 | 15 | 3 | 0, 114072, 89082, 201822, 129174, 15102 |
| $C_4$ | 97 | 15 | 3 | 0, 57036, 114072, 171108 |
| $C_4$ | 137 | 8 | 3 | 0, 179364, 332832, 150804 |

The first two rows give $S_3\times S_3$ on 136 slots with period gcd six. The second pair gives $C_4\times C_4$ on 236 slots with gcd twelve. On the 48 nonzero vectors at $p=7,x=1,z=3$, take $0,32,43,74$ and those lengths plus 84 for $Q_8$.

Run `python -B lab/test_pass_gap.py`. The [tests](../../lab/test_pass_gap.py) use permutations to check all products, a failed synchronization and the translation-coset obstruction for one pair at each prime from 5 through 19. The asymptotic argument is an existence proof, with a terminating search by enumerating primes, conjugators and periods. It gives no practical slot bound. No Lean or physical trials are claimed.
