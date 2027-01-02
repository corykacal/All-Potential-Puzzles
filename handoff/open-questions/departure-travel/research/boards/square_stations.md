# When squares force an extra station although all cup products vanish

Take the suspension of real projective three-space. It is a simply connected space of dimension four, it is covered by two contractible pieces, and no two of its positive-degree cohomology classes have a nonzero product. The [earlier lower bound](station_gap.md) therefore only asked for three stations. The right number is **five**, the largest that dimension four allows. What forces it is the Pontryagin square, a finer version of squaring a class modulo two that keeps one more binary digit.

The same idea settles every simply connected space of dimension at most four, and shows that in higher dimensions the number of stations can be as large as the dimension allows while two contractible pieces still cover the space.

Status:

* Lower bound from degree-two classes (Theorem 1): written.
* Exact count for simply connected spaces of dimension at most four (Theorem 2): written.
* Spaces of category two, and products of them, that reach the dimension bound (Theorem 3): written.
* Every simply connected four-complex without cup products is a suspension (Theorem 4): written.
* Seven-dimensional example with no class in degree two (Proposition 5): written.
* Evaluation of the two square cochains on explicit cycles of colored models: Lean-accepted in [SquareStations.lean](../../proofs/SquareStations.lean). Lean covers only these finite evaluations, not the topology.

Theorems 2 and 3 also use the upper bound $\max\{3,d+1\}$ from [the earlier note](station_gap.md), which is a written proof.

## Setting

We use the model of [the station count](station_gap.md#model-and-results). A board is a finite simplicial complex $K$ whose vertices, the switches, are divided into $m$ groups called stations. Every pair of switches is legal and every station is a face. The space of shortest continuous transfers between two stations has the type of the slice at equal weight on those two stations. The number $a(T)$ is the least $m$ for which **every** choice of nonempty finite transfer types can be realized with $|K|\simeq T$. It is known that

$$
a(T)\ge\max\{3,2\operatorname{cat}(T)-1\},\qquad a(T)\le\max\{3,d+1\},
$$

the second for $T$ with a simply connected finite model of dimension $d$. Here $\operatorname{cat}$ of a point is one.

For a nonempty set $F$ of stations let $N_F$ be the slice with equal weight on the stations of $F$ and none elsewhere. It may be empty when $F$ has at least three members. Recording the total weight of each station maps $|K|$ to the simplex $\Delta^{m-1}$. Over the interior of the face $\Delta^F$ the space is $N_F$ times that interior, by rescaling each block.

## Theorem 1. Degree-two classes live in dimension one less than the number of stations

Let $T$ be connected and suppose $a(T)\le m$ with $m\ge3$. Let $A$ be an abelian group and $x\in H^2(T;A)$. Then the map $f_x:T\to K(A,2)$ that represents $x$ factors up to homotopy through a complex of dimension at most $m-1$. Consequently, for every abelian group $G$ and every $n\ge m$,

$$
f_x^*:H^n(K(A,2);G)\to H^n(T;G)\quad\text{is zero.}
$$

In words: every cohomology operation, of any kind, applied to classes of degree two must vanish in degrees $m$ and above. Products of degree-two classes are the special case already known. Several classes can be used together, since a list of classes is one class with coefficients in a direct sum.

**Proof.** Ask for contractible transfers between all pairs and take a board $K\simeq T$ on $m$ stations. Then $N_F$ is contractible when $F$ has one or two members. Replace each $N_F$ by its finite set of components. That is, let

$$
K_0=\Bigl(\coprod_F \pi_0(N_F)\times\Delta^F\Bigr)\big/\sim
$$

with the same gluing along faces as in $K$. Forgetting a block sends components to components, so this is a finite complex, of dimension at most $m-1$, and there is a quotient map $q:|K|\to K_0$ that respects the weights.

We show that $q^*:H^2(K_0;A)\to H^2(K;A)$ is an isomorphism. Write $K^{(p)}$ for the part of $|K|$ over the $p$-skeleton of $\Delta^{m-1}$, and similarly for $K_0$. Excision gives

$$
H^n(K^{(p)},K^{(p-1)})\cong\prod_{|F|=p+1}H^{n-p}(N_F).
$$

This vanishes for $n<p$. The part $K^{(1)}$ has the type of a graph because its slices are contractible, so $H^2(K^{(1)})=0$. Its map to $K_0^{(1)}$, the complete graph on the stations, is a homotopy equivalence. Hence $H^2(K)$ is the quotient of $H^2(K,K^{(1)})$ by the image of $H^1(K^{(1)})$. The group $H^2(K,K^{(1)})$ is the kernel of

$$
\prod_{|F|=3}H^0(N_F)\longrightarrow\prod_{|F|=4}H^0(N_F),
$$

by the long exact sequences of the filtration and the vanishing just noted. The same description holds for $K_0$. Since $H^0(N_F)=H^0(\pi_0(N_F))$, the map $q$ identifies all these groups, and $q^*$ is an isomorphism on $H^2$.

So $x=q^*x_0$ with $x_0\in H^2(K_0;A)$, and $f_x\simeq f_{x_0}\circ q$. The space $K_0$ has no cohomology in degrees $m$ and above. $\square$

## Theorem 2. The exact count through dimension four

For an abelian group $A$ let $\Gamma(A)$ be Whitehead's quadratic group. It is generated by symbols $\gamma(a)$ that depend quadratically on $a$. For instance $\Gamma(\mathbb Z)=\mathbb Z$, while $\Gamma(\mathbb Z/m)$ is $\mathbb Z/m$ for odd $m$ and $\mathbb Z/2m$ for even $m$, and

$$
\Gamma(A\oplus B)=\Gamma(A)\oplus\Gamma(B)\oplus(A\otimes B).
$$

[Eilenberg and Mac Lane](https://arxiv.org/pdf/2007.11177) proved $H_4(K(A,2);\mathbb Z)=\Gamma(A)$ (their Theorem 21.1, quoted as Proposition 1.1 in the linked paper). Since $H_3(K(A,2);\mathbb Z)=0$, the identity of $\Gamma(A)$ is a class $\kappa\in H^4(K(A,2);\Gamma(A))$ from which every degree-four operation follows by changing coefficients. For a simply connected $T$ put $A=H_2(T;\mathbb Z)$, let $f:T\to K(A,2)$ be the map inducing the identity on $H_2$, and define the **full square**

$$
\mathfrak p(T)=f^*\kappa\in H^4(T;\Gamma(H_2T)).
$$

**Theorem.** Let $T$ have a simply connected finite simplicial model of dimension at most four. Then

| Condition | $a(T)$ |
|---|---:|
| $\mathfrak p(T)=0$ and $H_2(T)$ has no torsion | 3 |
| $\mathfrak p(T)=0$ and $H_2(T)$ has torsion | 4 |
| $\mathfrak p(T)\ne0$ | 5 |

**How to test the condition.** Write $H_2(T)$ as a sum of cyclic groups $\mathbb Z/m_i$, where $m_i=0$ means $\mathbb Z$, and let $x_i\in H^2(T;\mathbb Z/m_i)$ be the coordinates. By the sum formula, $\mathfrak p(T)=0$ exactly when all of the following vanish:

* the products $x_ix_j$ in $H^4(T;\mathbb Z/\gcd(m_i,m_j))$ for $i<j$,
* the squares $x_i^2$ in $H^4(T;\mathbb Z/m_i)$ for $m_i$ odd or zero,
* the Pontryagin squares $P(x_i)$ in $H^4(T;\mathbb Z/2m_i)$ for $m_i$ even and positive.

The Pontryagin square is represented on cochains by $u\cup u+u\cup_1\delta u$ for an integral lift $u$ of the class ([definition and cochain formula](https://encyclopediaofmath.org/wiki/Pontryagin_square)). If $H_2$ has no torsion the condition says that the integral product $H^2\times H^2\to H^4$ is zero. For torsion, only the Pontryagin squares can survive when all cup products vanish.

**Proof.** Suppose $a(T)\le4$. By Theorem 1 with $m=4$ the map $f^*$ vanishes in degree four, so $\mathfrak p(T)=0$. Together with the upper bound $d+1=5$ this gives the last row.

Now let $\mathfrak p(T)=0$. Let $M$ be the Moore space with $H_2(M)=A$, a wedge of two-spheres and of two-spheres with a three-cell attached by degree $m_i$. Its dimension is at most three and $\pi_2(M)=A$. The map $M\to K(A,2)$ has a 2-connected homotopy fiber whose $\pi_3$ is $\pi_3(M)=\Gamma(A)$. Because $T$ has dimension at most four, the only obstruction to lifting $f$ to a map $r:T\to M$ lies in $H^4(T;\pi_3M)$. It is the first obstruction, hence a single natural class. It is the pullback of the corresponding class in $H^4(K(A,2);\Gamma(A))$, which comes from $\kappa$ by a change of coefficients. It vanishes, so $r$ exists and is an isomorphism on $H_2$.

There is also a map $M\to T$ that is an isomorphism on $H_2$, because the relations for the three-cells already hold in $\pi_2(T)=A$. Let $C$ be its mapping cone. It is simply connected, has dimension at most four, and has $H_2(C)=0$ and $H_n(C)=H_n(T)$ for $n\ge3$. The maps $r$ and $T\to C$ give a map $T\to M\times C$. The pair $(M\times C,M\vee C)$ is 4-connected, as $M$ is 1-connected and $C$ is 2-connected. So the map deforms to $T\to M\vee C$. It is an isomorphism on homology, and both sides are simply connected, hence

$$
T\simeq M\vee C.
$$

The complex $C$ is determined by an integer boundary matrix, so it is a wedge of three-spheres, four-spheres and Moore spaces with homology in degree three. Thus $C=\Sigma^2Q$ with $Q$ a point or a wedge of circles, two-spheres and circles with a disk attached by some degree.

If $A$ has no torsion, $M$ is a wedge of two-spheres, which is the double suspension of a finite set. Then $T$ is a double suspension and [three stations suffice](../spaces/face_three.md#exactly-which-global-types-work-at-three-stations). If $A$ has torsion, three stations fail because a double suspension has free second homology. Four stations suffice. Start from the four-color diagram of $M$ built in [the earlier note](station_gap.md#giving-colors-to-a-simplicial-set). It has points at single stations and pairs and nonempty finite sets elsewhere. Pick an element $v$ at the triple $123$ and wedge a copy of $Q$ onto it. Restrict the new copy to points on the pairs, and keep the old map from the set at $1234$. The closed triangle belonging to $v$ is embedded because its three vertices are different. The new total space is the old one glued along that triangle to the three-station space with triple slice $Q$. The latter is $\Sigma^2Q$. So the total is $M\vee\Sigma^2Q\simeq T$. This diagram is turned into boards with arbitrary transfer types [as before](station_gap.md#turning-a-diagram-into-arbitrary-missions). $\square$

### The first example

Let $T=\Sigma\mathbb{RP}^3$ and let $x\in H^2(T;\mathbb Z/2)$ be the suspension of the generator $w\in H^1(\mathbb{RP}^3;\mathbb Z/2)$. All cup products of positive-degree classes vanish with every coefficient group, as in any suspension. But

$$
P(x)=\text{the suspension of }\tilde w\cup\delta\tilde w=2\ne0\quad\text{in }H^4(T;\mathbb Z/4)=\mathbb Z/4 .
$$

Here $\tilde w$ is an integral lift of $w$, and $\delta\tilde w=2\tilde b$ with $\tilde b$ a lift of $w^2$, so the product is twice a lift of $w^3$. The suspension relation between the two squares is stated in [the same reference](https://encyclopediaofmath.org/wiki/Pontryagin_square). Hence $a(\Sigma\mathbb{RP}^3)=5$.

More generally let $L$ be a three-dimensional lens space with fundamental group $\mathbb Z/m$. The product of the degree-one generator and its Bockstein generates $H^3(L;\mathbb Z/m)$, so the value is $m$ times a unit modulo $2m$ when $m$ is even. Therefore $a(\Sigma L)=5$ for even $m$ and $a(\Sigma L)=4$ for odd $m>1$. In the odd case $\mathfrak p$ is an ordinary square, and it vanishes in a suspension.

A board for $\Sigma\mathbb{RP}^3$ with point transfers comes from the color construction. Projective space has a model with one simplex in each dimension up to three, so its suspension has one nondegenerate simplex in each of the dimensions 0, 2, 3 and 4. Five colors give $(5,10,20,25,12)$ cells, and the [cover transfer](../spaces/atlas_cover.md#prescribing-the-maps-as-well-as-the-spaces) turns them into a board with 245 switches.

## Theorem 3. Two contractible pieces, and as many stations as the dimension allows

For every $k\ge0$,

$$
a\bigl(\Sigma\mathbb{RP}^{2^k}\bigr)=2^k+2,
$$

while the category is two. For $k=0$ the space is the two-sphere. Since the dimension is $d=2^k+1$, this is the upper bound $d+1$. For an odd prime $p$ and $k\ge0$ the suspension of the $2p^k$-skeleton of the infinite lens space with fundamental group $\mathbb Z/p$ also has category two and costs $d+1=2p^k+2$.

For any $k_1,\ldots,k_r\ge0$ the product $T=\prod_i\Sigma\mathbb{RP}^{2^{k_i}}$ has category $r+1$ and

$$
a(T)=1+\dim T=1+\sum_i(2^{k_i}+1).
$$

So for each fixed category at least two, simply connected spaces can need arbitrarily many stations. No bound in terms of category, or of the length of cup products, exists.

**Proof.** Let $w$ generate $H^1(\mathbb{RP}^n;\mathbb F_2)$ with $n=2^k$. Since $\mathrm{Sq}^{2^j}w^{2^j}=w^{2^{j+1}}$,

$$
\mathrm{Sq}^{2^{k-1}}\cdots\mathrm{Sq}^2\mathrm{Sq}^1w=w^{2^k}\ne0 .
$$

Steenrod squares commute with suspension. Thus the operation sends the degree-two class $\sigma w$ to the nonzero class of degree $2^k+1=d$ in $\Sigma\mathbb{RP}^n$. Theorem 1 excludes every $m\le d$ with $m\ge3$, two stations never suffice, and the upper bound gives equality. For odd $p$ use $P^{p^{k-1}}\cdots P^1\beta$, which sends the degree-one generator to the $p^k$-th power of the degree-two generator $y$, because $P^{j}$ is the $p$-th power on degree $2j$.

In the product, take the classes $x_i$ of degree two pulled back from the factors. The product over $i$ of the operations applied to $x_i$ is pulled back from $K(\mathbb F_2^r,2)$. By the Künneth formula it is the nonzero class of top degree. Theorem 1 gives $a(T)>\dim T$. The same product of $r$ classes gives category at least $r+1$. Category minus one is subadditive on products of finite complexes, which gives the other inequality. $\square$

For a dimension $d$ not of these forms one still gets a large gap at category two. If $2^k+1\le d\le2^{k+1}$, the wedge of $\Sigma\mathbb{RP}^{2^k}$ with $S^d$ needs at least $2^k+2\ge d/2+2$ stations.

## Theorem 4. No cup products in dimension four means a suspension

Let $T$ have a simply connected finite model of dimension at most four. The following are equivalent: all products of two classes in $H^2(T)$ with cyclic coefficients vanish, $\operatorname{cat}(T)\le2$, and $T$ is homotopy equivalent to a suspension.

So testing whether such a space is a suspension does not separate four stations from five. The Pontryagin squares do.

**Proof.** A suspension has category at most two, and category two excludes products. Assume the products vanish. Write each homology group as a sum of cyclic groups. A simply connected finite complex has a model with one cell for each generator and one cell for each relation of these sums ([Hatcher, Proposition 4C.1](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). Its dimension is at most four since $H_4(T)$ is free. Its three-skeleton is $M\vee\bigvee_jS^3_j$ with $M$ the Moore space above, as a three-cell with zero boundary is attached trivially. There is no boundary from the four-cells to the three-cells of $M$ because $H_3(M)=0$, and the boundary to the three-spheres is diagonal with entries $d_j$, possibly zero. Since $\pi_3(M\vee\bigvee S^3_j)=\Gamma(A)\oplus\mathbb Z^n$, the $j$-th four-cell is attached by $g_j+d_j\iota_j$ with $g_j\in\Gamma(A)$. Any four-cell beyond the number of three-spheres has $d_j=0$.

Let $h:\Gamma(A)\to A\otimes A$ send $\gamma(a)$ to $a\otimes a$. The square of the fundamental class in $H^4(T;A\otimes A)$ is represented by the cochain whose value on the $j$-th cell is $h(g_j)$, up to one common sign. Coboundaries take values $d_jc_j$ with $c_j\in A\otimes A$ arbitrary. This square vanishes, because its coordinates are products with cyclic coefficients. Hence $h(g_j)\in d_j(A\otimes A)$. Look at one cyclic summand of $\Gamma(A)$ at a time. A diagonal coordinate $c\gamma(x_i)$ has $c\equiv d_jw$ modulo $m_i$, and a mixed coordinate is itself $d_jw$ modulo $\gcd(m_i,m_l)$. So there is $\gamma_j\in\Gamma(A)$ with $g_j-d_j\gamma_j\in\ker h$. Changing the sphere $\iota_j$ to $\iota_j+\gamma_j$, which is a homotopy equivalence of the three-skeleton, we may assume $g_j\in\ker h$.

The kernel of $h$ is the sum, over even $m_i>0$, of the groups of order two generated by $m_i\gamma(x_i)$. Let $L_i$ be a lens space with fundamental group $\mathbb Z/m_i$. Its two-skeleton $L_i'$ is a circle with a disk attached by degree $m_i$, and its three-cell is attached by some $s_i:S^2\to L_i'$. The suspension of $s_i$ attaches the four-cell of $\Sigma L_i$. It lies in $\ker h$ because products vanish in a suspension. It is not zero because the Pontryagin square computed above is not zero. So $\Sigma s_i=m_i\gamma(x_i)$.

Now let $Y$ be the wedge of the $L_i'$ for $m_i>0$, of circles for $m_i=0$, and of two-spheres $S^2_j$, with three-cells attached by the corresponding sums of the $s_i$ and $d_j\iota_j$ in $\pi_2$. Suspension is additive on $\pi_2$, so $\Sigma Y$ has the same three-skeleton and the same attaching maps as $T$. Hence $\Sigma Y\simeq T$. $\square$

## Proposition 5. A limit that degree two does not see

Let $\alpha\in\pi_6(S^3)$ have order three and $T=S^3\cup_\alpha e^7$. Then $H_2(T)=0$ and $\operatorname{cat}(T)=2$, but $5\le a(T)\le8$.

**Proof.** If $a(T)\le4$, take a board with four stations and contractible transfers. (With three stations $T$ would be a double suspension, which the following argument also excludes.) The open sets where stations 1 and 2, respectively 3 and 4, have positive weight are contractible and cover the board. So $T$ is the suspension $\Sigma N$ of their intersection. The reduced power $P^1$ is nonzero on $H^3(T;\mathbb F_3)$, as it detects $\alpha$. It commutes with suspension, so it is nonzero on a class $y\in H^2(N;\mathbb F_3)$. But there $P^1y=y^3$, and $y^2\in H^4(N;\mathbb F_3)=H^5(T;\mathbb F_3)=0$. This is a contradiction. The upper bound is $d+1=8$. For the category, let $i_1,i_2$ be the two inclusions of $S^3$ in $S^3\vee S^3$ and consider

$$
H(\alpha)=(i_1+i_2)\circ\alpha-i_1\circ\alpha-i_2\circ\alpha .
$$

It lies in the kernel of $\pi_6(S^3\vee S^3)\to\pi_6(S^3\times S^3)$, which is $\pi_7(S^3\times S^3,S^3\vee S^3)\cong\pi_6(S^5)=\mathbb Z/2$. It is additive in $\alpha$, so it is zero for $\alpha$ of order three. Then the map $i_1+i_2$ extends over the seven-cell to a comultiplication $T\to T\vee T$, and its composites with the two projections have degree one on both cells. A lift of the diagonal up to such equivalences is exactly what category two requires. $\square$

## What was checked by program

Run `python -B lab/test_square_stations.py`, which takes less than a second. The [program](../../lab/test_square_stations.py) builds the colored models and checks the following.

* Five stations for $\Sigma\mathbb{RP}^3$: cell counts $(5,10,20,25,12)$, 245 switches, Betti numbers $(1,0,0,0,1)$ over the rationals and modulo three, and $(1,0,1,1,1)$ modulo two. On the integral 4-cycle the Pontryagin cochain has value two modulo four while the ordinary square is even. Fifty random other lifts of the same class give the same value.
* Six stations for $\Sigma\mathbb{RP}^4$: Betti numbers $(1,0,1,1,1,1)$ modulo two, and $\mathrm{Sq}^2\mathrm{Sq}^1$ of the degree-two generator is nonzero on the 5-cycle.
* The value $m$ modulo $2m$ for the standard 3-cycle of bars $[1|i|1]$ in the bar construction of $\mathbb Z/m$, for $m$ from 2 to 12.

[SquareStations.lean](../../proofs/SquareStations.lean) repeats the first two evaluations. `pontryagin_survives` states that the explicit chain is an integral cycle, that the cochain is a cocycle modulo two, that the ordinary square is even and the Pontryagin square is two modulo four. `steenrod_survives` states the corresponding facts on six stations. `models_closed` checks that the listed cells contain their facets. Nothing about boards, homotopy type or the lower bound is formalized.

## What is still open

* The count for simply connected spaces of dimension five and more. Theorem 1 uses only classes of degree two. Proposition 5 shows that classes of higher degree also obstruct, by a different argument. The smallest undecided cases named here are $S^3\cup_\alpha e^7$, between five and eight, and $\Sigma\mathbb{RP}^5$, which needs six or seven.
* A full list of obstructions beyond dimension four. By Proposition 5, operations on degree-two classes and the category bound together do not suffice.
* The fewest switches on a five-station board of type $\Sigma\mathbb{RP}^3$. The count 245 is what the general construction gives.

## Sources

* S. Eilenberg and S. Mac Lane, *On the groups $H(\Pi,n)$, II*, Theorem 21.1, as quoted in [The third homology of stem-extensions and Whitehead's quadratic functor](https://arxiv.org/pdf/2007.11177), Proposition 1.1. Theorem 3.1 there describes the kernel of $\Gamma(A)\to A\otimes A$ for every $A$.
* J. H. C. Whitehead, *A certain exact sequence*, Annals of Mathematics 52 (1950), 51–110. It classifies simply connected four-dimensional complexes, as restated in [The Whitehead exact sequence and the classification problem of homotopy types](https://arxiv.org/pdf/1802.09867), Theorem 2.2.
* [Pontryagin square](https://encyclopediaofmath.org/wiki/Pontryagin_square), Encyclopedia of Mathematics, for the cochain formula and the relation to the Postnikov square under suspension.
* M. Karoubi and C. Weibel, [On the covering type of a space](https://arxiv.org/pdf/1612.00532), for covers in which every nonempty intersection is contractible. There the bounds come from Betti numbers and products. The present count allows many components in triple intersections, so those bounds do not apply.

No earlier result was found that bounds such covers by Pontryagin or Steenrod squares. The homotopy facts about four-dimensional complexes are classical.
