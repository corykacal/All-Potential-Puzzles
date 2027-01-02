# A short last link under the bridge, when the whole arm must fit

Push an upright arm of turning links under a low bridge and stand it up again. In [the low bridge](fold_budget.md) only the tip is tested, and [the first change beyond one pose](fold_beyond.md) shows that a tip pointing below horizontal changes nothing until one link can make a full turn. **What happens when the last link is so short that a lower joint can be the highest point of the arm?**

Then something does change below the full turn. A last link shorter than the required lowering helps only until it lies flat. Beyond that the joint it hangs from hits the bridge. So the last link can never replace the other links, and the spheres of solutions made by the other links are safe from it. In exchange there is a second kind of solution: lay the last link flat and lean the rest a little. These solutions first appear at an explicit budget between a quarter turn and a half turn, or not at all before the half turn.

Status:

- Theorem 1 (any number of short links at the end, no change below an explicit budget): written.
- Theorem 2 (one short last link, full solution type below half-budget $\pi$, first additional change): written.
- Proposition 3 (the old families at the full turn, tip rule): written.
- Proposition 4 (the sphere of the long part never dies): written.
- Two or more short links at the end beyond the budget of Theorem 1: open.
- No part of this note is in Lean.

## Two rules

Links have lengths $\ell_1,\ldots,\ell_n>0$, counted from the carriage, and absolute angles $\theta_i$ from upright, lifted to real numbers starting at zero. The carriage moves from $x=-D$ to $x=D$ and the bridge covers $|x|<C$ with $0<C<D$. For $1\le k\le n$ put

$$
\Phi_k(\theta)=\sum_{i\le k}\ell_i(1-\cos\theta_i),\qquad T_k=\sum_{i>k}\ell_i .
$$

Joint $k$ is the far end of link $k$, and joint $n$ is the tip. Let $a$ be the required lowering, $0<a\le\sum\ell_i$. So the ceiling is at height $\sum\ell_i-a$ above the first pivot.

- **Tip rule:** under the bridge $\Phi_n(\theta)\ge a$.
- **Whole-arm rule:** under the bridge $\Phi_k(\theta)+T_k\ge a$ for every $k=1,\ldots,n$.

The second rule says that every joint is below the ceiling. The links are straight, so then the whole arm is. Both rules agree if $\ell_n\ge a$, because then $T_k\ge a$ for every $k<n$. They also agree for poses in which no link is past horizontal, because then the tip is the highest joint. They differ for a last link shorter than $a$ at half-budgets above $\pi/2$.

Plays, the price $\operatorname{TV}(x)+\sum\operatorname{TV}(\theta_i)\le 2D+2b$ and the space $P_b$ are as in the [linked note](fold_budget.md). Write $|u|=\sum|u_i|$. A pose is clear if it satisfies the rule in force, and $U_b$ is the set of clear poses with $|\theta|\le b$. Let $b_{\min}$ be the least $|\theta|$ of a clear pose.

For a set $I$ of links and $0<b<\pi$ let $m_I(b)$ be the least value of $\sum_{i\in I}\ell_i(1-\cos u_i)$ over $u_i\ge0$ with sum $b$. By [Theorem 1 there](fold_beyond.md) it is attained at exactly one point. All $u_i$ are positive there and all products $\ell_i\sin u_i$ have one common value, the **force** of $I$ at $b$. The function $m_I$ increases strictly with $b$ and decreases strictly when $I$ grows. For a lowering $c>0$ let $t_I(c)$ be the budget $b<\pi$ with $m_I(b)=c$, if there is one, and let $h_I(c)$ be the force of $I$ at that budget.

**From plays to poses.** For $b<\min(\pi,2C+b_{\min})$ the single passes give a homotopy equivalence of $U_b$ with $P_b$ under either rule, compatible with increasing $b$. The proof is the rail argument of the linked note. It uses that the cut time $T$ has $|x(T)|<C$, that the play before $T$ stays in $x<C$ and the play after $T$ in $x>-C$, and that moving a pose away from the middle of the bridge keeps it legal. The last point also holds if different joints are tested on different intervals of $x$, as long as each interval contains $|x|<C$ and lies in $|x|<D$. This matters for solid parts, where the links lie in different layers along $x$.

## A fact about mixing two parts of the arm

**Lemma.** Split the links into two nonempty groups. Let $y'$ be a vector of bends $\ge0$ of the first group and $y''$ one of the second group, both with sum one. Let $0<b<\pi$ and

$$
g(v)=\Phi_n\big((b-v)\,y'+v\,y''\big),\qquad 0\le v\le b .
$$

If $0<v<b$, $g'(v)=0$ and all bends $v\,y''_k$ of the second group are below $\pi/2$, then $g''(v)>0$.

*Proof.* Put $u_i=(b-v)y'_i$ in the first group and $u_k=v\,y''_k$ in the second. Then

$$
g'=\sum_k\ell_k y''_k\sin u_k-\sum_i\ell_i y'_i\sin u_i,\qquad
g''=\sum_k\ell_k (y''_k)^2\cos u_k+\sum_i\ell_i (y'_i)^2\cos u_i .
$$

The first sum in $g''$ is positive. At most one $u_i$ exceeds $\pi/2$, since the total is below $\pi$. If none does, we are done. Let $u_j>\pi/2$ and $\delta=\pi-u_j<\pi/2$. From $u_j+v\le b<\pi$ we get $v<\delta$. The function $s\cot s$ decreases on $(0,\pi/2)$, so $y\cot(vy)\ge\cot v$ for $0<y\le1$. With $g'=0$ this gives

$$
\sum_k\ell_k (y''_k)^2\cos u_k\ \ge\ \cot v\sum_k\ell_k y''_k\sin u_k\ \ge\ \cot v\;\ell_j y'_j\sin u_j\ >\ \cot\delta\;\ell_j y'_j\sin u_j=\ell_j y'_j|\cos u_j|\ \ge\ \ell_j (y'_j)^2|\cos u_j| .
$$

So $g''>0$. $\square$

Consequently, on the range of $v$ where the second group stays below $\pi/2$, the function $g$ first falls and then rises. It falls at the start, since $g'(0)<0$. Once its derivative is positive it stays positive.

## Theorem 1: no change before a link can hang below its own joint

Let $q$ be the largest index with $\ell_q+\cdots+\ell_n\ge a$. The links after $q$ form the **stub**. Its total length is $T_q<a$. If $\ell_n\ge a$, there is no stub. For $k>q$ let $\beta_k$ be the least total bend of the links before $k$ that lowers joint $k-1$ by $a-T_{k-1}>0$. By inequality (1) of the [first change](fold_beyond.md) it is

$$
\beta_k=\arccos\Big(1-\frac{a-T_{k-1}}{\max_{i<k}\ell_i}\Big),
$$

and $\beta_k=\infty$ if this is not defined. Put $b_0=\pi/2+\min_{k>q}\beta_k$, and $b_0=\infty$ without a stub.

**Theorem 1.** Use the whole-arm rule. Let $b<\min(\pi,\,b_0,\,2C+b_{\min})$. Then $P_b$ has the homotopy type of the complex of signed link sets $I\subseteq\{1,\ldots,q\}$ with $m_I(b)\ge a$, compatibly with increasing $b$. The stub plays no role.

*Proof.* It is enough to treat $U_b$. Joints $k<q$ always pass, since $T_k\ge a$.

*The stub stays above horizontal.* Let $\theta\in U_b$ and $|\theta_k|\ge\pi/2$ for some $k>q$. Joint $k-1\ge q$ is clear, so $\Phi_{k-1}(\theta)\ge a-T_{k-1}>0$ and the links before $k$ bend by at least $\beta_k$. So $|\theta|\ge\pi/2+\beta_k\ge b_0>b$, a contradiction. Hence all stub angles in $U_b$ are below $\pi/2$ in size. From joint $q$ on the heights then increase, so the tip is the highest of these joints. The rule becomes $\Phi_n(\theta)\ge a$, as long as the stub stays at most horizontal.

*The long part is bent.* The stub alone lowers the tip by less than $T_q<a$. So $p=(\theta_1,\ldots,\theta_q)\ne0$ in $U_b$.

*Straighten the stub.* Let $s$ be the stub part of $\theta$. First increase the bend radially to $|\theta|=b$. Every $\Phi_k$ increases, since all angles stay below $\pi$, so the pose stays in $U_b$. Then let $|s|$ shrink to zero in its direction while $|p|$ grows by the same amount in its direction. In the notation of the lemma, with the long part as first group, the pose moves from $v=|s|$ to $v=0$. We claim that $g'\le0$ on $[0,|s|]$. Let $v^*$ be the first value at which some stub angle equals $\pi/2$, or $v^*=b$ if there is none. By the first two steps $|s|<v^*$. Suppose $g'(v)>0$ for some $v\le|s|$. By the lemma $g'$ stays positive from $v$ up to $v^*$, so $g(v^*)>g(|s|)\ge a$. All stub angles are at most $\pi/2$ at $v^*$, so this pose is clear and lies in $U_b$. If a stub angle equals $\pi/2$, this contradicts the first step. If $v^*=b$, the long part is not bent, which contradicts the second step. This proves the claim. So $g\ge g(|s|)\ge a$ on $[0,|s|]$, and the whole motion stays in $U_b$.

The motion depends continuously on $\theta$, also at $s=0$, and keeps poses with $s=0$ in that set. So the inclusion of the clear poses of the long part alone is a homotopy equivalence. For these the whole-arm rule is the tip rule of an arm with links $1,\ldots,q$, and Theorem 1 of the [first change](fold_beyond.md) gives the complex. All inclusions commute. $\square$

For the short arm of the linked note, with three unit links, last link $1/20$ and $a=1/8$, we have $q=3$ and $b_0=\pi/2+\arccos(1-0.075)\approx1.961$. Theorem 2 improves this to $\pi$.

## Theorem 2: one short last link

Let $n\ge2$ and let the stub be the last link alone: $L=\ell_n<a\le\ell_{n-1}+L$. Put $c=a-L>0$. Call links $1,\ldots,n-1$ the **body**. For a nonempty set $I$ of body links define three budgets, where a value that is not below $\pi$ counts as absent.

- $\text{body}(I)=t_I(a)$: the body alone clears the bridge however it shares its bend among $I$.
- $\text{flat}(I)=\pi/2+t_I(c)$, present only if $t_I(c)<\pi/2$: the last link lies flat and the body only has to lower its end by $c$.
- $\text{filled}(I)=t_{I\cup\{n\}}(a)$ if $h_I(c)<L$, and $\text{filled}(I)=\text{flat}(I)$ if $h_I(c)\ge L$.

Always $\text{flat}(I)\le\text{filled}(I)$, with strict inequality exactly if $h_I(c)<L$, and $\text{body}(I)\le\text{filled}(I)$. Let $K^{\rm body}_b$, $K^{\rm flat}_b$, $K^{\rm fill}_b$ be the complexes of signed body sets whose budget is at most $b$. They are subcomplexes of the sphere $S$ of directions of the body, and $K^{\rm fill}_b\subseteq K^{\rm body}_b\cap K^{\rm flat}_b$.

**Theorem 2.** Use the whole-arm rule and let $b<\min(\pi,2C+b_{\min})$. Then $P_b$ is homotopy equivalent, compatibly with increasing $b$, to

$$
M_b=K^{\rm body}_b\times\{0\}\ \cup\ K^{\rm fill}_b\times[-\tfrac\pi2,\tfrac\pi2]\ \cup\ K^{\rm flat}_b\times\{-\tfrac\pi2,\tfrac\pi2\}\ \subset\ S\times[-\tfrac\pi2,\tfrac\pi2].
$$

The second coordinate is the angle of the last link. The first budget at which this differs from the body complex alone is

$$
b^{\rm flat}=\min\{\,\tfrac\pi2+t_I(c)\ :\ h_I(c)<L,\ t_I(c)<\tfrac\pi2\,\},
$$

if that set is not empty and the value is below $2C+b_{\min}$. There each $I$ that attains the minimum adds $2^{|I|+1}$ cells of dimension $|I|-1$, and the homology in the largest of these dimensions gets a larger rank than that of $K^{\rm body}_b$. If the set is empty, the body complex is correct for all $b<\min(\pi,2C+b_{\min})$.

### Proof

**A simpler form of the rule.** Only the joints $n-1$ and $n$ are tested, since $T_k\ge\ell_{n-1}+L\ge a$ for $k\le n-2$. Write $\theta=(p,v)$ with $p$ the body part. For $|v|<\pi$ the two conditions together say

$$
\Phi_{n-1}(p)+L\big(1-\cos\min(|v|,\tfrac\pi2)\big)\ge a. \qquad(2)
$$

For $|v|\le\pi/2$ the tip condition implies the joint condition $\Phi_{n-1}(p)\ge c$. For $|v|\ge\pi/2$ the joint condition implies the tip condition. So one can move $v$ linearly to the nearest point of $[-\pi/2,\pi/2]$ without leaving $U_b$.

**Directions.** Now $|v|\le\pi/2$. By (2) $\Phi_{n-1}(p)\ge c>0$, so $p\ne0$. Increase $|p|$ radially until $|p|+|v|=b$. The pose stays clear. So $U_b$ is homotopy equivalent to

$$
E_b=\{(y,v)\in S\times[-\tfrac\pi2,\tfrac\pi2]:\ |v|\le b,\ g_y(|v|)\ge a\},\qquad g_y(v)=\Phi_{n-1}((b-v)y)+L(1-\cos v).
$$

By the lemma, on $[0,\min(b,\pi/2)]$ the function $g_y$ falls and then rises, and $g_y'$ stays positive once it is positive. For $b<\pi/2$ the last value $g_y(b)=L(1-\cos b)$ is below $a$, so the clear values of $v$ form an interval starting at zero, and $E_b$ retracts to the body poses. The same holds at $b=\pi/2$. For such $b$ the flat and filled complexes are empty, and the theorem holds by Theorem 1 of the [first change](fold_beyond.md). Let $b>\pi/2$.

**Two halves, each in two pieces.** Let

$$
X=\{y:\Phi_{n-1}(by)\ge a\},\quad Y=\{y:\Phi_{n-1}((b-\tfrac\pi2)y)\ge c\},\quad Z=\{y:\ g_y\ge a\text{ on }[0,\tfrac\pi2]\}.
$$

In the half $v\ge0$ let $E_0$ be the set of $(y,v)$ with $g_y\ge a$ on $[0,v]$ and $E_1$ the set with $g_y\ge a$ on $[v,\pi/2]$. By the lemma each point of the half lies in one of them: in $E_0$ if $g_y'(v)\le0$ and in $E_1$ otherwise. Their intersection is $Z\times[0,\pi/2]$. Moving $v$ to zero retracts $E_0$ to $X\times\{0\}$, and moving $v$ to $\pi/2$ retracts $E_1$ to $Y\times\{\pi/2\}$. The two halves $v\ge0$ and $v\le0$ meet in $X\times\{0\}$. All these sets are compact and subanalytic, since the function is analytic and the extra condition is over a bounded interval. So they can be triangulated together and the gluing lemma for homotopy equivalences applies. Hence the inclusion of

$$
X\times\{0\}\cup Z\times[-\tfrac\pi2,\tfrac\pi2]\cup Y\times\{\pm\tfrac\pi2\}
$$

in $E_b$ is a homotopy equivalence.

**From the three sets to complexes.** A face of $S$ lies in $X$ exactly if $m_I(b)\ge a$, and in $Y$ exactly if $m_I(b-\pi/2)\ge c$. The push to the boundary in Theorem 1 of the [first change](fold_beyond.md) retracts $X$ to $K^{\rm body}_b$ and $Y$ to $K^{\rm flat}_b$. For $Z$ use the function

$$
G(y)=\min_{0\le v\le\pi/2}g_y(v).
$$

Its minimizer $v^*(y)$ is unique. It is the zero of $g_y'$ or $\pi/2$, whichever comes first. At a zero $g_y''>0$. This holds at $v=\pi/2$ too, because the body angles are then at most $b-\pi/2<\pi/2$. So $v^*$ is a locally Lipschitz function, and $G$ is continuously differentiable on each face with partial derivatives $(b-v^*)\,\ell_i\sin u_i$, where $u=(b-v^*)y$. On the face of $I$ with $|I|\ge2$ run the flow

$$
\dot y_i=\ell_i\sin u_i-\text{average over }I .
$$

As before it leaves the face at once at each boundary point, $G$ increases along it, and it rests exactly where all $\ell_i\sin u_i$ with $i\in I$ are equal. We show that there is at most one rest point.

Let $H(v)$ be the least value of $\Phi_{n-1}(u)+L(1-\cos v)$ over bends $u$ of $I$ with $|u|=b-v$. Then $H'(v)=L\sin v-h(b-v)$, where $h(r)$ is the force of $I$ at $r$. The zeros of $H'$ are the poses of $I\cup\{n\}$ with total bend $b$ at which all forces agree. There is exactly one, at $v=v_0$ say, and it is the minimum. So $H'<0$ before $v_0$ and $H'>0$ after it.

- A rest point with $v^*<\pi/2$ has $L\sin v^*$ equal to the common force. So it is that one pose, and $v_0<\pi/2$.
- A rest point with $v^*=\pi/2$ has $u$ equal to the unique lowest point of $I$ at $b-\pi/2$, and $g_y'(\pi/2)\le0$ says $H'(\pi/2)\le0$. So $v_0\ge\pi/2$.

The two cases exclude each other and each gives at most one point. The minimum of $G$ on the closed face is not on its boundary, because a small transfer to a zero coordinate lowers $G$. So it is the rest point, and its value is $\min_{[0,\pi/2]}H$. The flow pushes the clear part of every failing face to its boundary, and $Z$ retracts to the complex of faces with $\min_{[0,\pi/2]}H\ge a$.

**When a face is filled.** $\min_{[0,\pi/2]}H$ increases strictly with $b$. Let $b_1=\text{flat}(I)$. There $H(\pi/2)=c+L=a$ and $H'(\pi/2)=L-h_I(c)$.

- If $L\le h_I(c)$ then $H'\le0$ on $[0,\pi/2]$ at $b_1$, so the minimum equals $a$ and the face is filled exactly from $b_1$ on.
- If $L>h_I(c)$ then the minimum is below $a$ at $b_1$. So the face is filled later, at a budget where the minimum is $a$. It is not taken at $v=\pi/2$, since $H(\pi/2)=a$ only at $b_1$. So it is taken at $v_0<\pi/2$ and equals $m_{I\cup\{n\}}(b)$. This budget is $t_{I\cup\{n\}}(a)$.
- If $\text{flat}(I)$ is absent, then $H(\pi/2)<a$ for all $b<\pi$ and the face is never filled.

So $Z$ retracts to $K^{\rm fill}_b$. The three complexes lie in $X$, $Y$ and $Z$, and the inclusions commute with each other and with increasing $b$. The gluing lemma shows that $M_b\subseteq E_b$ is a homotopy equivalence.

**The first change.** Before $b^{\rm flat}$ the flat and filled complexes agree, and $M_b$ retracts to $K^{\rm body}_b$ by moving $v$ to zero. At $b=b^{\rm flat}$ let $F$ be the set of signed faces that are flat but not filled. Each proper subset $J$ of such an $I$ has $\text{flat}(J)<\text{flat}(I)$, so it is filled. Hence $F$ consists of the faces over the sets $I$ that attain the minimum, and all their boundaries are in $K^{\rm fill}_b$. So $H_k(K^{\rm flat}_b,K^{\rm fill}_b)$ is free with one generator for each $k$-dimensional face in $F$. Let $M^+$ be the half $v\ge0$ of $M_b$. The reflection $v\mapsto|v|$ retracts $M_b$ to $M^+$, so

$$
H_k(M_b)\cong H_k(M^+)\oplus H_k(K^{\rm flat}_b,K^{\rm fill}_b).
$$

Let $k$ be the largest dimension in $F$. Up to homotopy $M^+$ arises from $K^{\rm body}_b$ by adding cells of dimension at most $k$, so $H_k(K^{\rm body}_b)$ injects into $H_k(M^+)$. The rank of $H_k(M_b)$ is therefore larger than that of $H_k(K^{\rm body}_b)$ by at least the number of $k$-dimensional faces in $F$. $\square$

### Two links in closed form

Let the lengths be $\ell$ and $L$ with $L<a\le\ell+L$. The body can lean to two sides, and $c=a-L$.

- The body alone suffices from $\arccos(1-a/\ell)$ on. This gives two components.
- The flat solutions appear at $\frac\pi2+\arccos(1-c/\ell)$ if $c<\ell$ and $L^2>2\ell c-c^2$. This adds **four** isolated solutions, one for each pair of sides. If one of the conditions fails, they never form separate components.
- Each joins the body solution on its side when $\cos b=\dfrac{(\ell+L-a)^2-\ell^2-L^2}{2\ell L}$, if this $b$ is below $\pi$. Two components remain.

Under the tip rule the last link alone suffices from $\arccos(1-a/L)$ on if $2L>a$, and the four kinds of bends then join into a circle. Under the whole-arm rule the left and the right solutions of the body never join.

## Which spheres survive and which die

**Tip rule.** By the [first change](fold_beyond.md) the persistence formula of the linked note holds for all $b<\pi$. A sphere that belongs to the link set $I$ with first missing link $p$ dies before $\pi$ exactly if $m_{I\cup\{p\}}(\pi)>a$, where $m_I(\pi)$ is the limit for $b\to\pi$. That limit is explicit. Let $s$ be a shortest link of $I$.

- If $\sum_{i\in I\setminus s}1/\ell_i\le1/\ell_s$, then $m_I(\pi)=2\ell_s$.
- Otherwise $m_I(\pi)$ is the value of $\sum\ell_i(1-\cos u_i)$ at the one pose with $u_i>0$, sum $\pi$ and equal forces $\ell_i\sin u_i>0$.

To see this, take the function $S(h)$ of the first change, with $S(h)-\pi=h\big(\sum_{i\ne s}1/\ell_i-1/\ell_s\big)+O(h^3)$. In the first case it is negative for small $h>0$. With equality and at least two other links the cubic term decides, and it is negative because $\sum1/\ell_i^3<(\sum1/\ell_i)^3$. The set where $S<\pi$ is one interval ending at $\ell_s$, so there is no inner pose with equal forces at total bend $\pi$. The force of the lowest pose then tends to zero for $b\to\pi$, and this pose tends to the vertex of $s$. With equality and one other link the function is constant on the edge. In the second case such a pose exists, and it is the limit of the lowest poses for $b<\pi$.

**Proposition 3.** Use the tip rule. Let $2\max\ell_i\ge a$, $\pi<2C+b_{\min}$, and $a\ne m_I(\pi)$ for every $I$. Then for $b<\pi$ close enough to $\pi$ the inclusion of $P_b$ in the part of $P_\pi$ with final angles zero is a homotopy equivalence. So every family alive just before $\pi$ survives the full turn, and the only change at $\pi$ is the addition of two contractible components for each link with $2\ell_i\ge a$.

*Proof.* The second statement is in the [first change](fold_beyond.md). For the first, the rail argument and the radial argument still work at $b=\pi$, so we compare $A_b=\{y:|y|=1,\Phi(by)\ge a\}$ for $b$ near $\pi$ with $A_\pi$. Let $N=\{y:\Phi(\pi y)=a\}$. It contains no vertex, since $2\ell_i\ne a$. It contains no point at which all forces $\ell_i\sin(\pi|y_i|)$ of the bent links agree: for two links of different lengths there is none, for two equal links the function is constant with value $m_I(\pi)$, and for three or more links such a point is unique and has value $m_I(\pi)$. For the last claim let $S$ be the function of the first change. At a solution of $S(h)=\pi$ with a link past horizontal we have $S'(h)<0$, because the tangent is strictly superadditive. So there is at most one such solution, and none if a solution without such a link exists. By the same strict sign the solution continues to budgets just below $\pi$, where it is the lowest pose of the face. So at each $y\in N$ there are weights $w_i$ on the bent links with $\sum|y_i|w_i=0$ for which the vector field

$$
V_i(z)=z_i\Big(w_i-\sum_k|z_k|w_k\Big)
$$

increases $\Phi(\pi z)$ at $z=y$. It keeps every face of the sphere of directions. By continuity it increases $\Phi(bz)$ for all $z$ near $y$ and $b$ near $\pi$. Glue finitely many such fields by a partition of unity and cut off away from $N$. For $b$ close to $\pi$ the flow raises both $\Phi(\pi z)$ near $N$ and $\Phi(bz)$ near $\{\Phi(bz)=a\}$. It keeps $A_\pi$ and $A_b$ in themselves and after some time moves $A_\pi$ into $A_b$. So the inclusion of $A_b$ in $A_\pi$ is a homotopy equivalence. $\square$

**Proposition 4.** Use the whole-arm rule, let $q$ be as in Theorem 1, and let all signed sets of the first $q$ links be present at some budget. Then the sphere $S^{q-1}$ of solutions in which the links after $q$ stay upright cannot be contracted at any larger budget, however large.

*Proof.* Under the bridge the first $q$ lifted angles are never all zero. Otherwise joint $q$ would be at height $\sum\ell_i-T_q$, above the ceiling. Now the degree argument at the end of the [linked note](fold_budget.md) applies without change, with the direction of the first $q$ lifted angles. $\square$

Under the tip rule a last link with $a/2<L<a$ can kill that sphere. Under the whole-arm rule it cannot. This is the clearest difference between the two rules.

**At the full turn under the whole-arm rule.** At $b=\pi$, if $\pi<2C+b_{\min}$, a full turn of link $i$ alone is possible exactly if $2\ell_i\ge a$ and $i\le q$. Each such link adds two contractible components. The proof is the one in the [first change](fold_beyond.md): the other links stay upright, joints before $i$ pass since $T_{i-1}\ge a$, and for the joints from $i$ on the tip is the strictest test.

## Example: three unit links and a last link just too short

Take $a=1/8$ and three unit links. With a last link $L=0.12$, just below $a$, the two rules give different stories. The numbers are the free ranks of homology in dimensions $0,1,2,3$.

| From $b$ | Tip rule | Whole-arm rule |
|---:|---|---|
| 0.505361 | 6 | 6 |
| 0.710842 | 1, 7 | 1, 7 |
| 0.869061 | 1, 0, 1 | 1, 0, 1 |
| 1.612475 | 3, 0, 1 | same as before |
| 1.670838 | same as before | 13, 0, 1 |
| 1.672534 | 1, 10, 1 | 1, 0, 1 |
| 1.712247 | same as before | 1, 24, 1 |
| 1.732527 | 1, 0, 15 | 1, 0, 1 |
| 1.744025 | same as before | 1, 0, 17 |
| 1.792245 | 1, 0, 0, 1 | 1, 0, 1 |

The first additional budget of the whole-arm rule is $\pi/2+\arccos(1-0.005)\approx1.670838$. There twelve isolated solutions appear: three links to lean, two sides each, and two sides for the flat last link. At the end the 2-sphere is gone under the tip rule and survives under the whole-arm rule, where nothing can ever remove it.

For the last link $1/20$ of the linked note $h_I(0.075)\ge0.222>1/20$ for every set of unit links, since the force is smallest for all three. So no flat solutions appear, and the 2-sphere is the whole story up to $\pi$ under both rules. At $\pi$ six contractible components are added. For the last link $1/4$ both rules agree.

**The short link can also help to join body solutions.** Take lengths $0.6,\,0.6,\,0.9$ and $a=1$. The body alone joins its four solutions into a circle at $b\approx2.806697$. With the last link flat they are joined already at $b\approx2.590307$. So the components of the body die earlier than the body complex says. Before that the flat solutions appear at $2.156482$, earlier than the body solutions themselves at $2.300524$.

## Checks by program

Run `python -B -m unittest lab.test_fold_tip_over` from the repository root. It takes about sixteen seconds with the standard library. The [tests](../../lab/test_fold_tip_over.py) use [fold_tip_over.py](../../lab/fold_tip_over.py).

- **Timed plays of two links, all reversals included.** Angles are multiples of a quarter of a half turn and the carriage has four places. The program lists every lattice play within the budget, up to 10646 of them, and joins plays by swaps across clear squares, by cancelling a step with its reverse, and by moving a step and its return from one link to the other. Each of these is a homotopy of real plays at the same budget. For three pairs of lengths and both rules the number of components agrees with the theorems at the half-budgets $\pi/4,\pi/2,3\pi/4,\pi$, including the four or two extra components with a full turn at $\pi$. The pair $0.7,0.9$ with $a=1.1$ shows the six components of the whole-arm rule at $3\pi/4$.
- **Three links.** For at least 25 random arms under each rule and budgets between $\pi/2$ and $3.1$ the ranks predicted by the complexes agree with those of the clear directions on a triangulated sphere. Under the whole-arm rule the last link is shorter than $a$. A separate run with 160 random arms also found no disagreement.
- The closed forms for two links and the first budgets in the example.

A finer lattice with six steps per half turn was run for $1,0.7$ with $a=1.1$ and $a=0.99$. It listed up to 655002 plays and agreed in every finished case. The last case, $a=0.99$ under the whole-arm rule at $b=\pi$, and the pair $0.7,0.9$ were not finished at that size.

## Routes that fail

- **Straight rays from the lowest point of a face.** In the linked note the lowering is convex, so one can push radially away from the lowest point. Past horizontal this is not available for three or more links. At total bend $b<\pi$ with one link past horizontal there are lines in a face on which the lowering has a zero first derivative and a negative second derivative. For example let link $j$ hang below horizontal by the angle $\delta$ from straight down, let link 1 have $u_1$ just below $\delta$ and $\ell_1\sin u_1=10\,\ell_j\sin u_j$, let link 2 be very short, and move bend from $j$ to the links 1 and 2 in the ratio of about 1 to 9. This is a hand calculation. It was not worked out as a counterexample to radial pushing itself. A flow replaces the rays.
- **The flow at $b=\pi$.** The flow that moves bend toward larger force has rest points at the vertices when $b=\pi$, and it runs into the vertex of the longer link without ever leaving the face. So Proposition 3 compares the two budgets near the level $a$ instead.
- **Counting lattice components with swaps and cancellations only.** At a tight budget a lattice has no room to pass from one pose of full cost to the next, and the count comes out too high. For $1,0.7$ and $a=1.1$ it gives eight components at $3\pi/4$ instead of four. The third kind of move repairs this.

## Open steps

1. Two or more short links at the end, for budgets above $b_0$ of Theorem 1. A link $k$ of the stub other than the last one is useful also below horizontal, until the tip is level with joint $k-1$. Formula (2) then has no analogue. The candidates for a change are poses in which joint $k-1$ and the tip both touch the ceiling, all links before $k$ have one common force $\mu$ and all links from $k$ on have one common force $\nu\ge\mu$. Their number and their type have not been determined. Start with two stub links.
2. The budgets just above $\pi$, where some link may be bent past $\pi$ and come back.
3. A solid design in which a stub of two or more links is tested joint by joint, with the layers stated.
4. A second reading of all proofs here. The step that deserves most care is the claim in Theorem 2 that $G$ has one rest point in each face.

## Sources

[Theorem 1 and Proposition 2 of the first change beyond one pose](fold_beyond.md) are used throughout. The rail argument, the persistence formula and the degree argument are from [the low bridge](fold_budget.md). [Pierce, Constrained Motion Spaces of Robotic Arms](https://arxiv.org/abs/2402.00079) computes the homology of the poses of a planar arm whose endpoint stays on a line or a curve. The other joints are not tested there and motions carry no price. [Farber and Fromm, Homology of planar telescopic linkages](https://arxiv.org/abs/0909.3023) was found in the same search and not read. No earlier result on an arm under a ceiling with a travel budget was found in a short search.
