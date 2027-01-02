# The exact price of a control that fits everything

A carriage must travel from one end to the other. Ordinary controls have to rise and fall on the way, and some combinations of them are forbidden. One extra control fits every legal combination. How expensive may that extra control be before the cheap solutions stop telling the whole story about all solutions? With equal ordinary prices $d$ and carriage price $p$ the answer is $p+3d$, **for every table of forbidden combinations**. Below that price one continuous motion tidies up every play without ever raising its bill. Above it, going there, back and there again becomes affordable before the extra control does, and this adds solutions that no tidying can remove, unless the legal combinations form a contractible complex.

Status: sufficiency below $p+3d$ with one deformation for all budgets, written. Sufficiency at exactly $p+3d$, budget by budget, written. Failure above $p+3d$ for every noncontractible complex, written. The price inequalities for finitely sampled plays are Lean-accepted. A single deformation through all budgets at exactly $p+3d$ is open beyond [mutually exclusive labels](../travel/price_flat.md).

## Setting

This is the chamber of [the earlier theorem](universal_sublevels.md) in other coordinates. Let $F$ be a nonempty finite simplicial complex on the ordinary labels $1,\dots,n$. Let $\star$ be the extra label, allowed together with every face of $F$. Write $q\in[0,1]$ for progress and put

$$
Y=2q-1,\qquad z=(z_1,\dots,z_n),\quad z_i\ge0,\ \operatorname{supp} z\in F,\qquad X=\sum_i z_i,\qquad r=X+|Y|\le1 .
$$

The empty support is allowed. The extra control reads $1-r$, so all readings add up to $1-|Y|=2\min(q,1-q)$. Call $r$ the level. A play $\gamma$ is a continuous path on $[0,1]$ from the bottom pole $z=0,Y=-1$ to the top pole $z=0,Y=1$. Plays carry the uniform topology. Put $P=p/2$ and let $c>0$ be the price of $\star$. The bill is

$$
E(\gamma)=d\sum_i V(z_i)+P\,V(Y)+c\,V(r),
$$

where $V$ is total variation. It may be infinite. Let $P_B$ be the plays with $E\le B$.

For $v\in|F|$ and $0\le\rho\le1$ the canonical play $S(\rho v)$ has $Y=2t-1$ and $z=\rho(1-|Y|)v$. At $\rho=0$ it uses $\star$ alone. Its bill is

$$
L(\rho)=2P+2d\rho+2c(1-\rho).
$$

Let $Y_B$ be the set of canonical plays with bill at most $B$. It is a cone over $|F|$ cut off at a level of $\rho$.

Two bills matter. One visit to the pose where $\star$ stands alone costs $L(0)=p+2c$. Three full traverses without $\star$ cost $\Lambda=3(p+2d)$. The condition $c\le p+3d$ says exactly $L(0)\le\Lambda$.

## Statements

**Theorem 1.** Let $0<c<p+3d$. There is one strong deformation retraction that works for all budgets at once. It fixes every canonical play, never raises the bill of a play above its starting value and ends in canonical plays. In particular $Y_B$ is a strong deformation retract of $P_B$ for every $B$.

**Theorem 2.** Let $c\ge d$ be arbitrary. One such deformation works on all plays with $E<\min(\Lambda,\,p+2c)$. There the affordable plays have the homotopy type of $|F|$ as soon as $B\ge p+2d$. The same holds in the chamber without $\star$ for all $B<3(p+2d)$.

**Theorem 3.** Let $c=p+3d$. Then the inclusion of $Y_B$ in $P_B$ is a homotopy equivalence for every $B$. For every $\varepsilon>0$ there is one strong deformation retraction on all plays that ends at a canonical play within the original bill and never exceeds the original bill by more than $\varepsilon$ on the way.

**Theorem 4.** Let $c>p+3d$ and let $|F|$ not be contractible. At $B=\Lambda$ the inclusion of $Y_B$ in $P_B$ is not a homotopy equivalence.

So for every noncontractible $F$ the exact threshold for agreement at all budgets is $c\le p+3d$.

**The square.** Let four labels sit in a cycle, where neighbors may overlap and opposite ones may not, with $p=d=1$. The threshold is $c=4$. For $1<c\le4$ the play space is empty below budget 3, a circle up to homotopy from 3 until just below $1+2c$, and contractible from there on. For $c>4$ the plays within budget 9 contain a two-dimensional homology class made from the torus of trips "out by $u$, back by 1, out by $w$", which the circle of canonical plays does not contain.

For $n$ isolated labels this agrees with the threshold $p+2d_1+d_2$ found [earlier](../travel/price_flat.md#any-number-of-mutually-exclusive-labels). Theorem 2 raises the guaranteed window $p+4d$ of [the arbitrary-complex regime](universal_sublevels.md#the-chamber-and-the-theorem) to $3p+6d$ when ordinary prices are equal. Switching completely from one label to another at the middle costs only $p+4d$. It therefore never creates a new type of solution by itself.

## Why equal prices help

Look at the poses with $r=1$, where $\star$ is at zero. They form the suspension of $|F|$ with poles at the two ends. Give this space the length $d\sum|dz_i|+P|dY|$. A pose other than a pole has a label $z/X\in|F|$.

**Spokes.** Let $x$ be a pose with $r=1$ other than the top pole, at height $Y=\eta$. Moving from the bottom pole to $x$ with constant label and increasing $Y$ has length $(P+d)(1+\eta)$. No path from the bottom pole to $x$ is shorter. Indeed $V(Y)\ge1+\eta$. If $\eta\le0$ then $\sum V(z_i)\ge X(x)=1+\eta$. If $\eta>0$ the path crosses $Y=0$, where $X=1$, so $\sum V(z_i)\ge1+(1-X(x))=1+\eta$. The spoke depends continuously on $x$ away from the top pole. The top pole has a symmetric statement.

Here the equality of ordinary prices is used. With unequal prices a constant label need not be shortest.

## Pressing a play onto an inner diamond

Let $R=\min_t r(t)$. At each time put

$$
z^R=\frac{(R-|Y|)_+}{X}\,z,\qquad Y^R=\max(-R,\min(R,Y)),
$$

with $z^R=0$ when $X=0$. Since $X\ge R-|Y|$, the factor is at most one. This is continuous in the play and in time, including where $X$ tends to zero, because the size of $z^R$ is $(R-|Y|)_+$. The pressed pose lies on the diamond of level exactly $R$. Supply the missing approach and exit by the monotone terms

$$
A(t)=\Big(\min_{s\le t}(-Y(s))-R\Big)_+,\qquad D(t)=\Big(\min_{s\ge t}Y(s)-R\Big)_+ .
$$

The pressed play is $\gamma^R=(z^R,\;Y^R-A+D)$. It has level $R+A+D$.

**Lemma 1 (increments).** For two poses $a,b$ of level at least $R$,

$$
\sum_i|z^R_i(a)-z^R_i(b)|\ \le\ \sum_i|z_i(a)-z_i(b)|+|r(a)-r(b)| .
$$

*Proof.* Write $X'=(R-|Y|)_+$ for the size of $z^R$. If $X'(a)=0$ then $|Y(a)|\ge R$. The left side is $X'(b)$. If this is positive it equals $R-|Y(b)|\le|Y(a)|-|Y(b)|=(r(a)-r(b))-(X(a)-X(b))$, which is at most the right side. The case $X'(b)=0$ is symmetric. Otherwise $X=X'+e$ with $e=r-R\ge0$ at both poses. Let $g=X'(a)/X(a)\le1$ and $g'=X'(b)/X(b)$. Then $z^R(a)-z^R(b)=g\,(z(a)-z(b))+(g-g')\,z(b)$, and the last term has size

$$
|gX(b)-X'(b)|=\big|(1-g)(X(a)-X(b))-(e(a)-e(b))\big| .
$$

This is at most $(1-g)\sum_i|z_i(a)-z_i(b)|+|r(a)-r(b)|$. Add the two parts. $\square$

**Lemma 2 (bill of the pressed play).** If $c\ge d$ then $E(\gamma^R)\le E(\gamma)$. If $\mathcal A$ denotes the length of $(z^R,Y^R)$, then $E(\gamma^R)=\mathcal A+2(P+c)(1-R)$.

*Proof.* Let $t_1,t_2$ be the first and last times with $|Y|=R$. Before $t_1$ the vector $z^R$ is zero. The original play has on this stretch $\sum V(z_i)\ge X(t_1)$ and $V(r)\ge1-r(t_1)=1-R-X(t_1)$, together at least $1-R$. The same holds after $t_2$. Lemma 1 covers the time between. Hence

$$
\sum V(z^R_i)+2(1-R)\le\sum V(z_i)+V(r).
$$

Also $V(r)\ge2(1-R)$, since $r$ starts and ends at one and reaches $R$. Multiply the first inequality by $d$ and the second by $c-d\ge0$ and add. This gives $d\sum V(z_i^R)+2c(1-R)\le d\sum V(z_i)+cV(r)$. Clipping splits the variation of $Y$ exactly. The part removed starts at $-(1-R)$, ends at $1-R$ and passes zero, so $V(Y^R)\le V(Y)-2(1-R)$. The terms $A$ and $D$ have variation $1-R$ each. They are positive only while $(z^R,Y^R)$ rests at a pole of the inner diamond, so all these variations add exactly. $\square$

**Why the level must help to pay.** For exclusive labels a fixed map presses each pose onto the diamond without ever lengthening $d\sum|dz_i|+P|dY|$. Three overlapping labels rule this out for all positive prices. Suppose such a map fixes the diamond. Take a pose $z$ on it with all three readings positive and $0<|Y|<R$. Let $b$ be $z$ with reading 1 raised by a small $\epsilon$. The poses $z$, $z+\epsilon(e_1-e_2)$ and $z+\epsilon(e_1-e_3)$ lie on the diamond, each at charged distance $d\epsilon$ from $b$. Let the image of $b$ be $z+w$ with its own height. The height then differs from $Y$ by $|\sum w_i|$. Adding the last two bounds gives $2|w_1-\epsilon|+2\epsilon+2(P/d)|\sum w_i|\le2\epsilon$, so $w_1=\epsilon$ and $w_2+w_3=-\epsilon$. Then $\sum|w_i|\ge2\epsilon$, against the first bound. Lemma 1 therefore charges the change of level as well, and $c\ge d$ pays for it.

For $R>0$ the path $u=(z^R,Y^R)/R$ lies in the suspension of $|F|$ at level one and has length $\mathcal A/R$. Shrinking it to another radius $T$ gives the bill

$$
G(T)=T\,\frac{\mathcal A}{R}+2(P+c)(1-T). \tag{1}
$$

**Lemma 3 (near turns are expensive).** Define the offset

$$
k=\min_{s\le t}\ \max\big(|z^R(s)|+(Y^R(s))_-,\ |z^R(t)|+(Y^R(t))_+\big)\in[0,R],
$$

where $|\cdot|$ is the sum of the coordinates. If $k<R$ then $\mathcal A\ge(P+d)(6R-4k)$.

*Proof.* Taking $s=t$ shows $k\le R$. Choose $s\le t$ attaining the minimum. All poses of the path have level $R$. If $Y^R(s)\le0$ the first entry would be $R$. So $Y^R(s)>0$, $|z^R(s)|=a\le k$ and $Y^R(s)=R-a$. In the same way $|z^R(t)|=b\le k$ and $Y^R(t)=-(R-b)$, and $s<t$. The values $-R,\,R-a,\,-(R-b),\,R$ of $Y^R$ give variation at least $6R-2a-2b$. Between them the path meets $Y^R=0$ three times, where $|z^R|=R$. The values $0,R,a,R,b,R,0$ of $|z^R|$ give at least $6R-2a-2b$ again. $\square$

The offset is zero exactly when the pressed play visits the top of its diamond and later the bottom, or when $R=0$. It is continuous in $\gamma$.

## The deformation

Assume $d\le c<2P+3d$. For $c\le2d$ the [earlier theorem](universal_sublevels.md#the-chamber-and-the-theorem) already proves Theorem 1, and its proof includes $c<d$. Define

$$
\kappa=\frac{2P+3d-c}{2(P+d)}\in(0,1],\qquad T=\min(R,\;k/\kappa).
$$

**Stage A.** Interpolate linearly at each time from $\gamma$ to $\gamma^R$. The two poses share a closed half $\pm Y\ge0$ and the support only shrinks. On a common half and face the level is an affine function, so all constraints persist and the bill is convex along the interpolation. It stays at most $E(\gamma)$ by Lemma 2.

**Stage B.** This stage lowers the radius from $R$ to $T$. Put $s=R-T$. First replace time by the clock $t\mapsto\max(0,\min(1,(3t-s)/(3-2s)))$, interpolating linearly from the identity. The play now waits at each pole for time $s/3$. Then lower the radius to $T'=R-hs$ for $h$ from zero to one. At radius $T'$ use $T'u$ after the clock. To the approach term add $h(s-3t)_+$, and to the exit term its mirror image. The additions live in the waiting time, so the level is monotone on both sides and the bill is $G(T')$ from (1).

If $T<R$ then $k<\kappa R$. Lemma 3 gives $\mathcal A/R\ge(P+d)(6-4\kappa)=2(P+c)$, so lowering the radius does not raise the bill. If $T=R$ nothing happens. The stage is continuous at $R=0$ because everything it changes has size at most $s\le R$.

**Stage C.** Now $T>0$ exactly when $k>0$. Write $\tilde u$ for $u$ after the clock of Stage B. This stage straightens $\tilde u$ at radius $T$.

1. Let $\alpha(t)$ be the minimum over times $s\le t$ of the first entry in the definition of $k$ along $\tilde u$. Let $\beta(t)$ be the minimum over times $s\ge t$ of the second. Then $\alpha$ is nonincreasing and vanishes at the end, and $\beta$ is nondecreasing and vanishes at the start. Since $k>0$, no zero of the first entry is followed by a zero of the second. So $\alpha\beta>0$ on a nonempty open interval. Let $\tau$ be the mean of $t$ with weight $\alpha\beta$. It depends continuously on the play. By construction $\tilde u$ avoids the top pole on $[0,\tau]$ and the bottom pole on $[\tau,1]$.
2. Keep only the radial motion before time $(1-T)/2$ and after $(1+T)/2$ by interpolating the approach term to its minimum with $(1-T-2t)_+$ and the exit term symmetrically. Then run $\tilde u$ inside the middle interval of width $T$ by interpolating its clock from the identity to the linear one. Where the approach term is positive, $\tilde u$ has been at the bottom pole at all earlier times, and the clock only moves to earlier times there. The exit side is symmetric. So the two kinds of motion never oppose each other and the bill is unchanged.
3. For $v\in[0,1]$ keep $\tilde u$ on $[v\tau,\,1-v(1-\tau)]$. Replace the part before by the spoke from the bottom pole to $\tilde u(v\tau)$, and the part after by the spoke to the top pole, each with $Y$ linear in time. Spokes are shortest, so the length never increases with $v$. At $v=1$ the path has the constant label $\theta$ of $\tilde u(\tau)$. Interpolate its monotone height to $2t-1$.
4. Interpolate the radial terms to $(1-T-2t)_+$ and its mirror image. Then interpolate linearly at each time to $S(T\theta)$. Both plays cross $Y=0$ at time $1/2$, have the same label and the same bill $L(T)$.

Each step has bill at most $G(T)\le E(\gamma)$. In all steps the part that depends on $\tilde u$ has size at most $T$. The radial parts depend continuously on the play also at $T=0$, where the steps act only on them. Hence the whole homotopy $H$ is continuous, also where $k$ tends to zero and $\tau$ loses its meaning. At $k=0$ it ends at $S(0)$.

So $H$ ends in canonical plays and respects every bill. It fixes $S(0)$ throughout. For a canonical play $S(\rho v)$ with $\rho>0$ one has $R=k=T=\rho$ and $\tau=1/2$ by symmetry, and $H$ returns to $S(\rho v)$ at the end. On the way the label stays $v$ and $Y$ keeps the sign of $2t-1$ at each time.

## Keeping canonical plays fixed

The homotopy $H$ moves canonical plays for a while. The device used for [exclusive labels](../travel/price_flat.md#fixing-the-canonical-paths-throughout) repairs this. Put

$$
P_-(t)=\min_{s\le t}|Y(s)|,\quad P_+(t)=\min_{s\ge t}|Y(s)|,\quad
y_i=\min_t\big(z_i+P_-+P_+\big),\quad m=\sum_iy_i,
$$

$$
v_i(t)=\min\!\big(y_i,\min_{s\ge t}(z_i+P_+)(s)\big)+\min\!\big(y_i,\min_{s\le t}(z_i+P_-)(s)\big)-y_i .
$$

Let $t_-\le t_+$ be the first and last zeros of $Y$. Up to $t_-$ the second minimum equals $y_i$, because $P_+$ vanishes there, and the first is at most $z_i(t)$. After $t_+$ the roles are exchanged. Between them both equal $y_i\le z_i(t)$. So $0\le v\le z$, and every $v_i$ rises from zero to $y_i$ up to $t_-$, rests, and falls from $t_+$ on.

Where $m>0$ put $\hat y=y/m\in|F|$. Let $G$ interpolate $\gamma$ linearly to the play

$$
\big(Rv/m,\ \operatorname{sign}(Y)\,(1-|v|/m)\big).
$$

Then replace $v$ by $|v|\hat y$, and then the height by $2t-1$ with $z=R(1-|Y|)\hat y$. All steps stay in common halves and faces. The first target has nondecreasing height, and each reading rises once and falls once. Its bill is $L(R)$, and the last two steps keep that bill. Finally $E(\gamma)\ge L(R)$, because $\gamma$ crosses $Y=0$ with $X\ge R$. Therefore $G$ never exceeds $E(\gamma)$. It ends at $S(g)$ with $g=R\hat y$. On a canonical play the formulas give $v=z$, so $G$ fixes it.

Let $e$ be the uniform distance from $\gamma$ to $S(g)$, using the sum of absolute differences of $z$ and $Y$. For $m>0$ let $\chi=1$ when $e\le m^2$, $\chi=0$ when $e\ge2m^2$, linear in $e/m^2$ between, and $\nu=(1-e/m^2)_+$. For $m=0$ put both to zero. First run $G$ up to fraction $\chi$, which gives a play $\beta$. Then run $(1-\nu)H(\beta,\cdot)+\nu S(g)$. If $\nu>0$ then $\beta=S(g)$ is canonical. Its trace under $H$ stays in common halves and faces with $S(g)$, so convexity bounds the bill.

The only doubtful points for continuity have $m\to0$. If the limit is not $S(0)$, then $\chi=0$ nearby. Let the limit be $S(0)$ and $\chi>0$. Running minima are nonexpansive. So $|v-v'|$ and $|m-m'|$ are at most a constant $C_n$ times $e\le2m^2$, where primes refer to $S(g)$ and $m'=R$. Thus $|v|/m$ differs from $1-|2t-1|$ by $O(m)$, and the whole trace of $G$ tends to $S(0)$, which $H$ fixes. This proves Theorem 1. $\square$

## The remaining cases

**Theorem 2.** Suppose $c\ge d$ and $E(\gamma)<\min(\Lambda,p+2c)$. If $R=0$ then $E\ge L(0)=p+2c$ by Lemma 2. If $R>0$ and $k=0$ then Lemma 3 gives $\mathcal A\ge6(P+d)R=\Lambda R$, so $E\ge R\Lambda+(1-R)L(0)$. Both are excluded, hence $k>0$. Run Stages A and C with $T=R$ and the same correction for canonical plays. Nothing else used the upper bound on $c$. Without $\star$ every play has $R=1$, and Stage C.3 alone suffices. It fixes canonical plays. For $p+2d\le B<p+2c$ the set $Y_B$ is $|F|$ times an interval of values of $\rho$ ending at one.

**Theorem 3.** At $c=2P+3d$ one has $L(0)=\Lambda$. For $B<\Lambda$ use Theorem 2. Let $B\ge\Lambda$. Then $Y_B$ is the whole cone and contractible. Contract $P_B$ by Stage A, then Stage B with $T=0$, then straightening the height to $2t-1$. By (1) the bill at each radius is at most the larger of $E(\gamma)$ and $L(0)$, hence at most $B$. Both spaces are contractible, so the inclusion is an equivalence. For the last statement run the proof of Theorem 1 with any $\kappa\in(0,1]$ in place of zero. In Stage B the bill rises by at most

$$
(R-T)\big(2(P+c)-\mathcal A/R\big)\le(R-T)\cdot4(P+d)k/R\le4(P+d)\kappa ,
$$

since $k<\kappa R$ whenever that stage acts. The final radius satisfies $T\ge k$. If $k<R$ then $L(T)\le L(k)=6(P+d)-4(P+d)k\le E(\gamma)$, by Lemma 3 and the exact form of $E(\gamma^R)$. If $k=R$ then $T=R$ and $L(R)\le E(\gamma)$.

**Theorem 4.** Let $c>p+3d$ and $B=\Lambda<p+2c$. No play in $P_B$ reaches the pose $z=0,Y=0$, which would cost at least $L(0)$. Dividing a pose by its level maps $P_B$ to the space $Q$ of paths from pole to pole in the suspension $\Sigma|F|$. The canonical labels form $|F|$ times an interval. Suppose the inclusion $j:|F|\to P_B$ is a homotopy equivalence. For $u,x,w\in|F|$ let $N(u,x,w)$ go up with label $u$, down with $x$ and up with $w$. It costs exactly $\Lambda$, so $N$ maps $|F|^3$ continuously into $P_B$.

*Disconnected $F$.* Take $x$ and $u$ in different components. Closing each path by the reversed trip with label $x$ gives elements of $\pi_1(\Sigma|F|)$, a free group with one generator for each component other than that of $x$. Canonical plays give the generators and the identity. The play $N(u,x,u)$ gives the square of a generator. So $j$ misses a component.

*Connected $F$ with nonzero reduced homology over some field.* Fix $x$ and close paths as before, so $Q\simeq\Omega\Sigma|F|$. By the Bott-Samelson theorem the homology of this loop space is the tensor algebra on $\tilde H_*(|F|)$, and $|F|$ contributes the scalars and the generators. The map $(u,w)\mapsto N(u,x,w)$ becomes the product of two such loops. For a nonzero class $h$ of positive degree it sends $h\times h$ to $h\otimes h\ne0$, of tensor degree two. If $j$ were an equivalence, everything coming from $P_B$ would lie in tensor degrees zero and one.

*Connected $F$ with no reduced homology over any field.* Then $|F|$ has no reduced integral homology. Let $\mu:|F|^2\to|F|$ be $(u,w)\mapsto N(u,x,w)$ followed by a homotopy inverse of $j$. In $N(x,x,w)$ shorten the initial trip up and down with label $x$ until it disappears. The bill only falls, so $\mu(x,\cdot)$ is homotopic to the identity. In the same way $\mu(\cdot,x)$ is. Thus $|F|$ is an H-space and its fundamental group is abelian. That group equals the first homology, which is zero. A simply connected complex without reduced homology is contractible, against the assumption. $\square$

## What was checked by program and by Lean

[InnerDiamond.lean](../../proofs/InnerDiamond.lean) covers finitely sampled plays with any number of labels, in integers after clearing denominators. `step` is Lemma 1. `pressed_play` is the summed inequality in the proof of Lemma 2, for samples that contain the first and last visits to $|Y|=R$. `pressed_price` turns it into the bill. `lower_radius` shows that lowering the radius is free, taking the conclusion of Lemma 3 as an input. `three_before_center` compares the two critical bills. Lemma 3 itself, continuity, the spokes, the passage to arbitrary continuous plays and Theorem 4 are not in Lean.

[The exact rational checks](../../lab/test_inner_cut.py) run in about ten seconds. They take 720 sampled plays on the square, on the boundary of a tetrahedron and on a path of three edges, each with four price lists. They also take 15 three-traverse plays on the square with turns cut short, each at three prices just below the threshold. They test Stage A at five fractions, Lemmas 2 and 3, the radius change, the prefix and suffix replacements at the first, middle and last valid cut, and the local correction. Every intermediate bill stayed within the original one. These are finite tests of the formulas and do not replace the proofs.

## What is still open

- One deformation through all budgets at exactly $c=p+3d$ when labels may overlap. The difficulty is local. Three traverses with label $v_1$ out, $v_2$ back and $v_3$ out cost exactly $\Lambda$. A turn just short of the pole saves an amount proportional to the offset $k$. Stage B needs $2(P+c)-\mathcal A/R\le0$ and at equality this can be as large as $4(P+d)k/R$. Stage C has no continuous cut as $k$ tends to zero. A homotopy that shrinks the radius while keeping the absolute offset would suffice. For exclusive labels such turns cannot be shared between two labels and no problem arises.
- Contractible $F$ with $c>p+3d$. If some ordinary label fits every face of $F$, all positive $c$ work. To see this, apply the earlier theorem with that ordinary label as the compatible one when $c\ge d$, and with $\star$ when $c<d$. For other contractible complexes necessity is not decided.
- Unequal ordinary prices with overlapping labels. Constant labels are then no longer shortest from the pole, so Stage C fails as written.

## Sources

The chamber, the earlier regimes and the first counterexample are in [universal_sublevels.md](universal_sublevels.md). The exclusive-label theorem and the local correction are in [price_flat.md](../travel/price_flat.md). The homotopy equivalence between the James construction and loops on a suspension of a connected space is stated in the [nLab entry on the James construction](https://ncatlab.org/nlab/show/James+construction). The tensor algebra statement is the Bott-Samelson theorem, as quoted in the introduction of [Grbic, Theriault and Wu](https://arxiv.org/abs/1011.1414). [Paths of the directed suspension](https://arxiv.org/abs/1607.00546) identifies directed loops on suitable directed suspensions with the James construction, without a length or price filtration. Three traverses as the first place where new classes appear is also the pattern for geodesics between opposite points of a round sphere. No earlier result for the priced chamber was found in a short search.
