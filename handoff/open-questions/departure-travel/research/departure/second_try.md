# A second try at the exit adds nothing at first

On the [one-exit slider stack](../spaces/slider_stack.md) a player with three units of extra travel can go halfway into the exit, come all the way back to the slider and try again. Does this freedom create families of plays that were not there before? **No. At extra allowance three the space of all affordable plays is contractible, for every finite stack, and it stays contractible for a definite stretch above three.** It does not stay so forever. In one explicit stack a loop of plays that cannot be shrunk appears at allowance eight, the first price at which a player can reach the far end, return to the slider and go again.

This answers the case left open in [When the slider accounts for every family of plays](slider_escape.md), whose model and notation are used throughout.

Status:
* Theorem 1, the homotopy type from zero through three and just above: written.
* Theorem 2, every family dies soon for allowances below eight: written.
* Theorem 3, a loop at allowance eight in one stack: written.
* Proposition 4, where the method stops: written.
* The inequalities `gap_price`, `far_price` and `early_turn` in [SecondTry.lean](../../proofs/SecondTry.lean): Lean-accepted. They cover the two arithmetic steps marked below. Continuity, topology and the reduction of paths to these inequalities are not in Lean.

## Statements

The stack has preset $0<\theta\le1$, label complex $F$ with reading $f$, and requests $i$ with allowance intervals $[s_i,t_i)$, where $t_i\le2\theta$. Its cones run from $b_i=\theta-t_i/2$ to $a_i=\theta-s_i/2$. The **marks** are $0$, $1$ and all $a_i,b_i$. The space $P_e$ consists of all plays of price at most $5+e$, and $U_e\subset P_e$ of those that never visit $q=0$ after visiting $q=1/2$. Put $Y_e=\{u\in F:2|f(u)-\theta|\le e\}$ and let $S$ send a label to its canonical play.

Let $\tau$ be the smallest positive number among all births $s_i$ and deaths $t_i$. If there are no requests put $\tau=2\theta$. Equivalently $\tau/2$ is the distance from $\theta$ down to the next lower mark.

**Theorem 1.** For $0\le e<3+\tau$ the inclusion $U_e\subset P_e$ and the map $S:Y_e\to P_e$ are homotopy equivalences. For $2\le e<3+\tau$, in particular at $e=3$, the space $P_e$ is contractible.

For one cone with interval $[s,t)$ the stretch reaches $3+s$ if $s>0$ and $3+t$ if $s=0$. In the two-point example with preset one and interval $[0,2)$, the whole play space is contractible for every total budget from seven up to ten excluded.

**Theorem 2.** Let $3\le e<8$ and let $e'$ satisfy $e'>e+\tfrac25(e-3)$ or $e'\ge e+2\max(\theta,1-\theta)$. Then the inclusion $P_e\subset P_{e'}$ is homotopic to a constant map. So every reduced homology class present at $e$ has vanished at $e'$.

**Theorem 3.** Take $\theta=1$, one request for two points on $[0,2)$ and three requests for a single point on $[0,2-2x_j)$ with $1>x_1>x_2>x_3>0$ and $x_2<1/2$. For example take $x=(3/4,1/4,1/8)$. Then $H_1(P_8;\mathbb Z)$ maps onto $\mathbb Z$, and there is $\varepsilon>0$ such that the same class is still nonzero in $P_{8+\varepsilon}$.

A single point asks for no family at all. It only places a mark on the spine. Thus three marks along one arm of the two-point puzzle already produce the loop at eight.

## What the returning plays look like at three

At $e=3$ a play that returns from $q=1/2$ to $q=0$ has no slack. Its first attempt rises to a midpoint label $u_1$ and falls back, its second attempt passes a midpoint label $u_2$, the reading is $\theta$ all along the lower half, and every coordinate moves monotonically on each of the three stretches of progress. So the added family is indexed by pairs $(u_1,u_2)$ of labels at reading $\theta$. These pairs can form a space with much topology, for instance $L\times L$ for a cone on $L$ whose base lies at the preset. Each pair can be reached from below by lowering the top of the first attempt, whatever $u_1$ is. Theorem 1 says that this can be arranged for all pairs and all nearby plays at once within the same budget. The family is therefore glued on without changing the homotopy type.

A direct way to lower the first attempt is to keep its labels and shrink its progress. This fails for some presets. If the label changes while the first attempt goes slightly past the midpoint and comes back, then shrinking first costs more and only later costs less, and a nearby play without slack cannot pay. The proof below replaces the first attempt from its beginning by shortest paths, which never costs more. Everything depends on choosing those shortest paths continuously.

## Price of visiting a pose past halfway

Write a pose with $0<q<1$ as $(q,u)$ with $u\in F$, and $w=2\min(q,1-q)$. For $q>1/2$ put $q=1/2+\eta$, so $w=1-2\eta$.

Let a path go from the start to $(q,u)$ with $q>1/2$ and let $v\in F$ be its label at the last midpoint before the end. Put $d=\sum_i\max(0,wu_i-v_i)$. The entrance costs at least one, progress $1/2+\eta$, the label coordinates $1+|v-wu|_1=1+2\eta+2d$, and the slider at least $2|f(v)-\theta|$ before the midpoint and the lost mass $2\eta$ after it. The price is at least

$$
\tfrac52+5\eta+2\bigl(d+|f(v)-\theta|\bigr)\ \ge\ \tfrac52+5\eta+2\omega(q,u),
\qquad \omega(q,u)=\min_{v\in F}\bigl(d+|f(v)-\theta|\bigr). \tag{1}
$$

If the path later comes down to $q=m<1/2$ and then finishes, the rest costs at least $\tfrac{11}2+5\eta-6m$. This is the sum of $3/2+\eta-2m$ for progress, $3+2\eta-4m$ for the label mass, which rises to one, falls to $2m$, rises to one and falls to zero, and $1+2\eta$ for the slider mass. The whole play has extra travel

$$
e\ \ge\ 3+10\eta+2\omega(q,u)-6m. \tag{2}
$$

If it reaches $q=1$ before coming down to $m$, the same count gives $e\ge8-6m$.

## A continuous choice of shortest prefix

Let $g=\tau/2$ and let $\theta-g$ be the next lower mark. The next paragraphs define a set $D$ of poses with $q>1/2$ and for each of them a midpoint label $v$ with $d=0$ and $|f(v)-\theta|=\omega(q,u)$.

**The preset is a mark.** Then no simplex of $F$ has vertices on both sides of the level $\theta$, and the only part of $F$ above $\theta$ is the edge from $\theta$ to $1$. Let $D$ consist of the poses whose label lies on that closed edge or has positive weight on vertices at reading $\theta$. Let $T(u)$ be the vertex $\theta$ of the spine in the first case, and in the second the restriction of $u$ to the vertices at reading $\theta$, divided by its total weight. The two rules agree where both apply, and $T$ is continuous. Take $v=wu+(1-w)T(u)$. It lies in a simplex with $u$, it has $d=0$, and $|f(v)-\theta|=w|f(u)-\theta|$.

This is optimal. Let $v'$ be any label and suppose $f(u)\le\theta$. If $v'$ has no vertex above $\theta$, then $\theta-f(v')=\sum_i v'_i(\theta-f_i)$ and $v'_i\ge wu_i-\max(0,wu_i-v'_i)$. As $0\le\theta-f_i\le1$, this gives $w(\theta-f(u))\le(\theta-f(v'))+d$, which is `gap_price`. If $v'$ has a vertex above $\theta$, it has no vertex below, and the missing mass alone gives the bound, which is `far_price`. The case $f(u)\ge\theta$ is symmetric. The argument did not use $u\in D$, so

$$
\omega(q,u)=w|f(u)-\theta|\ \text{ on }D,\qquad \omega(q,u)\ge w|f(u)-\theta|\ \text{ everywhere.}
$$

**The preset is not a mark.** Then $\theta$ is inside the spine edge from $\theta-g$ to $1$, and every other part of $F$ has reading at most $\theta-g$ and meets this edge only in its lower vertex. Let $D$ consist of the poses with label on the closed edge. With $s=\theta-g$ the labels $wu+(1-w)u'$ for $u'$ on the edge have exactly the readings in $B=[wf(u)+(1-w)s,\ wf(u)+(1-w)]$. Let $v$ be the one whose reading is nearest to $\theta$. It depends continuously on $(q,u)$. To see that it is optimal let $v'$ be any label. If $v'$ is on the edge and its reading lies outside $B$ by an amount $j$, then one end weight of $v'$ falls short of that of $wu$ by at least $j$, so $d\ge j$. If $v'$ is not on the edge, it has no weight on vertex $1$, so $d\ge wu_1\ge w(f(u)-s)$, which is at least the distance from $\theta$ to $B$ if $\theta$ lies below $B$. If $\theta$ lies above $B$, then $|f(v')-\theta|\ge\theta-s$ is at least that distance.

**The prefix.** For a pose $x$ with $q\le1/2$ let $\Gamma(x)$ be the straight approach, the straight slide to the reading of $x$ and the radial exit at the constant label of $x$. Its price is $1+2|f(u)-\theta|+3q$, which is least possible. At $q=0$ the last piece is empty and no label is needed. On the entrance $\Gamma(x)$ is the straight part of the approach. For $x\in D$ let $\Gamma(x)$ be the straight approach, the slide to $f(v)$, the radial exit to $(1/2,v)$ and the straight line in $(q,z,h,k)$ from there to $x$. That line is legal because $v$ and $u$ share a simplex and the equations of the upper half are linear there. Both $z$ and $(h,k)$ decrease in every coordinate along it, because $v\ge wu$. So the price is exactly $\frac52+5\eta+2\omega(q,u)$ and $\Gamma(x)$ is a shortest path. As $q$ decreases to $1/2$, $v-u$ tends to zero, uniformly even where $T$ is not defined at the limit. With fixed time slots for the pieces, $\Gamma$ is continuous on $\{q\le1/2\}\cup D$. Progress never decreases along $\Gamma(x)$.

**Poses outside $D$ are expensive.** Suppose a play is at $x\notin D$ with $q>1/2$ at some time and comes down to $q=m<1/2$ later. Then $e\ge3+\tau-6m$.

*Proof.* If the play reaches $q=1$ before coming down to $m$, then $e\ge8-6m$ and $\tau\le2$. Otherwise suppose first that $\theta$ is a mark. All vertices in the support of $u$ have reading at most $\theta-g$, so $\omega\ge wg=(1-2\eta)g$ and (2) gives $e\ge3+2g+(10-4g)\eta-6m$. Here $g\le1$. Now suppose $\theta$ is not a mark. If the label at the last midpoint before $x$ is not inside the edge from $s$ to $1$, its reading is at most $s$ and the term $|f(v)-\theta|$ in (1) is at least $g$. Otherwise the label leaves the edge through the vertex $s$ at a time with $q\ge1/2$. Apply (1) and (2) at that time. For every label $v'$ the reading satisfies $f(v')\le ws+(1-w)+d$, hence $d+|f(v')-\theta|\ge g-2\eta(1-s)$, and $e\ge3+2g+6\eta-6m$. $\square$

## Proof of Theorem 1

For $e<3$ the two spaces $U_e$ and $P_e$ are equal and the theorem is in the [earlier note](slider_escape.md#the-exact-one-exit-statement). Let $3\le e<3+\tau$ and choose $\nu>0$ with $6\nu<3+\tau-e$. Then $\nu<1/3$. For a play $\gamma$ with progress $q$ put

$$
N(t)=\min_{r\ge t}q(r),\qquad c(\gamma)=\int_0^1\max\bigl(0,1-N(t)/\nu\bigr)\,dt .
$$

Both depend continuously on $\gamma$ in the uniform topology. $N$ does not decrease, $N(0)=0$ and $N(1)=1$. Let $T$ be the last time with $q=0$. The integrand is one up to $T$, strictly between zero and one just after $T$, and zero from the first time with $N\ge\nu$ on. Therefore

$$
0<N(c)<\nu,\qquad q>0\ \text{ on }[c,1]. \tag{3}
$$

For $t\le c$ we have $N(t)<\nu$, so the play comes below $\nu$ at or after $t$. If $q(t)>1/2$, the last paragraph of the previous section and the choice of $\nu$ show that $\gamma(t)\in D$.

For $0\le t\le c$ let $\gamma_t$ be $\Gamma(\gamma(t))$ followed by $\gamma$ on $[t,1]$. This is defined and continuous, and its price is at most that of $\gamma$ since $\Gamma(\gamma(t))$ is a shortest path. Place the prefix in the first half of the time interval and the rest, rescaled, in the second half. At $t=0$ the prefix is a wait. That schedule is connected to the original one by the clocks that interpolate the identity and $s\mapsto\max(0,2s-1)$. Running $t$ from $0$ to $c(\gamma)$ gives a homotopy of $P_e$ that starts at the identity.

At its end every play lies in $U_e$: the prefix $\Gamma(\gamma(c))$ has nondecreasing progress, and by (3) the rest has $q>0$. Moreover a play of $U_e$ stays in $U_e$ throughout. Indeed if $\gamma_t$ visited $q=0$ after $q=1/2$, the visit to zero would belong to $\gamma$ at some time $r\ge t$. If $\gamma_t$ was halfway already in its prefix, then $q(t)\ge1/2$, and otherwise $\gamma$ itself was halfway between $t$ and $r$. Both contradict $\gamma\in U_e$. So the inclusion $U_e\subset P_e$ is a homotopy equivalence, with the end map of the homotopy as inverse. By the earlier note $S:Y_e\to U_e$ is a homotopy equivalence. For $e\ge2$ all labels are in $Y_e$, so $Y_e=F$, which is contractible. $\square$

## Proof of Theorem 2

Use the radial prefix $\widehat\Gamma$ at every pose with $q<1$: the straight approach, the slide to $f(u)$ and the whole exit at constant label $u$. It is continuous wherever $q<1$. At $q=1/2+\eta$ it costs $\frac52+5\eta+2|f(u)-\theta|$. The excess over the cheapest path is at most $2(|f(u)-\theta|-\omega)$. Every label $v$ in (1) satisfies $wf(u)-d\le f(v)\le wf(u)+(1-w)+d$. So $\omega$ is at least the distance from $\theta$ to $[wf(u),wf(u)+1-w]$, and

$$
2\bigl(|f(u)-\theta|-\omega\bigr)\ \le\ 2(1-w)\max(f(u),1-f(u))\ \le\ 4\eta .
$$

Choose $\nu<1/2$ with $6\nu<8-e$ and define $c$ as before. For $t\le c$ the play comes below $\nu$ later, so $q(t)<1$, and $10\eta\le e-3+6\nu$ by (2). Replacing the prefix by $\widehat\Gamma(\gamma(t))$ for $t$ from $0$ to $c$ moves $P_e$ inside $P_{e''}$ into $U_{e''}$, where

$$
e''=e+\min\bigl(\tfrac25(e-3+6\nu),\ 2\max(\theta,1-\theta)\bigr).
$$

For small $\nu$ this is at most $e'$. As $U_{e'}$ is contractible, the inclusion is homotopic to a constant. $\square$

## Proof of Theorem 3

Here $F$ is a path. Its vertices are the apex $A$ at reading $0$, the spine vertices $p_3,p_2,p_1$ at readings $x_3,x_2,x_1$, the spine top $v$ at reading $1$, and the second point $c$ at reading $1$, which one edge joins to $A$. Only the spine side is subdivided.

**Plays without slack.** A play that reaches $q=1$, returns to $q=0$ and finishes costs at least $13$: one for the entrance, three for progress, six for the label mass and three for the slider mass. If it costs exactly $13$, then on each of the three stretches progress is monotone and all coordinates are monotone on each side of the midpoint. In particular the reading is constant while $q\le1/2$. So the first midpoint label has reading one and is $v$ or $c$. The second and the third, $u_2$ and $u_3$, have a common reading $\varrho$, which is the reading at the intermediate visit to the slider. Let $W$ be the set of such plays in $P_8$ with first label $v$, with $0<\varrho<x_3$, with $u_2$ on the edge $Ap_3$ and with $u_3$ on the edge $Ac$.

The function

$$
\bar\varrho(\gamma)=\min_{t_1\le t}\bigl(h(t)+10(1-q(t_1))+10q(t)\bigr)
$$

is continuous on the space of all plays, does not change under a change of clock, and equals $\varrho$ on $W$. Taking $t_1$ at the far end and $t$ at the intermediate visit gives $\varrho$. All other choices give at least $\varrho$, because $h=\varrho$ whenever $q\le1/2$ after the far end was reached, and the other terms exceed one in the remaining cases.

**Claim.** Let $R=[\varrho_1,\varrho_2]\subset(0,x_3)$ with $\varrho_1<\varrho_2$ and $W_R=\{\gamma\in W:\varrho\in R\}$. If $\gamma_n\in P_8$, $\beta_n\in W_R$ and $\sup|\gamma_n-\beta_n|$ tends to zero, then $\gamma_n\in W$ for all large $n$.

*Proof.* Choose for $\beta_n$ times $M_1<T_1<M_2<M_3$ at its first midpoint, the far end, its second and its third midpoint. Pass to a subsequence along which the readings of $\beta_n$ converge to $\varrho_0\in R$.

*First, $\gamma_n$ visits $q=0$ between $M_2$ and $M_3$.* Otherwise its label is defined on that whole interval and moves from near $u_2$ to near $u_3$ in the path $F$, so it passes $A$, at a time with $q\le1/2+o(1)$. There $h=0$ and $k\ge1-o(1)$. The slider pair is near $(1,0)$ at the start, near $(0,0)$ at $T_1$, near $(\varrho_0,1-\varrho_0)$ at $M_2$, near $(0,1)$ at the visit to $A$, near $(\varrho_0,1-\varrho_0)$ at $M_3$, and zero at the end. Its travel is at least $3+4\varrho_0-o(1)$. Entrance, progress and labels cost at least $10-o(1)$. The total exceeds $13$ for large $n$.

*Second, $\gamma_n$ reaches $q=1$ between $M_1$ and $M_2$.* Otherwise let $1-\delta$ be its largest progress on this interval, with $\delta>0$, taken at a time $r$. Let $\mu$ be the last midpoint before $r$ and $\mu'$ the first one after it. As $n$ grows, $\mu$ and $\mu'$ come close to midpoints of $\beta_n$ on its first and second stretch. So the label of $\gamma_n$ is near $v$ at $\mu$, on the edge $p_1v$, and it is inside the edge $Ap_3$ at $\mu'$. Between these times $1/2\le q\le1-\delta$, hence the label passes $p_1,p_2,p_3$ in this order at some masses $w_1,w_2,w_3\ge2\delta$. The label coordinates travel at least

$$
(1-w_1)+(w_1+w_2)+(w_2+w_3)+(1-w_3)=2+2w_2
$$

between $\mu$ and $\mu'$, at least one before $\mu$, and at least three after $\mu'$ since $q=0$ is visited later. Let $f'$ be the reading at $\mu'$. The slider pair passes $(1,0)$, $w_2(x_2,1-x_2)$ and $(f',1-f')$. This costs at least $(1+f'-2w_2x_2)+(1-f')=2-2w_2x_2$. It costs at least one more after $\mu'$. Progress costs at least $3-2\delta$. The total is at least

$$
13-2\delta+2w_2(1-x_2)\ \ge\ 13+2\delta(1-2x_2)\ >\ 13,
$$

by `early_turn`. This is a contradiction.

So $\gamma_n$ costs exactly $13$ and is of the kind described above. Its midpoint labels are close to those of $\beta_n$, so they lie on the same edges, and $\varrho=\bar\varrho(\gamma_n)$ is close to $R$. Every subsequence has such a further subsequence, which proves the claim.

**A map to the circle.** By the claim with $\gamma_n=\gamma$ constant, $W_R$ is closed in $P_8$. By the claim with $\beta_n$ constant, every point of $W_R$ has a neighborhood in $P_8$ inside $W$. So the part $W_{(\varrho_1,\varrho_2)}$ is open. Define $\Psi:P_8\to\mathbb R/\mathbb Z$ as $(\bar\varrho-\varrho_1)/(\varrho_2-\varrho_1)$ on $W_R$ and as $0$ elsewhere. It is continuous on two closed sets covering $P_8$, namely $W_R$ and the complement of $W_{(\varrho_1,\varrho_2)}$.

**The loop.** All plays below have constant label on each stretch.

1. For $\varrho$ from $0$ to $1$ go out with label $v$, come back with the spine label at reading $\varrho$, and go out with the label at reading $\varrho$ on the edge $Ac$. Each of these plays costs $13$.
2. At $\varrho=1$ the first two labels are both $v$. Lower the turning point of the first attempt from $q=1$ to $q=0$. What is left is the direct play with label $c$.
3. At $\varrho=0$ the last two labels are both $A$. Raise the intermediate turning point from $q=0$ to $q=1$. What is left is the direct play with label $v$.
4. Join these two direct plays by the canonical plays $S(u)$, where $u$ runs from $v$ to $c$ in $F$. They cost at most seven.

All plays in steps 2 and 3 other than their first ones cost less than $13$. Hence $\Psi$ runs exactly once around the circle in step 1 and is constant in the other steps. So $\Psi$ has degree one or minus one on the loop, and $H_1(P_8;\mathbb Z)$ maps onto $\mathbb Z$.

**Slightly above eight.** For two plays let $\rho$ be the infimum of the uniform distance over all changes of clock of both. It is continuous in the uniform topology. By the claim there is $\kappa>0$ such that every $\gamma\in P_8$ with $\rho(\gamma,W_R)\le\kappa$ lies in $W$. There is also $\varepsilon>0$ such that no $\gamma\in P_{8+\varepsilon}$ has $\kappa/2\le\rho(\gamma,W_R)\le\kappa$ and $\bar\varrho(\gamma)\in R$. Otherwise there are such plays for $\varepsilon=1/n$. Run each at constant speed. They are uniformly Lipschitz, so a subsequence converges uniformly. Price is lower semicontinuous, so the limit lies in $P_8$, and it satisfies the same conditions. Then it lies in $W$, and $\varrho\in R$ puts it in $W_R$, which contradicts $\rho\ge\kappa/2$. Now set $\Psi$ equal to $(\bar\varrho-\varrho_1)/(\varrho_2-\varrho_1)$, cut off below at $0$ and above at $1$, where $\rho(\gamma,W_R)\le\kappa$, and to $0$ where $\rho(\gamma,W_R)\ge\kappa/2$. The two rules agree in $\mathbb R/\mathbb Z$ on the overlap, so this is a continuous extension of $\Psi$ to $P_{8+\varepsilon}$. $\square$

In words: after reaching the far end the player may come back along any label, since nothing has been promised about the reading there. Sliding this choice from the top of one arm through the bottom to the top of the other arm turns one direct play into the other. Sliding the exit label of a direct play does the same. With three well placed marks on the arm these two ways are different.

## Where the method stops

The continuous shortest prefix is the heart of Theorem 1, and it does not exist past $3+\tau$ in general.

**Proposition 4.** Take a single cone on a finite complex $L$ with its base at the preset and apex reading $0<b<\theta$. Suppose that shortest paths from the start to the poses $(q,u)$, with one fixed $q$ strictly between $1/2$ and $1$ and $u$ in the cone, can be chosen continuously in $u$. Then $L$ is contractible.

*Proof.* Let $u=(1-\epsilon)A+\epsilon y$ with $y\in|L|$ and $0\le\epsilon\le1/2$. Equality in the bound $d+|f(v)-\theta|\ge w|f(u)-\theta|$ forces $d=0$ and no weight on vertices below $\theta$ other than $w(1-\epsilon)$ on the apex, because the gap $\theta-b$ is smaller than one. A midpoint above $\theta$ would miss all of the apex weight and is not optimal either. Hence the midpoint label of a shortest path is $wu+(1-w)y'$ with $y'$ at reading $\theta$ and in a common simplex with $u$, so $y'\in|L|$. A shortest path cannot have two different midpoint labels, since moving between them would cost extra. So $y'$ depends continuously on $(\epsilon,y)$. At $\epsilon=0$ it does not depend on $y$. At $\epsilon=1/2$ it lies in a common simplex of $L$ with $y$, so $y\mapsto y'$ is homotopic to the identity by straight lines. The identity of $|L|$ is therefore homotopic to a constant. $\square$

For this cone $\tau=2(\theta-b)$. By (2) the apex can be visited past halfway before a full return as soon as $e>3+\tau$, and not for $e<3+\tau$. So the limit in Theorem 1 is exactly where this proof loses its choice. It is not shown that the homotopy type changes there.

## Checks by program

Run `python -B lab/test_second_try.py` from the project root. It takes about ten seconds.

* On six stacks with one cone, over two points and over a path of two edges, with the preset at a mark and between marks, [second_try.py](../../lab/second_try.py) finds the cheapest grid path from the start to every grid pose. It uses all straight chords inside all simplices. At each of the 1,044 poses where the chosen prefix $\Gamma$ is defined both prices agree exactly.
* For the marks $3/4,1/4,1/8$ the cheapest play on the grid that turns at progress $1-\delta$ and comes back beyond all three marks costs at least $13+\delta$, for ten values of $\delta$ up to $1/4$. This is the bound in the proof, and it is attained at the first eight of them. With second mark $5/8$, with two marks or with none, the same search finds turns cheaper than $13$, so the condition on the marks has a real effect on the argument.
* The plays in steps 1 to 3 of the loop have the stated prices at 33, 31 and 31 parameters.
* For a bare slider with preset $1/10$ a play of price $8$ passes halfway by $3/100$ and drops label weight there. Shrinking its first attempt at fixed labels raises the price above $8.05$ before lowering it. This confirms the failure of the direct route.

These are checks of prices. The continuity statements rest on the written proofs.

## What is open

* The homotopy type for $3+\tau\le e<8$. By Theorem 2 every homology class there is short-lived. No example with a class is known, and none is excluded.
* The full homotopy type from eight on, and for which stacks the first loop appears exactly at eight. For one cone without extra marks the early turn is cheaper than $13$, and the argument for the loop breaks down.
* Nothing here changes the scope of the model. Motion is reversible and ideal, and all listed variation is charged.

## Precedents

The cut by a running extremum and the theorem on $U_e$ come from the [earlier note](slider_escape.md). The function $N$ used here is a future minimum where that note uses a past maximum. [Block, Manin and Weinberger](https://arxiv.org/abs/2505.16907) study function spaces filtered by the Lipschitz constant and the persistence of their homology. Their spaces are maps between manifolds. Only the abstract was consulted. It does not mention polyhedral paths with a sum-of-coordinates price. Searches for sublevels of length on path spaces of polyhedral complexes found no earlier result that covers this case.
