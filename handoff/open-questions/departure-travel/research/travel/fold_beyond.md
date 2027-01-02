# When a folding arm gains more solutions than its poses explain

An upright arm of turning links rides on a rail under a low bridge. In [the low bridge](fold_budget.md) every affordable way through is described by one pose held under the bridge, as long as the player's budget stays small. **What is the first thing that breaks this description when the budget grows?**

There are two candidates. The player can turn a link all the way over, or go back under the bridge and come through again. A tip that merely points below horizontal changes nothing: the old description stays exact until one link can make a full turn, which is at half-budget $\pi$. Going back pays off first when the player can afford the return trip of half-price $2C$ and three separate bends of least size $\alpha$. At $b=2C+3\alpha$ new solutions appear that cannot be changed into any single pass. For one link this is the complete answer at every budget. For more links it is the exact budget of the first new component, and the same value for higher families is supported by computation only.

Status:

- Theorem 1 (all links, turning past horizontal, up to and including the full turn): written.
- Proposition 2 (solid parts for that range): written.
- Theorem 3 (one link, every budget): written. Its price inequality is Lean-accepted in [FoldReturnPrice.lean](../../proofs/FoldReturnPrice.lean) for integer units.
- Theorem 4 (any number of links, components of the solution space up to and including $2C+3\alpha$): written.
- Higher families for two links and three passes: computed on a grid. In general: open.

## The rule

The notation is that of the [linked note](fold_budget.md). Links have lengths $\ell_1,\ldots,\ell_n>0$ and absolute angles $\theta_i$ from upright, lifted to real numbers that start at zero. The carriage runs along a rail from $x=-D$ to $x=D$, with $D>C>0$. Put

$$
\Phi(\theta)=\sum_i\ell_i(1-\cos\theta_i).
$$

A pose is **clear** when $\Phi(\theta)\ge a$, where $a>0$ is the required lowering. Under the bridge, that is for $|x|<C$, the pose must be clear. Outside every pose is allowed. This is the ceiling rule. It tests the tip only, and Proposition 2 says when that is enough for solid parts.

A **play** is a continuous motion on $[0,1]$ that starts upright at $-D$ and ends upright at $D$. Ending upright means that every final angle is a multiple of $2\pi$. With $\operatorname{TV}$ for total variation, $P_b$ is the space of plays with

$$
\operatorname{TV}(x)+\sum_i\operatorname{TV}(\theta_i)\le 2D+2b
$$

in the uniform topology. Write $|\theta|=\sum_i|\theta_i|$ and

$$
U_b=\{\theta:\ |\theta|\le b,\ \Phi(\theta)\ge a\},\qquad
\alpha=\arccos(1-a/\ell_{\max}) .
$$

The **single pass** $J(u)$ bends linearly to $u\in U_b$ at $-D$, crosses, and straightens at $D$. The old description says that $J:U_b\to P_b$ is a homotopy equivalence. We ask for the first $b$ at which it is not.

**The cheapest bend.** For $x,y\ge0$ with $x+y\le\pi$,

$$
(1-\cos(x+y))-(1-\cos x)-(1-\cos y)=2\cos\tfrac{x+y}2\Big(\cos\tfrac{x-y}2-\cos\tfrac{x+y}2\Big)\ge0 .
$$

Hence $\Phi(u)\le\ell_{\max}(1-\cos|u|)$ whenever $|u|\le\pi$. $\qquad(1)$

If $\ell_{\max}\ge a/2$, the least total bend of a clear pose is therefore exactly $\alpha\le\pi$. If $\ell_{\max}<a/2$, no pose with $|u|\le\pi$ is clear, and $P_b$ is empty for every $b\le\pi$: a coordinate of any play can be replaced by its distance to the nearest multiple of $2\pi$, which is at most half its total turning. We assume $\ell_{\max}\ge a/2$ from here on.

## Theorem 1: pointing below horizontal changes nothing

**Theorem 1.** Let $0\le b<\min(\pi,\,2C+\alpha)$. Then $J:U_b\to P_b$ is a homotopy equivalence, and $P_b$ has the homotopy type of the complex $K_b$ of signed link sets $I$ with $m_I(b)\ge a$, where $m_I(b)$ is the least value of $\sum_{i\in I}\ell_i(1-\cos u_i)$ over $u_i\ge0$ with sum $b$. These equivalences commute with increasing $b$. The persistence formula and the recovery of lengths from component births in the linked note hold on this whole range.

If $2C\ge\pi-\alpha$, the range ends exactly at $b=\pi$. At that budget $2m$ additional components appear, where $m$ is the number of links with $\ell_j\ge a/2$. In each of them one link makes one full turn, and each is contractible.

The value of $m_I$ is explicit. Let $s$ be a shortest link of $I$ and $b_I=\sum_{i\in I}\arcsin(\ell_s/\ell_i)$. For $b\le b_I$ the formula of the linked note holds. For $b_I<b<\pi$ there is exactly one $h\in(0,\ell_s)$ with

$$
\pi-\arcsin\frac h{\ell_s}+\sum_{i\in I\setminus s}\arcsin\frac h{\ell_i}=b,
\qquad
m_I(b)=\ell_s+\sqrt{\ell_s^2-h^2}+\sum_{i\in I\setminus s}\Big(\ell_i-\sqrt{\ell_i^2-h^2}\Big). \qquad(2)
$$

### Proof

**From plays to poses.** Since $\operatorname{TV}(x)\ge2D$, the angles turn by at most $2b<2\pi$ in total. Every final angle is thus zero, and $|\theta(t)|\le b$ at every time. Each play visits a clear pose, so its angles cost at least $2\alpha$ and the largest backward drop of $x$ is at most $b-\alpha<2C$. The rail argument of the linked note, in the section on thin bridges, uses only these facts, the monotone growth of variation under affine interpolation, and convexity of the ball $|\theta|\le b$. It gives the equivalence $J$. For all budgets up to a fixed $B<\min(\pi,2C+\alpha)$ one can use the same constant $2C-(B-\alpha)$ in the equation for the cutting time, so the maps commute with inclusions.

**From poses to directions.** On a ray through a direction $y$ with $|y|=1$ the function $r\mapsto\Phi(ry)$ increases strictly for $0\le r\le B<\pi$. This is all that the passage from $U_b$ to $A_b=\{y:|y|=1,\ \Phi(by)\ge a\}$ uses.

**One lowest point in every face.** Fix $|I|\ge2$ and $0<b<\pi$. Let $\Delta=\{u\in\mathbb R^I_{\ge0}:\sum u_i=b\}$ and $f(u)=\sum_{i\in I}\ell_i(1-\cos u_i)$, and set $g_i=\ell_i\sin u_i\ge0$ with average $\bar g$. The sum of the $g_i$ is positive because $0<b<\pi$. Consider the flow of

$$
\dot u_i=g_i-\bar g .
$$

It stays in the plane $\sum u_i=b$. A coordinate that is zero has rate $-\bar g<0$, so the flow leaves $\Delta$ at once at every boundary point. Along the flow $\dot f=\sum_i(g_i-\bar g)^2$, which vanishes only where all $g_i$ are equal. Such a rest point lies in the interior of $\Delta$ and satisfies $\ell_i\sin u_i=h>0$ for all $i\in I$.

There is at most one rest point. At most one $u_j$ exceeds $\pi/2$. If none does, then $S_0(h)=\sum_i\arcsin(h/\ell_i)=b$, and $S_0$ increases strictly from $0$ to $b_I$ on $(0,\ell_s]$. So such a point needs $b\le b_I$ and is unique. If $u_j>\pi/2$, then

$$
S(h):=\pi-\arcsin\frac h{\ell_j}+\sum_{i\ne j}\arcsin\frac h{\ell_i}=b<\pi ,
$$

so that $\sum_{i\ne j}\arcsin(h/\ell_i)<\arcsin(h/\ell_j)$. Every other link is strictly longer than $j$, hence $j=s$. Wherever $S<\pi$ put $A=\arcsin(h/\ell_s)$ and $B_i=\arcsin(h/\ell_i)$. Then $\sum B_i<A<\pi/2$ and

$$
h\,S'(h)=-\tan A+\sum_{i\ne s}\tan B_i\le-\tan A+\tan\Big(\sum_{i\ne s} B_i\Big)<0 .
$$

Thus $S$ decreases strictly as long as it is below $\pi$. It cannot return to $\pi$, and the set where $S<\pi$ is one interval ending at $h=\ell_s$, on which $S$ falls from $\pi$ to $S(\ell_s)=b_I$. So a rest point of the second kind needs $b>b_I$ and is unique. Both kinds never coexist.

The minimum of $f$ is not on the boundary, because moving a little from a positive coordinate to a zero coordinate lowers $f$. It is therefore the unique rest point $p$. This proves (2). Lowering one coordinate of the minimizer lowers $f$, so $m_I(b)$ increases strictly with $b$. The same transfer to a zero coordinate shows that enlarging $I$ strictly lowers $m_I(b)$.

**Pushing a failing face to its boundary.** Let $m_I(b)<a$. A trajectory that starts at $u\ne p$ cannot stay in $\Delta$ forever: $f$ increases along it and stays above $f(p)$, while every limit point would be a rest point. It leaves through facets that it meets at nonzero speed, so the exit time $E(u)$ is continuous on $\Delta\setminus\{p\}$ and is zero on the boundary. Following the flow for time $\lambda E(u)$, $0\le\lambda\le1$, retracts $\Delta\setminus\{p\}$ onto the boundary of $\Delta$, fixes the boundary and never lowers $f$. The clear part $\{f\ge a\}$ misses $p$, so it is pushed onto the clear part of the boundary. Treat the failing faces from the highest dimension down, as in the linked note. This retracts $A_b$ onto $K_b$. The persistence formula uses only that the thresholds increase with $I$, that replacing a link by a longer one preserves admission, and that each $m_I$ is strictly increasing. All three hold here. $\square$

**At the full turn.** Let $b=\pi$. The final angles are locally constant on $P_\pi$. If they are not all zero, some link $j$ ends at $\pm2\pi$ and uses the whole angular allowance. Then $x$ and $\theta_j$ are monotone and all other angles are zero. Clearing the bridge needs $2\ell_j\ge a$. Take the sign $+$ and put $\alpha_j=\arccos(1-a/\ell_j)$. Use the sum $\sigma=(x+D)+\theta_j$ as a parameter. The play is a curve $x=X(\sigma)$ with $X$ nondecreasing and 1-Lipschitz from $-D$ to $D$, together with a clock $\sigma(t)$, which is any nondecreasing map onto $[0,2D+2\pi]$. The bridge rule is equivalent to the two linear conditions

$$
X(D-C+\alpha_j)\le-C,\qquad X(D+C+2\pi-\alpha_j)\ge C .
$$

Indeed the first says that the curve has $\theta_j\ge\alpha_j$ when it leaves $x=-C$. If it fails, then just after $x$ leaves $-C$ the angle is below $\alpha_j$ under the bridge. The second is the same statement at the other end. So this set of plays is a product of two nonempty convex sets and is contractible. Plays with $b<\pi$ have final angle zero, so these $2m$ components contain none of them, and $J$ misses them. $\square$

### The printed examples

In the four-link example of the linked note $a=1/8$, $C=2$ and $\alpha\approx0.505$, so $2C>\pi-\alpha$. The short link $1/20$ can never pass alone, since $2/20<1/8$, and no face containing it is ever admitted. Hence the last rows of that table are valid **up to** $\pi$ and not only to $1.4$: one 2-sphere for the short arm and one 3-sphere for the long arm. At $b=\pi$ the full turns add exactly six contractible components for the short arm and eight for the long arm.

## Proposition 2: solid parts up to the full turn

The linked note builds solid parts for budgets below a quarter turn. Use the same parts: bars with round ends of radius $r$ in separate axial layers, a pin of radius at most $r$ between neighboring layers, a cap of radius $r$ at the last tip across all layers, and a guide rod at distance $g$ straight below the first pivot, joined to it by a straight post in the carriage's own layer.

**Proposition 2.** Let the last link satisfy $\ell_n\ge a$ and let $B<\pi$. For all sufficiently small $r>0$ the moving parts touch nothing but their own bearings at every pose with $|\theta|\le B$, and the whole arm clears the bridge exactly when $\Phi(\theta)\ge a$.

*Proof.* First let all parts have zero thickness. A forbidden contact would be one of these: the tip on an earlier bar or pin, the tip on the post, or a bar, pin or tip on the guide. In each case some nonnegative multiples of the bar directions $(\sin\theta_i,\cos\theta_i)$, possibly with a positive multiple of the upward direction $(0,1)$, add to zero without all being zero. But all the angles $\theta_i$ together with $0$ lie in an interval of length at most $|\theta|<\pi$. All these directions then lie strictly inside one half-plane, and a nonzero nonnegative combination cannot vanish. So the distances are positive on the compact set $|\theta|\le B$ and have a positive minimum. Take $2r$ below it.

For the bridge, compare joint heights $h_k=\sum_{i\le k}\ell_i\cos\theta_i$ with the full height $H=\sum\ell_i$. At most one angle $\theta_j$ has $|\theta_j|>\pi/2$. So the heights increase up to $h_{j-1}$, drop once, and increase again. The highest joint is the tip or joint $j-1$, and $h_{j-1}\le H-\ell_n\le H-a$ always clears. Only the tip is tested. $\square$

The order of the links does not enter $\Phi$, so one can always put a longest link last. The same number $\pi$ is where a chain of bars can first close up. At $b\ge\pi$ contacts between the parts themselves are possible, and all statements there concern the ceiling rule alone.

## Theorem 3: one link, every budget

Let $n=1$ and $\ell>a/2$, so $0<\alpha<\pi$. The clear angles form the **gaps** $I_g=[2\pi g+\alpha,\ 2\pi(g+1)-\alpha]$ for integers $g$. A **reduced word** is a list $g_1,\ldots,g_N$ of odd length in which neighbors differ. Its price with final angle $2\pi m$ is

$$
\beta(g_1,\ldots,g_N;m)=(N-1)C+\tfrac12L ,
$$

where $L$ is the least length of a path on the line from $0$ to $2\pi m$ that visits $I_{g_1},\ldots,I_{g_N}$ in this order.

**Theorem 3.** At every budget $b\ge0$ the space $P_b$ is a disjoint union of contractible components, one for each pair of a reduced word and an integer $m$ with $\beta\le b$. The first two appear at $b=\alpha$. The next ones appear at

$$
b=\min(\pi,\ 2C+3\alpha),
$$

two for a full turn and two for a return trip, so four when the two prices agree.

*Proof.* A play is a path in the plane region $Y$ obtained from the $(x,\theta)$ plane by removing the open rectangles $|x|<C$, $|\theta-2\pi k|<\alpha$. Its homotopy class with fixed ends is given by the reduced word of the gaps through which it crosses, and by $m$. Classes are open and closed in the space of plays.

With its Euclidean path metric $Y$ is locally CAT(0), because the directions at each point form a circle of length $2\pi$ or an arc of length $\pi$ or $3\pi/2$. Its universal cover $\tilde Y$ is complete and CAT(0). Two points of $\tilde Y$ are joined by one geodesic, which depends continuously on the points and is a polygon.

*The geodesic is also shortest for the player's price.* For almost every $c$ the lifts of the line $x=c$ to $\tilde Y$ are straight segments, half-lines or lines whose ends, if any, lie on the boundary. They are geodesics, and each separates the simply connected surface $\tilde Y$. For almost every $c$ the geodesic $\gamma$ has no corner at $x=c$. It meets each lift at most once, since two meeting points would force $\gamma$ to run inside the lift. So every lift met by $\gamma$ separates its ends, and every other path $p$ between the same ends meets it as well. The variation of $x$ is the integral over $c$ of the number of meeting points. Hence $\operatorname{TV}(x\circ\gamma)\le\operatorname{TV}(x\circ p)$. The same argument with horizontal lines gives $\operatorname{TV}(\theta\circ\gamma)\le\operatorname{TV}(\theta\circ p)$.

*Each class is contractible at each budget.* Lift a play $p$ to $\tilde Y$. For $0\le\lambda\le1$ follow $p$ up to time $\lambda$ and then the geodesic from $p(\lambda)$ to the end, at constant Euclidean speed on $[\lambda,1]$. This is continuous in $\lambda$ and $p$, also at $\lambda=1$, where the remaining geodesic shrinks to a point. The price never exceeds that of $p$. At $\lambda=0$ all plays of the class become the same geodesic.

*The least price of a class is $\beta$.* A play of the class crosses the bridge through $g_1,\ldots,g_N$ in this order with the turning points between, so it pays at least $2D+2C(N-1)$ for $x$ and $L$ for $\theta$. Conversely turn only outside the bridge, along a shortest visiting path on the line.

*The order of the first prices.* If $m\ne0$, the angle turns by at least $2\pi$, so $\beta\ge\pi$. Equality forces $N=1$, $m=\pm1$ and monotone turning, which leaves two classes. Let $m=0$. If some $g_j$ is neither $0$ nor $-1$, the link reaches an angle of size at least $2\pi+\alpha$ and $\beta\ge2\pi+\alpha$. Otherwise $N=1$ gives the two classes of price $\alpha$, and $N\ge3$ alternates between $\theta\ge\alpha$ and $\theta\le-\alpha$. Then $L\ge2N\alpha$ and $\beta\ge(N-1)C+N\alpha\ge2C+3\alpha$, with equality only for $N=3$. $\square$

The Lean theorem `first_extra_price` states the last paragraph for integer poses and integer $\alpha$, $C$ and half-turn: every reduced play other than the two basic ones pays at least the smaller of the two prices. `full_turn_price` and `return_price` say that both occur. The geometry above is not in Lean.

## Theorem 4: any number of links, going back

A player with several links has more room to trade one bend for another, so a return trip could become useful earlier than for one link. It does not, as far as single solutions are concerned.

**Theorem 4.** Let $\mu$ be the number of links of the greatest length $\ell_{\max}$.

1. If $b<\pi$, then two single passes $J(u)$ and $J(v)$ can be deformed into each other in $P_b$ only if $u$ and $v$ lie in one component of $U_b$.
2. If $b<\min\big(\pi,\ 2C+\min(3\alpha,\pi/2)\big)$, then every play in $P_b$ can be deformed in $P_b$ to a single pass. So $P_b$ and $U_b$ have the same components.
3. Let $b^*=2C+3\alpha<\pi$. Then $P_{b^*}$ has at least $2\mu$ components that contain no single pass and no play of any smaller budget, and each of these $2\mu$ is contractible. If also $3\alpha\le\pi/2$, there are exactly $2\mu$ components more than in $U_{b^*}$.

The condition $3\alpha\le\pi/2$ says $a\le(1-\tfrac{\sqrt3}2)\,\ell_{\max}\approx0.134\,\ell_{\max}$. The example with $a=1/8$ satisfies it. With its bridge shortened to $C=0.45$, the first new components appear at $b=0.9+3\arccos(7/8)\approx2.416$, and there are exactly six of them for both arms.

Together with Theorem 1 this brackets the first budget $b^\sharp$ at which $J$ stops being a homotopy equivalence:

$$
\min(\pi,\,2C+\alpha)\ \le\ b^\sharp\ \le\ \min(\pi,\,2C+3\alpha),
$$

with $b^\sharp=\pi$ if $2C\ge\pi-\alpha$, and with equality on the right for one link.

### Proof of part 1

Since $b<\pi$, every pose of a play satisfies $|\theta|\le b$. The set $U_b$ has finitely many components, each open and closed in it. Map the free space to a graph with two vertices and one edge for each component of $U_b$: send $x\le-C$ and $x\ge C$ to the two vertices, and a clear pose with $|x|<C$ to the point at fraction $(x+C)/2C$ of the edge of its component. The map is continuous. So the homotopy class in the graph, with fixed ends, is constant along a deformation of plays. The image of $J(u)$ is the single edge of $u$. $\square$

### Proof of part 2

**Step 1: a play becomes a word.** Call a maximal open time interval with $|x|<C$ a crossing if $x$ has opposite signs at its two ends. By uniform continuity there are finitely many crossings, they alternate in direction, and their number $N$ is odd. Between a crossing to the right and the next crossing the carriage starts and ends at $C$ and never reaches $-C$, since that would contain another crossing. Replace $x$ there by $\max(x,\,-C+2C\lambda)$ with $\lambda$ growing from $0$ to $1$. At each time the carriage stays where it was or moves right. If it is under the bridge afterwards, it was under the bridge before at the same pose. So the motion stays legal, and the price does not grow. Do the mirror image on the left, and the same before the first and after the last crossing. Now the carriage is under the bridge only during the $N$ crossings.

All poses during a crossing and at its two ends are clear. One can therefore reparametrize $x$ and $\theta$ independently during a crossing: first turn to the final pose $u_j$ at the near end of the bridge, then cross at constant $u_j$. Outside the bridge all poses are allowed, so turn there along straight segments and remove idle travel, by affine interpolation. The result is determined by a **word** $(u_1,\ldots,u_N)$ of clear poses. Its half-price is

$$
(N-1)C+c(u),\qquad c(u)=\tfrac12\Big(|u_1|+\sum_{j<N}|u_j-u_{j+1}|+|u_N|\Big),
$$

and every path of words with half-price at most $b$ gives a path in $P_b$. If $N=1$ we have a single pass. Let $N\ge3$ from now on. Then

$$
c(u)\le b-2C<\min(3\alpha,\pi/2).
$$

**Step 2: blocks.** Look at one link $i$ and the signs of its angle in $u_1,\ldots,u_N$, counting zero as positive. Cut the list into maximal blocks of equal sign. In each block $\beta$ raise the size of every entry linearly to the largest size $z_\beta$ in the block. Raising sizes keeps poses clear, as all sizes stay below $\pi$. The function $c$ is convex along this segment. At its end $c=\sum_\beta z_\beta$, and at its start $c\ge\sum_\beta z_\beta$, because neighboring blocks of one link have opposite signs. So $c$ never exceeds its starting value.

**Step 3: walk to a corner.** Put $y_\beta=\ell_{i(\beta)}(1-\cos z_\beta)$. Now the word is described by the numbers $y_\beta$. It is clear when

$$
y_\beta\ge0,\qquad \sum_{\beta\ni j}y_\beta\ge a\quad(1\le j\le N), \qquad(3)
$$

where $\beta\ni j$ means that the block $\beta$ contains position $j$. Its price satisfies $c\le F(y)=\sum_\beta\arccos(1-y_\beta/\ell_{i(\beta)})$. On $0\le y_\beta\le\ell_{i(\beta)}$, where all angles are at most $\pi/2$, the function $F$ is **concave** and strictly increasing in each variable.

If $y$ is not a corner of the polyhedron (3), it lies inside a segment of the polyhedron. Along this line the concave function $F$ does not increase in at least one of the two directions. Walk that way. Since $F$ stays below $\pi/2$, every angle stays below $\pi/2$. The walk must hit a new inequality of (3), since a ray that stays in the polyhedron forever has nonnegative direction and $F$ would strictly increase on it. Repeat. After finitely many steps we are at a corner, and the price never grew.

**Step 4: at most two blocks remain.** At a corner the nonzero $y_\beta$ solve a square system $My=a\,(1,\ldots,1)$ with invertible $M$. Each column of $M$ is zero-one with its ones in consecutive rows. Subtract from each row the one before it. Each column then has at most one entry $1$ and at most one entry $-1$. Such an invertible integer matrix has determinant $\pm1$. So every $y_\beta$ is an integer multiple of $a$. A block with $y_\beta\ne0$ then has $z_\beta\ge\arccos(1-a/\ell_{i(\beta)})\ge\alpha$. Since $\sum z_\beta<3\alpha$, at most two blocks are nonzero, and by (3) they cover all positions.

**Step 5: cancel.** If one of the two blocks covers all positions, turn the other down to zero. Then all $u_j$ are equal. Otherwise one block covers $1,\ldots,s$ with pose $v$, and the other $t,\ldots,N$ with pose $w$, where $t\le s+1$. If they overlap, they belong to different links. On the overlap turn $w$ down to zero. These poses are clear because of $v$, and the angle of the second link still moves monotonically to $w$, so the price is unchanged. The word is now $s$ copies of $v$ followed by $N-s$ copies of $w$.

When $u_j=u_{j+1}$, the carriage crosses, turns around and comes back at one constant clear pose. Shrink this excursion to nothing and straighten the turning on the near side. This deletes two letters and lowers the price. Since $N$ is odd, exactly one letter remains. We have reached $J(v)$ or $J(w)$. $\square$

With part 1, this shows that $P_b$ and $U_b$ have the same components.

### Proof of part 3

Here $3\alpha<\pi$. Fix a longest link $i$, put $\ell=\ell_{\max}$, and fix a sign, say $+$. Let $S$ be the set of plays in $P_{b^*}$ in which all other links stay upright and for which there are times $r_1<s_1<r_2<s_2<r_3$ with

$$
x(r_1)=x(r_2)=x(r_3)=0,\quad x(s_1)=C,\quad x(s_2)=-C,\quad
\theta_i(r_1)=\theta_i(r_3)=\alpha,\quad \theta_i(r_2)=-\alpha .
$$

These data already cost $2D+4C+6\alpha=2D+2b^*$, so $x$ and $\theta_i$ are monotone between them and $|\theta_i|\le\alpha$ throughout. The set is not empty, and it is closed: the times of a convergent sequence have convergent subsequences, and their limits are distinct because the values of $x$ or of $\theta_i$ at neighboring times differ.

**$S$ is open in $P_{b^*}$.** Let $q\in P_{b^*}$ be within $\varepsilon$ of a play in $S$, with the times above. If $\varepsilon$ is small, $q$ is under the bridge at $r_1,r_2,r_3$, and its angle $\theta_i$ there has the signs $+,-,+$. Let $\sigma$ be the largest total bend $\sum_{k\ne i}|\theta_k|$ of the other links at these three times, so $\sigma\le n\varepsilon$. By (1) applied to the other links, a clear pose satisfies

$$
\ell(1-\cos\theta_i)+\ell(1-\cos\sigma)\ge a,\qquad\text{so}\qquad |\theta_i|\ge\gamma(\sigma):=\arccos(1+\cos\alpha-\cos\sigma).
$$

Here $\gamma(0)=\alpha$ and $\gamma'(0)=0$. So $3\gamma(\sigma)+\sigma>3\alpha$ for all small $\sigma>0$. Between $r_1$ and $r_2$ the angle $\theta_i$ passes through zero while the other links are bent by at most $n\varepsilon$ in total. Such a pose is not clear, so $|x|\ge C$ at that time. In the nearby play $x\ge0$ between $r_1$ and $r_2$, hence $x\ge-\varepsilon$ in $q$ and therefore $x\ge C$. In the same way $x\le-C$ at some time between $r_2$ and $r_3$. So $\operatorname{TV}(x)\ge2D+4C$. The turning of link $i$ is at least $6\gamma(\sigma)$ and that of the other links at least $2\sigma$. The budget gives $3\gamma(\sigma)+\sigma\le3\alpha$. Hence $\sigma=0$, all estimates are equalities, the other links never turn, $x$ and $\theta_i$ move monotonically between the values $\pm C$ and $\pm\alpha$, and under the bridge $|\theta_i|=\alpha$. At the nearby times with $x=0$ exactly, $\theta_i$ still has the values $\alpha,-\alpha,\alpha$. So $q\in S$.

**$S$ is contractible.** Under the bridge a clear pose in $S$ has $\theta_i=\pm\alpha$. So $\theta_i$ first rises monotonically to $\alpha$ while $x$ moves monotonically from $-D$ to $-C$, in any combination. After that the route in the $(x,\theta_i)$ plane is forced: across to $C$, down to $-\alpha$, back to $-C$, up to $\alpha$, across to $C$. At the end the first part is mirrored. Using the distance traveled as a parameter, as in the proof of Theorem 1, $S$ is a product of convex sets for the two free parts and for the clock.

So $S$ is a component. All its plays have total price exactly $2D+2b^*$, and none is a single pass, since a single pass crosses once. The $2\mu$ choices of link and sign give disjoint sets. This proves the first claim.

**No other new components if $3\alpha\le\pi/2$.** Take a play in $P_{b^*}$ and repeat Steps 1 to 4, now with $c\le3\alpha\le\pi/2$. If one angle equals $\pi/2$, all other blocks are zero, and one simply turns that block down until (3) is tight. If $N\ge5$ then $c\le3\alpha-2C<3\alpha$ and nothing changes. Let $N=3$ and suppose a corner has three nonzero blocks. Each has angle exactly $\alpha$, so it belongs to a longest link. If one of them is not needed for (3), turn it down and continue with two blocks. Otherwise each block has a position covered by no other block. There are only three positions, so the blocks are $\{1\},\{2\},\{3\}$, and the word is $(v,w,z)$ with each letter a bend of one longest link by $\pm\alpha$.

If $w=v$, cancel. If $w$ bends another link than $v$, first bend the second letter to $w+v$ and then turn $w$ down to zero in it. In the first move the link of $v$ has the values $v_i,\,\lambda v_i,\,z_i$ with $\lambda$ growing from $0$ to $1$ and $z_i\in\{v_i,0,-v_i\}$. In the second move the link of $w$ has the values $0,\,\lambda w_k,\,z_k$ with $\lambda$ falling from $1$ to $0$ and $z_k\in\{w_k,0,-w_k\}$. In all six cases the distance traveled through the middle value does not grow. All poses are clear, and we arrive at $(v,v,z)$, which cancels. By symmetry the same works if $w$ bends another link than $z$, or if $w=z$. The only remaining words are $(v,-v,v)$, which lie in the $2\mu$ components above. $\square$

## What the higher families do

Theorem 4 counts solutions up to deformation. It does not exclude that a loop or a sphere of solutions changes between $2C+\alpha$ and $2C+3\alpha$ when there are at least two links. A first-order search for critical words cannot settle this. In the limit of small $a$, two equal links have the word $(k,k),(-k,k),(-k,-k)$ with $k=\alpha/\sqrt2$. No small change lowers its price $2\sqrt2\,\alpha$ to first order, yet turning $u_1$ toward the second link lowers it to second order. The computation below finds no change at that price.

For two links and three passes the words form a region of dimension six. Taking directions reduces it to three circles of directions, up to homotopy, since the admissible bend sizes over given directions form a convex set. On a grid of this 3-torus the program compares the words with turning at most $e$ with the **trivial** words, in which two consecutive poses agree. For length ratios $1$ and $1/2$ and the sampled values $e=2.2\alpha,\,2.9\alpha,\,2.999\alpha$ every extra cell, of any dimension, can be removed by elementary collapses. At $e=3\alpha$ exactly four, respectively two, isolated points appear. This is the count $2\mu$ of Theorem 4. It supports the guess that $b^\sharp=\min(\pi,2C+3\alpha)$ always, but a grid is not a proof.

## Checks by program

Run `python -B -m unittest lab.test_fold_beyond` from the repository root. It takes about fifteen seconds and uses only the standard library. The [tests](../../lab/test_fold_beyond.py) use [fold_beyond.py](../../lab/fold_beyond.py) to compare:

- formula (2) with the least value on a grid for 60 random triples of links and budgets up to $3.1$,
- the components of the clear and of the blocked directions on a sphere with those predicted by $K_b$, for random triples and budgets between $\pi/2$ and $3.1$,
- the prices of Theorem 3 with shortest paths in every homotopy class on a grid, for four sets of parameters,
- the collapses just described, for 16 directions per pose,
- Steps 2 to 4 of Theorem 4 on 400 random words with two to four links and three or five passes: the price never rises, and at most two blocks remain, each of lowering $a$.

## Still open

- Is $J$ a homotopy equivalence for all $b<\min(\pi,2C+3\alpha)$ with two or more links? Step 3 shows that on each pattern of signs the words form a polyhedron with a concave price, so each pattern keeps exactly the faces that are affordable as a whole. What is missing is the gluing of the patterns along zero angles.
- Does part 2 of Theorem 4 hold when $3\alpha>\pi/2$? The price stops being concave when one angle passes a quarter turn.
- What happens beyond $\pi$ for solid parts, where bars can meet each other?

## Sources

The question and the model are from [the low bridge](fold_budget.md), and the cutting argument for thin bridges is from the [general rail theorem](../spaces/filtration.md). For CAT(0) spaces, uniqueness and continuity of geodesics and the passage from local to global see Bridson and Haefliger, *Metric Spaces of Non-Positive Curvature*, Chapters II.1, II.4 and II.5. Matrices with consecutive ones and their determinants are treated by [Fulkerson and Gross](https://msp.org/pjm/1965/15-3/pjm-v15-n3-p11-p.pdf). Shortest paths in a given homotopy class among obstacles are computed by [Efrat, Kobourov and Lubiw](https://arxiv.org/abs/cs/0204050), who also survey work with other distance functions. The comparison of the two prices needed here is proved above. Planar arms with constraints on the endpoint are treated by [Pierce](https://arxiv.org/abs/2402.00079) and the critical shapes of an arm for its enclosed area by [Khimshiashvili, Panina, Siersma and Zhukova](https://arxiv.org/abs/1201.5447). These do not bound the total turning of complete motions. No earlier result with the two thresholds of this note was found.
