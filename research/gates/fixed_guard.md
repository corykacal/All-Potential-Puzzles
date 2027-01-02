# A fixed eight-coordinate relation and nineteen sliders

The [eleven-coordinate construction](../departure/fixed_survival.md) recovers a product exactly. In the [projected distribution proof](../departure/five_survival.md), an **upper bound** on that product is enough. This reduces the auxiliary information to three numbers and also removes the initialization flag.

**Result.** Fix one full-dimensional rational polytope of consecutive states in the product of two eight-dimensional unit cubes. For a suitable choice of that polytope, survival from a supplied rational point is complete for complements of recursively enumerable sets. Only two starting coordinates vary, along the parabola $(t,t^2)$. Dropping one fixed halfspace permits infinite survival at every specified starting point. In the corresponding puzzle with two openings and **nineteen sliders**, only three initial bounds need change with the input. All wall directions are fixed in advance.

## One-sided test

Use the [unary input convention](../departure/fixed_survival.md#where-the-variable-coefficient-occurs), stack base $b\ge5$, $r=1/b$, and $T=t=r^n$, $U=t^2$ for a positive integer $n$. The initial code of the simulated machine is $(0,(1-T)/(b-1))$. The launch chooses the stored probability pair $\theta'$ and a candidate $0\le a\le1$ for $T\theta'_2$. At that launch set
$$
 A=2T+(1-r)a,\qquad C=1+(1-r)\theta'_2,\qquad F=U .
$$
Consecutive checking states must satisfy
$$
 A\le F+C,\quad A'\ge rA,\quad C'\le r^2 C,\quad F'\le F .
$$

At check $k$ after launch, starting at zero, necessity follows by iterating the last three inequalities and applying the first.
$$
 (1-r)r^k(a-r^k\theta'_2)\le U-2r^k T+r^{2k}.
$$
Here $\theta'$ always means the pair chosen **at launch**. At $k=n$ the right side vanishes, so every infinite path has $a\le T\theta'_2$. Conversely for the exact product the right side is $(T-r^k)^2$, and for $k\ne n$ we have $|T-r^k|\ge(1-r)r^k$. Taking the three update bounds at equality gives a legal sequence forever.

## Preventing a shortcut through a convex combination

Use [the five state coordinates](../departure/five_survival.md#one-relation-and-one-extra-inequality) before rescaling, with $x_3=x_0+1/2$ implicit. Retain the absorbing halt rectangle. Keep $0\le A\le2$, $0\le C\le2/r^2$, $0\le F\le1$, rescaling them affinely into the unit cube. Take a single convex hull of the following three rational sets of transitions.

1. Launch from $x=(3,3-4T,3,7/2)$, $\theta=(\gamma,0)$, $(A,C,F)=(0,2/r^2,U)$. Let $T,U$ vary **independently** in $[0,1/4]$ when forming the polytope. Choose any allowed $\theta'$ and $a\in[0,1]$. Initialize the new three coordinates by the launch formula, and set
$$
 x'_0=x'_1=-\frac{\theta'_2-a}{2(b-1)},\qquad
 x'_2=x'_0+\frac{1-T}{2(b-1)} .
$$
2. Use the genuine five-coordinate continuation transitions with the four checking inequalities above.
3. Use the additional interior transitions of the five-coordinate proof, with the same four inequalities. They have interior in the new variables. For instance take $(A,C,F)=(1/4,1,1/2)$ and $(A',C',F')=(1/2,r^2/2,1/4)$.

The launch also satisfies the four checking inequalities from its prescribed source, in particular $C'\le2$. They consequently hold over the entire hull. Only a launch is possible initially since the other two sets have $x_0<3$. The launch set itself is convex. Any mixture of launches can be read as a single choice with the given input values, since its equations are affine.

Add the single source condition $x_3\ge0$ for the restricted version. This leaves interior. Along any infinite path in that version the estimated product cannot be too high. Therefore the three actual launch values are at most their [intended values](../departure/five_survival.md#why-convex-mixtures-cannot-postpone-a-halt), and the same holds for the fourth. The upper estimate now propagates over the entire hull just as in that proof. To see why its treatment of the exceptional transitions still applies, every launch input has all four $x$ coordinates at least two and every target coordinate at most one. The auxiliary witness $d=2b_*+2$ works with $b_*$ the stochastic rescaling constant of that proof, independent of the stack base $b$. A halt would make the upper bound on $x_3$ strictly negative, impossible on an infinite path.

Conversely the exact product and the backward minimizing distributions give every finite length before a halt, and all lengths even after a halt if the guard is omitted. Compactness gives the required infinite paths. In the restricted halting case the checker can take more time than the simulated halt, so this argument makes no general assertion about the first failing horizon.

## Whole-number comparison

Apply the [short encoding](two_integer.md#thirteen-sliders) with $d=8$, using $E(y)$ at the chosen starting point instead of $E(0)$. This gives $2(d+1)+1=19$ sliders with a fixed family of slopes. The only varying bounds are the two entries corresponding to $T,U$ and their balancing entry. The update rule and additional cut do not depend on $n$. Agreement of the two anonymous counts at all sufficiently large integer budgets would decide survival. This bound with fixed slopes complements the thirteen-slider result allowing the relation itself to change.

## Exact tests

Run `python -B lab/test_fixed_guard.py`. The [checker](../../lab/test_fixed_guard.py) uses a small example with stack base five. In homogeneous coordinates use
$$
 B=\min(0,5v-w),\qquad (u',v',w')=(2w-8v,\max(0,5v-w),w).
$$
Adding $B$ to all four outputs including the reference zero gives minima of linear forms. Add the common row $(16,80,16,16)$ to their coefficients in difference coordinates and normalize by 128. For $v_0=(1-5^{-n})/4$, the first halt $(2,0)$ occurs at step $n+1$. The tests verify the rows and solve six direct LPs with a freely chosen guessed product, all projected mixture variables and inequality slack in the checks. They use the genuine continuation set after launch for two delays. The proof for arbitrary convex mixtures and machines is mathematical. There are no physical trials or claims of historical priority.
