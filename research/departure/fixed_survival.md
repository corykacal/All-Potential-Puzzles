# One fixed polytope whose viable starting points encode computation

**Theorem.** There is a fixed full-dimensional rational polytope $R$ in the product of two eleven-dimensional unit cubes for which the following question about rational $y$ is complete for complements of recursively enumerable sets.

> Starting at $y$, is there an infinite sequence of real states with every consecutive pair in $R$?

Only two coordinates of $y$ vary. They have the form $(t,t^2)$ for $t=b^{-n}$ with $n$ a positive integer and $b$ fixed. The set of viable starts is compact and convex, but it cannot be described by a finite Boolean combination of polynomial inequalities, even with real coefficients. We also obtain fixed wall slopes for comparing whole-number puzzle budgets.

The [one-sided version](../gates/fixed_guard.md) reduces the state to eight coordinates and the corresponding fixed-slope puzzle family to nineteen sliders. The exact product proof here also gives a variant for arbitrary real input.

## Where the variable coefficient occurs

Use a fixed universal machine with unary inputs consisting of $n$ copies of symbol one. For example, decode a positive integer as a binary program and data after deleting a leading one, then simulate them. This encoding need only be effective. The unary string can be very long. Use the [two-stack simulation](../gates/two_prior.md#a-planar-machine-with-separated-cases) with base $b$ and digit one for that symbol. Its right stack has value
$$
v=\sum_{i=1}^n b^{-i}=\frac{1-t}{b-1}.
$$

Take the [eight-coordinate construction with a flag](survival_prior.md#one-polytope-two-directions-of-propagation). It has four numbers $x$, three stored components of a distribution $p$ on states numbered from zero, and a flag. The machine fixes its continuation relation. Its start step chooses an arbitrary distribution $p$ and sets
$$
x=\tfrac12(\mathbf1+c-(p\cdot c)\mathbf1),\qquad c=(0,0,v/2,1/2).
$$
Varying $t$ changes only that start rule. Its sole nonlinear term in the joint input and choice is $p_2t$. We will enforce this product by repeated linear checks in five additional coordinates.

## Multiplication checked in finite time

Let $r=1/b$. Guess $a\in[0,1]$ for the product. Initialize the five additional coordinates to $(A,D,F,H,J)=(a,p_2,t^2,t,1)$. At every continuation impose two linear inequalities and apply the linear update
$$
\pm(1-r)(A-D)\le F-2H+J,\qquad
(A',D',F',H',J')=(rA,r^2D,F,rH,r^2J).
$$
All values stay in the unit cube. Thus the check at continuation number $k$, counting from zero, is
$$
(1-r)r^k |a-r^k p_2|\le(t-r^k)^2.
$$
At $k=n$ this forces $a=t p_2$. Conversely the correct product passes every check. For $k\ne n$ we have $|t-r^k|\ge(1-r)r^k$ and $p_2\le1$. The extra factor $r^k$ on the left is essential to this estimate.

## Fixed transition rules

On the initial slice use flag zero, $x=(t,t^2,0,1)$ and all other stored coordinates zero. In the **definition** of the start relation let the first two entries $T,U$ range independently over the unit interval. We request survival at particular initial points satisfying $U=T^2$. This avoids imposing a nonlinear condition on the polytope.

* From that initial slice choose $p$ and $a$. Set the flag to $1/2$ and the five entries to $(a,p_2,U,T,1)$. Set the new $x$ by the start rule above with $v=(1-T)/(b-1)$ and the **affine** expression $(p_2-a)/(2(b-1))+p_3/2$ in place of $p\cdot c$.
* On continuation keep the flag at $1/2$. Impose the fixed [distribution and upper-bound constraints](survival_prior.md#one-polytope-two-directions-of-propagation) with the five-entry check and update. First omit the machine guard $x_3\ge1/2$.

Require all coordinates in the unit cube and take the convex hull of the two transition sets. From flag zero every transition is a start and from flag $1/2$ every transition is a continuation. To give the relation interior include one further box in that convex hull. Its source flag lies in $[0,1/2]$, target flag in $[3/4,1]$, and all other entries range over the cube. Every target flag is at least $1/2$ and the excess of the target flag over $1/2$ is at least twice the source's excess. No infinite sequence can ever have a flag strictly above $1/2$. On an infinite sequence the added box therefore has zero weight at every step.

Call this fixed full-dimensional rational polytope $R_0$. It always allows infinite survival from the specified points. Take the correct product and a stationary distribution for a choice of one action in each of the four states. After the launch choose zero for all future $x$ and keep that distribution. Now cut $R_0$ once by $x_3\ge1/2$ on the source, giving $R$. This preserves interior and accepts the initial slice. On every infinite path the multiplication check forces the correct launch, so the [forward and backward estimates](survival_prior.md#one-polytope-two-directions-of-propagation) give survival exactly in the nonhalting case. Conversely every infinite witness in that construction extends with the correct five entries. Each finite horizon in the new system is a rational LP. By compactness, failure of infinite survival is witnessed at a finite horizon, proving the stated completeness.

The survivor set equals the intersection of the nested compact convex sets of starts admitting each finite length. If it were semialgebraic, restricting to the polynomial input curve would give finitely many intervals and isolated points on the real line. Membership on $b^{-n}$ would be eventually constant. Every eventually constant subset of the positive integers is decidable, a contradiction. In particular this compact convex set has no description as a projection of finitely many polynomial inequalities either, by real quantifier elimination.

## A version for every real input

With six auxiliary coordinates one can check $a=Tp_2$ on the entire parabola $U=T^2$, $0\le T\le1$. At launch split
$$
(1+U,1-U,2T)=u+v,\qquad u_0+u_1=2p_2,\qquad u_2=2a .
$$
For each of these two triples keep its first component constant and rotate its last two by the matrix with rows $(3/5,-4/5)$ and $(4/5,3/5)$. Require that the first component dominates the second at every step. Bound the entries by $[-2,2]$ and rescale affinely to the unit cube.

The rotation has infinite order. Otherwise twice the cosine, $6/5$, would be a rational algebraic integer, by summing a root of unity and its inverse. Its forward powers are dense on the circle by the irrational rotation theorem. Thus an infinite sequence of checks is equivalent to each triple having first coordinate at least the Euclidean norm of the last two. The specified sum saturates that inequality. Equality in the triangle inequality forces both triples to be nonnegative multiples of the sum. The multiplier for $u$ is $p_2$, so $a=Tp_2$. The proportional split indeed works. This second method only guarantees exactness over an infinite horizon.

## Eleven coordinates

The construction so far uses thirteen state coordinates. For the announced bound use the [five-coordinate construction](five_survival.md) instead of the eight-coordinate version, retaining a **separate** flag in addition to the five checking entries. Now the startup distribution has just the two stored entries $\theta$. Do not use the auxiliary interior transitions of the five-coordinate construction. Use its genuine continuations, restricting the flag to $1/2$ on both ends and adding the five checking equations and inequalities. Use the same flag box as before for full dimension.

For clarity, use the unscaled five-coordinate notation of that paper. At the source of the launch take $x_0=3$, $x_1=3-4T$, $x_2=3-4U$, $\theta=(\gamma,0)$ and flag zero, with all checking entries zero. The two varying entries in the unit cube are therefore $T,U$. The launch chooses $\theta'$ in the allowed triangle. Its new values are
$$
 x'_0=x'_1=-\frac{\theta'_2-a}{2(b-1)},\qquad
 x'_2=x'_0+\frac{1-T}{2(b-1)} .
$$
Here $b$ continues to denote the stack base, independent of the rescaling of the stochastic action rows. Initialize the checker with $D=\theta'_2$ in place of $p_2$. Require the source guard $x_3=x_0+1/2\ge0$ for the restricted relation. After the checker forces $a=T\theta'_2$, this is exactly the launch in that proof. Its absorbing halt case ensures unrestricted survival, and its normalized estimate and backward construction give the same nonhalting criterion. Scale the five original coordinates into their unit intervals as there. The whole input slice still varies quadratically in just two entries.

## Physical implication

Use the [shorter encoding with a single extra cut](../gates/two_integer.md#thirteen-sliders) with $d=11$, replacing the initial bound $E(0)$ throughout by $E(y)$ for the specified starting point. Its entries still lie between one and two and have fixed sum. The interior witness and the discount calculation use just those bounds and the availability of a plain infinite path. The two devices require $2(d+1)+1=25$ sliders. All slopes and the extra cut stay fixed. The input affects only the upper bounds of two entries and their balancing entry in $E(y)$. Thus even eventual agreement of solution counts at whole budgets is undecidable in a family given by **one rational parameter with quadratic dependence**.

## Scope and reproducibility

The [algorithm for linear constraint loops by Karimov, Ouaknine and Worrell](https://arxiv.org/pdf/2612.11770#page=1) tests whether all executions terminate **from all starting states**. For our bounded convex relation one can settle that question by looking for a diagonal pair, as [averaging shows](survival_prior.md#why-the-initial-condition-matters). Asking about one designated point changes the quantifiers. The proof here also requires weak inequalities, real trajectories and arbitrarily long time. The input controls precision. No priority, practical manufacturing or finite measurement claim is made.

Run `python -B lab/test_fixed_survival.py`. The [tests](../../lab/test_fixed_survival.py) exercise the five-entry check with correct and incorrect products and solve eight exact finite LPs for the [illustrative doubling machine](survival_prior.md#small-independent-check). For that toy machine the variable stack value itself is $t$, so the cost term uses the guessed product directly. The program eliminates the checking coordinates by their linear recurrences. Only the right sides of the resulting LP vary with the two input values for a fixed horizon. These tests concern the flagged construction before adding the interior box. They do not simulate the universal machine or prove the reduction in Lean.
