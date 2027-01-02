# Infinite survival in five real coordinates

Given one closed rational polytope of allowed successive states in the unit cube, can a trajectory starting at zero go on forever? **Five state coordinates suffice for undecidability.** A single added halfspace changes an always-surviving family into this decision problem. Both relations have interior. The reduction works with real trajectories and weak inequalities alone.

This sharpens the [seven-coordinate construction](survival_prior.md#seven-coordinates-with-interior). It gives [two openings and thirteen sliders](../gates/two_integer.md) for integer-budget comparison. The argument has two steps. Normalize away the shrinking amplitude of a planar machine. Then merge one component of the backwards distribution into the forward values. That component can be chosen afresh in each transition because its coefficient in the invariant is exactly zero.

## Starting data

Use the [two-stack simulation](../gates/two_prior.md#a-planar-machine-with-separated-cases) and the [four lists of stochastic actions](survival_prior.md#a-machine-with-a-test-on-the-next-minimum). In the planar simulation include a small closed rational rectangle around the halt point $(2,0)$, disjoint from every running rectangle. Give it constant update $(2,0)$. Use this extra case when constructing the linear forms, so halt remains encoded forever. The initial code is $t_0=(0,v_0)$ for the finite input. Running codes $t=(u,v)$ satisfy $0\le u<1$, $0\le v\le1/2$.

For precision, let $A_i$ be the finite lists of positive probability rows for $0\le i\le3$, put $P_i(x)=\min_{a\in A_i}a\cdot x$, and put $b=8K$ with $K$ the positive integer from that construction. All rows have $a_1>1/2$. For
$$
\phi=(0,u,v,1),\qquad \phi'=(0,u',v',1)
$$
at successive codes,
$$
bP(\phi)=B\mathbf1+\phi',\qquad 0\le B\le 2b .
$$
Indeed the common row and common correction cancel on subtracting coordinate zero from the other three outputs. The added halt rectangle keeps this identity valid at every subsequent step, and $B=bP_0(\phi)$ has the displayed bounds because every component of $\phi$ lies in $[0,2]$. We use monotonicity, positive homogeneity, concavity of each $P_i$, and $P(x+c\mathbf1)=P(x)+c\mathbf1$ for any real $c$.

## A projected distribution inequality

Use distributions $p,p'$ indexed from zero and let
$$
Q=\operatorname{conv}\{(a,e_i):a\in A_i,\ 0\le i\le3\},
$$
where $e_i$ is a unit distribution. Then $p\cdot\phi\ge p'\cdot P(\phi)$ for $(p,p')\in Q$. Check each listed point and take convex combinations. Given any $p'$, attain equality by choosing one minimizing action at each index $i$ with weight $p'_i$.

Store only $\theta=(p_1,p_2)$. At one transition allow $(\theta,\theta',d)$ to belong to the linear image of $Q$ given by
$$
\theta=(p_1,p_2),\quad \theta'=(p'_1,p'_2),\quad d=bp_3-p'_3.
$$
The scalar $d$ is local to this transition. Expanding the distribution inequality gives
$$
d\ge B+\theta'\cdot t'-b\theta\cdot t. \tag{1}
$$
There is no remaining dependence on the separate omitted probabilities. In particular (1) holds even if witnesses for consecutive transitions disagree about an omitted component of the intervening distribution.

Choose a rational $\gamma$ strictly between $1/2$ and the least $a_1$ of any action. Require all stored pairs to lie in
$$
D=\{(\theta_1,\theta_2):\theta_1\ge\gamma,\ \theta_2\ge0,\ \theta_1+\theta_2\le1\}.
$$

## One relation and one extra inequality

A state stores three values $x_0,x_1,x_2$ and two entries of $\theta\in D$. Always set $x_3=x_0+1/2$ when using the four-vector $x$. Store these five coordinates in the unit cube.
$$
\left((3-x_0)/4,\ (3-x_1)/4,\ (3-x_2)/4,\ \theta_1-\gamma,\ \theta_2\right).
$$
The initial stored point zero therefore represents $x_0=x_1=x_2=3$ and $\theta=(\gamma,0)$.

Form the convex hull $R_0$ of the following three rational polytopes of transitions. Their descriptions use the unscaled variables above.

1. **Launch.** From the initial point, choose any $\theta'\in D$ and set
   $$
   x'=\tfrac12(\phi_0-(\theta'\cdot t_0)\mathbf1).
   $$
   Here $\phi_0$ denotes the four-vector of the initial code.
2. **Continue.** Require $x_0,x_1,x_2,x'_0,x'_1,x'_2\in[-1,1]$. Choose a local $d$ from the projection of $Q$ above for $(\theta,\theta')$ and require
   $$
   x'\le bP(x)-\tfrac12 d\mathbf1. \tag{2}
   $$
   Include all four inequalities, expanding each minimum into its list of linear inequalities.
3. **Additional interior.** Use any $x_0,x_1,x_2\in[2,5/2]$, $x'_0,x'_1,x'_2\in[0,1/4]$ and $\theta,\theta'\in D$.

The restricted relation is
$$
R_1=R_0\cap\{x_3\ge0\}.
$$
The added inequality tests the source. All auxiliary variables can be projected out by rational polytope operations. The third set gives both $R_0$ and $R_1$ interior in the ten-dimensional space of transitions. From the prescribed initial point only a launch is possible, since the other source sets have $x_0<3$.

## Why convex mixtures cannot postpone a halt

Fix any step of the true coded computation. For **every** transition in $R_0$ there exists a scalar $d$ satisfying (1) and (2) at that step. For continuation transitions this was just proved. On either remaining set take $d=2b+2$. Indeed the right side of (1) is at most $2b+2$ by nonnegativity and the code bounds. Every input coordinate is at least two, so every right side in (2) is at least $2b-(b+1)=b-1$, while every output coordinate is at most one. Both inequalities survive convex combinations, by using the corresponding combination of the witnesses $d$ and concavity of $P$.

For any path, at time $k$ after launch with true code $t_k$ and vector $\phi_k$, we claim
$$
x\le \tfrac12(\phi_k-(\theta\cdot t_k)\mathbf1).
$$
Launch gives equality at $k=0$. Apply (2) and then (1) to obtain
$$
x'\le \tfrac12\left(\phi_{k+1}+
(B-b\theta\cdot t_k-d)\mathbf1\right)
\le \tfrac12\left(\phi_{k+1}-(\theta'\cdot t_{k+1})\mathbf1\right).
$$
At the first halt the code is $(2,0)$, forcing $x_3\le(1-2\gamma)/2<0$. There can be no next transition in $R_1$.

## Attaining every valid horizon

For any desired $N$ steps after launch, set $p_N=e_1$ and work backwards. At each $k<N$ choose $p_k$ attaining equality against $p_{k+1}$ in the inequality for $Q$ at $\phi_k$. Every projected pair lies in $D$ because each chosen mixture of actions has probability at index one greater than $\gamma$, and $e_1$ also satisfies the bound.

Use these projections and set $x=\tfrac12(\phi_k-(\theta\cdot t_k)\mathbf1)$ at each time. The entries lie in $[-1,1]$ because both subtracted quantities are in $[0,2]$, and $x_3=x_0+1/2$. Equation (1) is tight throughout, making (2) tight as well. Launch and all $N$ genuine continuation transitions therefore exist in $R_0$. In $R_1$ each continuation from a running code is legal because $\theta\cdot t_k\le1$.

Thus $R_0$ admits paths of all lengths, even for a halting machine thanks to the absorbing rectangle. In $R_1$ a first halt at time $r$ allows exactly $r+1$ transitions including launch before blocking the next. If the machine never halts, all finite lengths are possible. Compactness and closedness turn arbitrarily long paths from zero into one infinite real path by a diagonal subsequence. The [universal machine reduction](../gates/two_prior.md#a-planar-machine-with-separated-cases) gives undecidability, and failure is recursively enumerable by testing successive finite horizons with rational linear programs.

## Lean scope

[FiveSurvival](../../proofs/FiveSurvival.lean) uses [Survival](../../proofs/Survival.lean) as a prefix on standard input. The module proves the inequality for projected distributions and its attainment. The projection can conceal different probabilities. A forward inequality still applies to convex mixtures. A backward choice realizes every legal finite horizon and the first halt gives the predicted first failure. The abstract model assumes ordered arithmetic and mixing laws, the update identity and bounds on the codes and probabilities. Concrete scalar instantiation, compiling the universal machine, the separate launch product check, compactness and transfer to actual geometry and undecidability remain outside this module.

This is a mathematical construction for exact real paths. A single prescribed starting point and weak inequalities are part of the claim. Neither finite resolution nor a physical controller is assumed.
