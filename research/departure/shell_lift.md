# One extra dimension unlocks a spherical shell

Take a target $K=C(S^2\times[-1,1])$. At the tip every direction and every height coincide. Away from it the player specifies a radius, a unit vector and a height. Any continuous command path is allowed, with the original clock. Prescribe any initial pose above the first reading, leave the final pose free, and reverse the motion to reset. There is no bound on hidden effort and no requirement of a continuous standard setup.

**The least dimension of a boundaryless pose manifold is five.** Use the [semialgebraic chart model](exit_links.md). The [four-dimensional cone test](cone_fold.md#complete-four-dimensional-cone-test-without-a-section) rules out four. The link is a spherical shell whose double is $S^2\times S^1$, with infinite fundamental group. Smaller dimensions fail by dimension of the image. We construct a decoder on $S^5$. It follows that when arbitrary pose dimensions are allowed, finiteness of the fundamental group of the **double** is no longer necessary.

This target also illustrates the cost of registration. Its tip link is not 2-connected, so [a continuous section with exact departure](section_links.md) is impossible in any pose dimension. The construction below never asks for such a section.

## A map from the four-sphere to the shell

First solve the problem on the link itself. Write
$$ S^4=\{(r,X)\in\mathbb R\times\mathbb C^2:r^2+|X|^2=1\},\qquad R=|X|. $$
Use the unit Hopf map $H(u,v)=(|u|^2-|v|^2,2u\bar v)$, identifying $\mathbb R\times\mathbb C$ with $\mathbb R^3$. Write
$$ Y=R H(X/R),\qquad Q=(X_1^2+X_2^2)/R $$
when $R>0$ and set both to zero otherwise. We have $|Y|=R$ and $|Q|\le R$.

Set $z=r+iY_1,\ w=Y_2+iY_3$, so $(z,w)\in S^3$. The reading is
$$ F(r,X)=\left(H(z,w),\ \frac{\operatorname{Re}Q}{\max(1/2,|Q|)}\right). $$
It is continuous and semialgebraic. The two hidden phases have different jobs. A common phase on $(z,w)$ sets how much height is available. A common phase $e^{i\theta}$ on $X$ multiplies $Q$ by $e^{2i\theta}$ and selects the actual height.

For a given base vector $p\in S^2$ take any unit representative $(a,b)$ with $H(a,b)=p$. Its full fiber consists of $(z,w)=(a,b)e^{it}$. This follows by recovering the two moduli and their relative phase. The representative can be chosen smoothly in local charts by requiring one nonzero coordinate to be positive real, and continuously along any path by subdividing and matching phases. The same observation will apply to $X/R$.

Direct expansion gives
$$
A=|Q|^2=R^2-Y_3^2=Y_1^2+Y_2^2
=(\operatorname{Im}z)^2+(\operatorname{Re}w)^2
=\tfrac12+\operatorname{Re}(D e^{2it}),\qquad D=(b^2-a^2)/2.
$$
Thus some phase always has $A\ge1/2$ and allows every height by adjusting the phase of $X$. This proves surjectivity. The constant $1/2$ in the **denominator** makes the full height range available already at $A=1/4$. Attaining full height does not force a discontinuous choice of a maximizing direction as $D$ passes through zero.

## From any pose with positive amplitude

Consider a continuous path $(p(s),h(s))$, $0\le s\le1$, with initial pose and $A_0>0$. Choose $(a(s),b(s))$ as above, and let $t_0$ give the prescribed $(z,w)$ initially. It is enough to choose $t(s)$ continuously with
$$
 A(s)\ge M(s)=\max(h(s)^2/4,\min(A_0,1/4)).
$$
Indeed $A\ge M>0$ ensures $R>0$. Choose a continuous reference $X_*$ over the path $Y$, with modulus $R$, and write $Q_*$ for its quadratic reading. The desired argument of $Q$ can be either sign of
$$ \arccos\left(h\max(1/2,\sqrt A)/\sqrt A\right). $$
Pick the sign matching the initial pose, then lift the ratio of this desired unit phase to $Q_*/|Q_*|$ through the circle squaring map, starting at the prescribed multiplier on $X_*$. Continuous arguments along intervals exist by local charts. This recovers exactly the prescribed height.

Here is the choice of $t$. On the closed set where $|D|\ge1/4$ require
$$
 e^{2it}=\frac{\bar D}{|D|}e^{i\alpha},\qquad
 |\alpha|\le\arccos\!\left(\max(-1,(M-1/2)/|D|)\right).
$$
Use the constant initial principal argument of $D(0)e^{2it_0}$ clipped to these symmetric limits, taking zero as the constant if time zero is outside the set. If time zero belongs, clipping leaves its value unchanged because the starting pose is feasible. Otherwise prescribe $e^{2it_0}$ separately there. Extend the resulting circle values over every complementary interval by shortest arcs, staying constant on any terminal gap. This is continuous even at accumulated gaps, since short gaps have close endpoints. Everywhere else $A>1/4$ automatically. Lift through squaring with initial value $e^{it_0}$. This completes the construction.

## Departing when the amplitude vanishes

Here $h(0)=0$ and $|D(0)|=1/2$. Work first on a short interval with $(a,b)$ a smooth local choice as a function of $p$. At fixed $p_0$ the identity above gives $A=\sin^2(t-t_0)$. We need only reach a time with $A>0$ before applying the previous construction to the rest of the path.

At a nonpole choose $X_*(p,t)$ smoothly near the initial pose, agreeing there with the given $X$. Then $Q_*(p_0,t_0)=0$ and $|\partial_t Q_*|=1$. First suppose $\operatorname{Re}\partial_t Q_*=0$. Take
$$
 \delta(s)=\sqrt{s+|p(s)-p_0|+|h(s)|},\qquad t(s)=t_0+\delta(s).
$$
For positive small $s$,
$$
 Q_*(p(s),t(s))=\delta(s)\,\partial_t Q_*(p_0,t_0)+O(\delta(s)^2).
$$
Its unit phase tends to $i$ or $-i$, and $h/\sqrt A$ tends to zero. The desired argument above has a sign tending to that same phase. The ratio therefore tends to one. Take its square root tending to one to obtain a continuous departure, including at the original pose.

At a pole $R=0$ the reference $X_*$ need only be continuous for positive times. The same $\delta$ works. The vector $(Y_1,Y_2)$ is smooth in $(p,t)$ with unit derivative norm in $t$ at the initial zero, so $\sqrt A/\delta\to1$. Either argument sign works, and any continuous square root on the positive interval suffices since $|X|=R\to0$.

Finally consider a nonpole where $\operatorname{Re}\partial_t Q_*\ne0$. Solve $2\operatorname{Re} Q_*(p,t)=h$ for $t$ locally by the implicit function theorem, staying at $A<1/4$. If the short lift ever has positive amplitude, continue from such a time. If it stays entirely at zero, the height was zero there. During this same interval rotate $X_*$ by a continuous common phase from the identity to a phase making $\partial_t Q_*$ purely imaginary at the final point of the interval. The derivative is nonzero there by the fixed-base sine identity, and rotation multiplies it by the square of the phase. This changes no reading. Restart at that point by the first zero-amplitude construction. Take each initial interval strictly shorter than the remaining time. No pause has been inserted and no smoothness of the requested path was used.

## Returning to the cone

Suspend the source once. Read the radius as $1-|u|$ for suspension coordinate $u\in[-1,1]$ and the direction by $F$. Keep the initial hemisphere. At a tip either compatible hemisphere can be used, subject to the initial pose. On every interval of positive radius use the shell construction, starting at the prescribed direction when present. Otherwise choose a lift at one interior time and proceed both ways. For open ends use successive compact subintervals. All coordinates converge to the chosen suspension point as the radius tends to zero, including at accumulations of visits. This yields the promised decoder on $S^5$. Round spheres and interval products can be identified semialgebraically with polyhedra by radial normalization and products.

One can first [track the intermediate closed five-sphere by loose polyhedra](section_extension.md#extending-a-known-physical-solution-and-counting-bodies) and then compose decoders. This gives an upper bound of $14+5=19$ moving bodies for the mathematical model in one connected enclosure. Pick a section endpoint on the **intermediate** sphere only. This preserves arbitrary initial poses. The proof concerns exact tracking by a decoder with knowledge of the initial pose and path. It gives no minimum body count, terminal pose control, tolerance estimate or physical trial.

[Tests](../../lab/test_shell_lift.py) check the two phase identities, arrivals from poles and both kinds of nonpolar zeros, and why normalizing by the maximum of each individual base circle instead can fail. These are algebraic and numerical checks. The path proof is mathematical and awaits independent review. We make no historical priority claim. The general [boundary-link question](../open_questions.md) remains open.

## Formal scope

[ShellLift.lean](../../proofs/ShellLift.lean) proves the suspension equivalence for sections and, under interval exhaustion and compactness hypotheses, departure. It checks gluing over countably many positive intervals, the ordinary suspension obstruction to arbitrary ends, cosine clipping and polynomial identities on integer numerators. The [quotient construction](cone_endpoints.md) changes that obstruction. Real interval exhaustion, lifting circle phases, zero-amplitude departures, manifold recognition and the physical implementation remain external.
