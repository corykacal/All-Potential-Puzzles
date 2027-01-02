# Exact computation by translated surfaces

A plate slides horizontally in two directions. A bar slides vertically. With the right faces, the only possible height of the bar is the product of the plate coordinates. Use other profiles for addition, minimum, or **any continuous function of two inputs**. A contact expresses an equation, with no assumption about which side drives.

## Result

Use closed rectangular translation guides at fixed orientation, with no other degrees of freedom. The bodies are connected, bounded, three-dimensional solids equal to the closures of their connected interiors. Boundary contact is legal. Each logical wire takes values in a closed interval, scaled to $[0,1]$. A constant wire may be fixed. A gate takes two wires as inputs and makes one new output wire. Inputs can be repeated and shared.

For any finite acyclic circuit of continuous gates and any interval restrictions on its wires, there is a system of rigid solids whose **entire configuration space projects homeomorphically** to the feasible primary inputs. For $n$ input wires and $g$ gates it uses at most $n+2g$ moving solids and $6g$ contact fields. There is one bar per wire and one plate per gate. Output values, including intermediate results, are actual bar positions. No additional joints couple the bodies.

For continuous piecewise affine gates on rational subdivisions with rational coefficients, all solids can be rational polyhedra. For polynomial gates one can use semialgebraic solids. The general continuous assertion allows arbitrary continuous surface profiles, potentially encoding infinitely much information. All statements use ideal guides and exact contacts. A real mechanism could jam, have backlash, or lose a branch under a small shape error.

## Two contact fields for an equation

Let a plate translate by $(x,y,0)$ and a bar by $(0,0,-z)$. We want $z=f(x,y)$ for $0\le x,y,z\le1$. Extend $f$ to the plane by clipping its arguments to $[0,1]$. Take a continuous nondecreasing $\omega:[0,\infty)\to[0,1]$ with $\omega(0)=0$ and
$$|f(a)-f(b)|\le\omega(\|a-b\|_\infty).$$

One choice is the maximum oscillation over pairs of points of the unit square within the given distance. It tends to zero at zero by uniform continuity. Splitting a straight segment gives subadditivity, hence continuity everywhere. Clipping does not increase distances. For Lipschitz constant $M$ take $\min(1,Mr)$ at distance $r$. For the product $xy$ one can take $M=2$.

Make one field for each sign $\sigma\in\{1,-1\}$. Give the plate and bar respectively these solid cores in local coordinates.

$$
\begin{aligned}
 A_\sigma&=\{(u,v,w): |u|,|v|\le1,\quad -8\le\sigma w\le-\omega(\|(u,v)\|_\infty)\},\\
 B_\sigma&=\{(s,t,r): |s|,|t|\le3,\quad \sigma f(s,t)\le\sigma r\le8\}.
\end{aligned}
$$

An interior intersection requires $(s,t)=(x+u,y+v)$ and $r=w+z$. Hence
$$\sigma z>\sigma f(s,t)+\omega(\|(u,v)\|_\infty)\ge\sigma f(x,y).$$
Conversely, under this strict violation, take $u=v=0$ and $\sigma w$ strictly negative and sufficiently close to zero. The resulting point is interior to both translated cores. Thus the two fields together enforce exact equality. Each core has connected interior, since every vertical section reaches a common thick slab at its back.

## Connecting every feature

Assign each gate a horizontal grid row and each wire a column, both with pitch 400. At each gate use two fields per comparison to a bar. For the first two comparisons take $f(x,y)=x$ and $f(x,y)=y$ against the input bars, even if both are the same bar. Use the required function against the output. Within one row-column crossing assign the six possible field centers distinct horizontal offsets from $-125,-75,-25,25,75,125$ along the first coordinate.

At each used field connect the plate core by a rod running from $(0,0,-7\sigma)$ to $(-12,0,-7\sigma)$, then vertically to $(-12,0,-24)$. Connect the bar core from $(0,0,7\sigma)$ to $(12,0,7\sigma)$, then vertically to $(12,0,24)$. Thicken every rod by adding the cube of radius $1/4$ in sup norm. At heights $-24$ and $24$ use square beams of half-width 1 along the plate row and bar column respectively, long enough to reach all assigned grid crossings. Extend the row beam by 150 past each end. At each assigned crossing add a transverse bar beam at height 24, half-width 1 along the second and vertical axes and half-length 150 along the first axis, joining the displaced field posts to their column. Give an unused wire just a beam.

The horizontal rods are at the backs of their own cores. The opposite core ends at most two units into that half of the field after translations. Vertical posts clear the opposing cores and rods by their opposite horizontal offsets, and a beam clears every opposing feature by height. All core and post projections stay within 14 of their field centers. Distinct plate rows cannot touch each other and neither can distinct bar columns. Each join on one body has positive volume.

## Why every lifted path is unique

Each plate's coordinates equal its input values, and each output equals the specified function. Induction in gate order gives exactly one lift of each feasible primary input. The inverse to projection is evaluation by a finite composition of continuous functions, so it is continuous. Output tests can be imposed by reducing the permitted stroke on any chosen wire. A fixed output means a fixed bar.

Apply the homeomorphism pointwise to paths with the uniform topology. This is again a homeomorphism, since the spaces of configurations are compact metric. Any cost using only the input histories is unchanged. So are all homotopies constrained by such a cost, and all evaluations at specified times. Hidden bars may undergo large or infinite variation. Pricing them can change the answers.

## Finite descriptions

For a polynomial use addition, multiplication and rescaling over bounded intermediate intervals. For an inequality on a polynomial value use a final interval test. Minimum and maximum implement disjunction and conjunction for nonpositive residuals. This covers finite unions of basic closed polynomial sets in a box. In the piecewise affine case choose rational slope bounds for the profiles. The construction uses only polyhedra and applies to **every finite rational polyhedral union**, by combining the affine inequalities for each part.

For a small test take a triangle boundary in $[0,1]^2$. Compute $\max(0,x+y-1)$ and $\min(x,y,|1-x-y|)$ and require both zero. The first excludes the exterior above the hypotenuse. The second removes the interior. Evaluating the same circuit at any point of the remaining loop lifts it uniquely. There is no auxiliary choice in a corner. Compare the [face construction](../spaces/face_lift.md), which also supports a separate visible toggle score.

[King, Theorem 2.1](https://arxiv.org/pdf/math/9811138#page=6) already gives strongly functional cabled linkages for polynomial maps on compact input domains. [Caine](https://cdn.aaai.org/Symposia/Fall/1992/FS-92-03/FS92-03-021.pdf) gives the motion-constraint perspective on shape design. The claim here concerns one planar plate per gate, ordinary bar motion and a constant number of explicit solid contacts per continuous gate. The geometric proof is outside Lean. No manufacturing, historical priority or hands-on validation is claimed.
