# Three chords, three thresholds

Draw three strokes on flat disks. A shortest play takes **60 mm**. With **80 mm** two previously separate plays can be changed into one another. With **100 mm** a loop of such changes can be filled. With **120 mm** an entire sphere of plays can be filled. Every threshold is exact, even if the dials can turn during a stroke without cost.

The same two gear patterns as [Seven or Nine](../boards/interface_play.md) give seven or nine families of shortest solutions. The sleeves in that game keep the families separate at every price because a winding is recorded. Here a pen can cross the center of a disk. There is no winding record to preserve. What remains is a geometric price for crossing to the opposite side.

This paper computes the topology of **all affordable plays**, including the changes when more travel is allowed. A general result below replaces any nonsingular square integer array of dial couplings by independent circles with specified numbers of divisions. The replacement respects all budget inclusions, giving the complete integral homology calculation.

## Try it with three paper disks

Draw concentric circles of radii 10 and 30 mm on each of three disks. Use the same zero bearing on all three and measure angles in turns. A tick strip of 63 equal parts is convenient for both versions. Transparent overlays keep marks and trial strokes separate. Use three dials $x_1,x_2,x_3$ modulo one. For the first version set $s=1$, and for the second use $s=-1$.

| Drawing | Start, 10 mm circle | Finish, 30 mm circle |
|---|---:|---:|
| 1 | $2x_1$ | $x_2$ |
| 2 | $2x_2$ | $x_3$ |
| 3 | $2s x_3$ | $x_1$ |

A play contains the dial settings and the three continuous, oriented strokes in their respective closed disks. Use any curves, including reversals and pauses. Score their total Euclidean length. The marks constrain only the two ends, so crossing a circle in the middle of a stroke is legal. The strips and dials implement a marking rule. No gear teeth are needed to try it.

**Challenge.** Start with every dial at zero and every stroke straight up the zero bearing. Set $N=7$ for the first version or $N=9$ for the second. At the other solution the dials are $(1,2,4)/N$ and all three strokes are again radial. How small can the maximum travel be while changing the first solution continuously into the second? The limit applies to each complete drawing along the change. The cost of erasing and redrawing the paper is irrelevant.

**Answer.** Use $x(t)=t(1,2,4)/N$, $0\le t\le1$, drawing the straight segments each time. The first two are always 20 mm. The last grows from 20 mm to 40 mm straight across the center at $t=1/2$, then returns to 20 mm. Thus 80 mm suffices. The proof below establishes necessity even with paid or unpaid moving dials.

### Two harder versions

Give the three finish-minus-start angular differences real lifts $y=(a,b,c)$. For a prescribed choice use

$$
x_1=(4s a+2s b+c)/(1-8s),\qquad
x_2=2x_1+a,\qquad x_3=2x_2+b .
$$

Reduce the dials modulo one only for marking. Use straight strokes. These formulas give a continuous family.

* **Loop.** Trace the boundary of the square $0\le a,b\le1$, $c=0$. Every drawing costs at most 80. Can this loop of drawings shrink to a point through affordable drawings? The smallest possible allowance is 100.
* **Sphere.** Use all six faces of $0\le a,b,c\le1$. Each drawing costs at most 100. Filling this sphere of drawings needs 120.

A filling assigns a play continuously to every point of the enclosed square or cube, agreeing with the prescribed boundary. Applying the same formulas throughout supplies the upper bounds. The lower bounds concern **any** continuous fillings, including ones unrelated to these formulas.

| Budget in mm | Full space up to homotopy | Betti numbers for Seven | Betti numbers for Nine |
|---|---|---|---|
| Below 60 | Empty | — | — |
| $[60,80)$ | $N$ points | $(7,0,0,0)$ | $(9,0,0,0)$ |
| $[80,100)$ | $2N+1$ circles joined at a point | $(1,15,0,0)$ | $(1,19,0,0)$ |
| $[100,120)$ | Three-dimensional torus with $N$ disjoint open balls removed | $(1,3,9,0)$ | $(1,3,11,0)$ |
| $[120,\infty)$ | Three-dimensional torus | $(1,3,3,1)$ | $(1,3,3,1)$ |

## Removing dial motion and pen detours

Use $n$ drawing disks and $n$ dials in $\mathbb T^n$, with $\mathbb T=\mathbb R/\mathbb Z$. On disk $i$ the start and finish radii satisfy $0<r_i<R_i$. Nominal start angles are $F x$ and finish angles $G x$ for integer matrices $F,G$. Assume $M=G-F$ is nonsingular over the reals. The three-dial example has

$$
M=\begin{pmatrix}-2&1&0\\0&-2&1\\1&0&-2s\end{pmatrix}.
$$

Allow the dials themselves to follow any continuous paths over a shared time interval $[0,1]$. Read all starts at time zero and all finishes at time one. Between those instants no dial-to-pen contact is enforced. Each end mark may have an independent signed error in a fixed closed interval containing zero and of width less than a turn. Actual endpoints are part of the play, so these errors can be recovered continuously. A fixed dial throughout each play and exact marks are also allowed as a separate version. Use the uniform topology on motions.

Charge total pen travel and optionally any nonnegative linear combination of total dial variations in turns. An unpriced dial is omitted from the sum. The starting settings are free across plays. This last condition matters.

**Deformation at every budget.** Write the dial path as $x_0+\delta(t)$ modulo integers, where $\delta(0)=0$ and $\delta$ is the unique lifted displacement. Let $\alpha,\beta$ be the actual start and finish angle errors. Put

$$
h=G\delta(1)+\beta-\alpha,\qquad p=M^{-1}h .
$$

At deformation parameter $u$ use the dial path $x_0+up+(1-u)\delta(t)$ and scale both error vectors by $1-u$. Rotate each entire pen curve by its component of $u(Fp-\alpha)$. This is the rotation required at the start. At the finish the change is $u(Gp-G\delta(1)-\beta)$, the same number by $Mp=h$. All strokes stay on their disks and retain their lengths. Each charged dial variation scales by $1-u$. The lift operation is continuous in the uniform topology, including at a wrap around zero. This deformation preserves the version with stationary dials too.

At the end the dials are stationary and the marks exact. Interpolate each pen curve pointwise to its constant-speed straight segment between the same ends. Convexity keeps it on the disk. The triangle inequality on each partition bounds its length by the interpolation of the two lengths. Thus cost never increases. Both operations fix the canonical plays of stationary dials, exact marks and straight strokes. This is a strong deformation retraction of every budget at once, allowing arbitrarily many intermediate reversals.

The remaining parameter is $x\in\mathbb T^n$. Put

$$
B_0=\sum_i(R_i-r_i),\quad
f_i(y)=\sqrt{(R_i-r_i)^2+4R_i r_i\sin^2(\pi y)}-(R_i-r_i),\quad
w_i=2r_i .
$$

By the law of cosines the travel is $B_0+\sum_i f_i((Mx)_i)$. Each $f_i$ rises from zero at an integer to $w_i$ at the half-turn and falls back to zero. The worked example has $B_0=60$ and $w_i=20$. The next results need only these endpoint values and monotonicity on the two half intervals.

## Which cells fit?

Work in real mismatch coordinates $y=Mx$ modulo the lattice $\Lambda=M\mathbb Z^n$. This is a torus covering the unit-coordinate torus. Its integer vertices are the finite abelian group $A=\mathbb Z^n/\Lambda$, with $D=|\det M|$ elements. Each unit cell is indexed by a starting vertex and a set $S$ of varying coordinates. Write $w(S)=\sum_{i\in S}w_i$. The maximum extra travel on this cell is $w(S)$, attained at its center.

**Cell rule.** At slack $b=B-B_0\ge0$ keep exactly the cells with $w(S)\le b$. Their inclusion in the affordable mismatch space is a homotopy equivalence. The inclusions commute with every budget increase.

Indeed process all excluded cells in decreasing dimension. Their centers are absent. On each cell push its remaining points radially from the center to the boundary, interpolating along the same rays. Every varying coordinate moves away from its half-turn, so its contribution cannot increase. These deformations fix the boundaries and hence respect every face identification. A retained cell has no excluded face. The result is precisely the indicated subcomplex. Although the individual pushing maps depend on $b$, the canonical inclusions of subcomplexes do not.

This is a lifted version of the coordinate-subtorus construction in [Papadima and Suciu, *Toric complexes and Artin kernels*, §2](https://arxiv.org/pdf/0801.3626#page=6). The base complex here consists of subsets satisfying a single positive weighted bound.

**Radius errors.** In actual travel units a cell enters at $\sum_i R_i+\sum_{i\in S}r_i-\sum_{i\notin S}r_i$. If the painted circles stay concentric and each radius changes by at most $\epsilon$, every entry price moves by at most $2n\epsilon$. The bound is attained by choosing the error signs for a given cell. On the three disks a budget more than $6\epsilon$ from all four nominal thresholds retains exactly the same cell list. Inside those narrow bands previously simultaneous changes can split. For example, with the inner radii 9.9, 10 and 10.1 and the same outer marks, three edge directions enter at 79.8, 80 and 80.2 mm.

### Proof of the three challenges

In the example $A$ is cyclic of order $N$. The row $(4s,2s,1)$ sends the lattice into $N\mathbb Z$ and the third basis vector to 1, so it labels the vertices bijectively modulo $N$. A step in each direction adds $4s,2s,1$ respectively. None is zero. The two radial drawings in the first challenge have labels 0 and $-s$, hence are separate below 80.

At 80 the graph joins all $N$ vertices and has $3N$ edges. This gives the $2N+1$ independent loops. The specified square boundary is a nonzero cellular cycle in that graph. Each pair of opposite edges is distinct since the intervening step changes vertex. It cannot bound until square cells enter at 100. At 100 the two-dimensional skeleton is a deformation retract of the torus with one small open ball removed inside each of its $N$ top cells, by the same radial push. The specified cube boundary has six distinct faces by the identical vertex check. It is a nonzero cellular two-cycle with no three-cell available to fill it. Thus no filling exists below 120. The cell rule transfers both obstructions to the whole spaces of timed plays. At 120 the entire torus is available.

In dimension $n$, if all $w_i=w$, the interval $kw\le b<(k+1)w$ retains the $k$-skeleton, for $0\le k<n$. Its Betti numbers below $k$ are $\binom nj$ in degree $j$, and the top rank is

$$
\binom nk+(D-1)\binom{n-1}{k}.
$$

Lower homology is already that of the full torus. The top rank follows from Euler characteristic using $D\binom nj$ cells in degree $j$. At $nw$ one gets the whole torus. For the cyclic couplings $y_i=x_{i+1}-2s_i x_i$ with $n\ge2$ and signs $s_i=\pm1$, every coordinate step generates the cyclic group of order $2^n-\prod_i s_i$. Indeed the column relations express each preceding step as a signed double of the next one, and the absolute determinant gives the order. Opposite facets of any single lifted $k$-cube are then distinct. Its boundary gives the corresponding sharp filling challenge at $kw$ for $1\le k\le n$.

## Untwisting the gear array while preserving every budget

Order the coordinates by $w_1\le\cdots\le w_n$, breaking ties arbitrarily. In the vertex group $A$ let $h_i$ be the class of the $i$th unit step. Write

$$
H_0=0,\qquad H_i=\langle h_1,\ldots,h_i\rangle,\qquad
d_i=|H_i|/|H_{i-1}|.
$$

The positive integers $d_i$ multiply to $D$. One can read them by adding one direction at a time and counting how many previously separate sets of vertices it joins.

**Theorem.** The entire filtered cell complex of the tilted lattice $\Lambda$ is filtered homotopy equivalent to the product of $n$ circles, the $i$th divided into $d_i$ edges. A vertex costs zero. A cell using an open edge in factors $S$ has grade $w(S)$. Here the two comparison maps **and both homotopies** respect every budget simultaneously.

A general linear change of torus coordinates can destroy the grades. We will adjust the cheapest coordinate only while another one is at a vertex. This frees enough allowance for the adjustment.

### One coordinate at a time

Write $(t,y)\in\mathbb R\times\mathbb R^{n-1}$. Let $\Lambda'$ be the projection of $\Lambda$ onto the last coordinates. Then $\Lambda\cap(\mathbb R\times0)=d_1\mathbb Z\times0$. Lift a lattice basis of $\Lambda'$ to $\Lambda$ and extend the chosen first coordinates to a real linear form $A_0$ on $\mathbb R^{n-1}$. Thus $A_0(v)$ is integral on $\Lambda'$ and

$$
\Lambda=\{(d_1j+A_0(v),v):j\in\mathbb Z,\ v\in\Lambda'\}.
$$

We compare this quotient with the untwisted one of lattice $d_1\mathbb Z\times\Lambda'$. Use two continuous scalar maps, extended coordinatewise. For $m\in\mathbb Z$ and $0\le u\le1$ put

$$
f(m+u)=m+\max(0,2u-1),\qquad g(m+u)=m+\min(1,2u).
$$

Both fix integers and commute with translation by integers. On the unit grid form the continuous piecewise multilinear interpolation $P$ of the integer vertex values $\lfloor A_0(z)\rfloor$, $z\in\mathbb Z^{n-1}$. Write $J(y)=P(g(y))$. For every $v\in\Lambda'$ we have $J(y+v)=J(y)+A_0(v)$, by checking the interpolation on the vertices. Define the maps out and back by

$$
U(t,y)=(t-J(y),f(y)),\qquad V(t,y)=(t+J(y),f(y)).
$$

The translation law proves that each descends to the indicated quotient. In the one-dimensional case the remaining base is a point and no shear is needed.

**Grade check.** Charge $w_i$ precisely for a noninteger coordinate. If $f$ removes any such coordinate in $y$, the saving is at least $w_1$. Otherwise every noninteger entry has fractional part greater than $1/2$, so $g(y)$ is integral in every entry and $J(y)$ is an integer. The first coordinate then keeps its status. Neither map increases the grade.

**The two composites.** Each has the form

$$
(t,y)\longmapsto(t\ \pm[J(y)-J(f(y))],\, f^2(y)).
$$

First interpolate the bracket to zero at fixed $f^2(y)$. It is invariant under the projected lattice. If the base has lost any noninteger coordinate, the saving pays for the first coordinate throughout. Otherwise each noninteger entry originally had fractional part greater than $3/4$, so $g(f(y))=g(y)$ and the bracket is zero. Now move $f^2(y)$ linearly back to $y$, with first coordinate fixed at $t$. No originally integral coordinate moves. This proves both filtered homotopies.

The remaining vertex group is $A/H_1$. Repeat in order, leaving preceding circle factors fixed. The argument respects additive grades even with ties. This proves the theorem.

## All births and deaths with integer coefficients

Measure the budget by excess $b$ above $B_0$. A bar $[a,c)$ in degree $j$ denotes a copy of $\mathbb Z$ in the $j$th homology at each budget $a\le b<c$, with identity maps along that interval and zero outside. The following is an explicit splitting for **this** filtration. We make no general assumption that arbitrary integer persistence has a barcode.

* For every $S\subseteq\{1,\ldots,n\}$ there is one permanent bar
  $$
  [w(S),\infty)\quad\text{in degree }|S|.
  $$
* For each $i$ and each $S$ avoiding $i$ there are
  $$
  (d_i-1)\prod_{j>i}d_j
  \quad\text{copies of}\quad
  [w(S),w(S)+w_i)\quad\text{in degree }|S|.
  $$

Add $B_0$ to finite endpoints to get actual travel. For Seven and Nine the cheapest direction alone generates $A$. Every finite bar therefore lasts exactly the cheapest half-turn charge, independently of which of the three disks is smallest. Moving one radius can change the lifetimes of holes that first appear on the other two disks.

**Proof.** Give the $i$th subdivided circle its ordinary integral cellular complex. A spanning path of $d_i-1$ edges gives independent vertex differences, completed by one root vertex. The same path edges together with the whole oriented cycle give a basis upstairs. All vertices have grade zero and all edges have grade $w_i$. This splits the complex into a permanent vertex, a permanent cycle and $d_i-1$ pairs $\partial b=a$ of grades $w_i,0$.

The product complex is the tensor product with summed grades, using the ordinary oriented boundary formula. Choosing only permanent generators gives the first rule. For any remaining tensor block let $i$ be its earliest paired factor, and move that factor to the front with the usual orientation sign. Write $c$ for any tensor basis element of the other factors. Use the new pair

$$
b\otimes c,\qquad
\partial(b\otimes c)=a\otimes c-b\otimes\partial c .
$$

The replacement is triangular over the integers with an integral inverse. Every nonzero term of $\partial c$ drops the grade by at least $w_i$ because earlier factors are permanent. Hence both directions of this basis change preserve the filtration. In particular the second element has grade exactly that of $c$. For earlier factors the dimension specified by $S$ gives one choice each. Later factors have $d_j$ choices in either dimension. This yields the second rule, including multiplicities. The same splitting works over every field, even when its characteristic divides the covering degree.

For comparison, [Gakhar and Perea, *Künneth Formulae in Persistent Homology*, Theorems 5.12 and 5.14](https://arxiv.org/abs/1910.05656) treat persistent products. [Mirth et al., *Representations of Energy Landscapes by Sublevelset Persistent Homology*, Appendix C](https://arxiv.org/pdf/2011.00918#page=19) compute persistence for sums of periodic energies on molecular angle tori. Here the angle responses initially live on a coupled finite cover. The two explicit filtered maps above remove that coupling before the elementary integer calculation.

### A design with several different lifetimes

Take a cyclic vertex group of order 12 with coordinate steps $6,4,1$ and weights $10,20,30$ mm. For example use

$$
M=\begin{pmatrix}1&0&0\\0&1&0\\-6&-4&12\end{pmatrix}.
$$

The map $(a,b,c)\mapsto 6a+4b+c\bmod12$ kills its columns and is onto. The ordered indices are $(2,3,2)$. With $r_i=w_i/2$ and $R_i=r_i+20$ the initial price remains 60 mm. The number of solution families falls from 12 to 6 to 2 to 1 at total prices 70, 80 and 90. In degree zero this gives six finite bars of length 10, four of length 20 and one of length 30. All the higher bars follow from the same formula. To implement signed combinations in a hand experiment set the start bearings to zero and the finish bearings to the rows of $Mx$.

## One moving dial creates a repeating sequence of thresholds

**Try one disk instead.** Mark the two ends of one radial line on the 10 and 30 mm circles. Use one dial to turn both marks together. Put the pen on the inner mark at the start and finish on the outer mark wherever it has moved by the end. Record the entire dial motion, not merely the final reading. Charge the pen's length plus the distance pulled around a no-slip pulley of radius 5 mm on the dial shaft. Count both directions positively. A turn counter or a marked thread on a drum can supply this score. During the stroke the dial moves the **targets**, leaving the drawing surface stationary.

Make a radial 20 mm stroke while turning the dial once. Its price is $20+10\pi\approx51.416$ mm. Can this be continuously changed into the stationary radial play under an allowance of 55 mm? **No.** It takes about **57.404 mm**. Both plays are well below that allowance individually. The obstruction repeats for further turns.

Here $F=G=1$, so $M=0$. The stationary reduction used for nonsingular couplings is unavailable. Straighten the pen path between its endpoints and independently straighten the lifted dial path between its real endpoints. Both costs are nonincreasing and the homotopies are continuous. At budget $B$ the entire answer is therefore

$$
\mathbb T\times\{d\in\mathbb R:Q(d)\le B\},\qquad
Q(d)=\sqrt{R^2+r^2-2Rr\cos(2\pi d)}+2\pi a|d|,
$$

up to homotopy. The circle is the initial dial angle, $d$ the signed turn displacement and $a$ the pulley radius. Prescribing the initial angle drops the circle factor. The formula includes arbitrary reversals and simultaneous motion. Each interval of allowable $d$ gives one component.

**The sharp pulley threshold.** If $a\ge r$, then $Q$ increases strictly on the positive half-line. Every nonempty sublevel has one circle up to homotopy. For $0<a<r$, write $u=a/r$, $v=r/R$ and set

$$
t_\pm=1-\frac{1}{2\pi}\arccos\left(u^2v\ \pm\sqrt{(1-u^2)(1-u^2v^2)}\right).
$$

On $[0,1]$ the local maximum is at $t_-$ and the subsequent minimum at $t_+$. Indeed the chord derivative is $2\pi Rr\sin(2\pi d)$ divided by the chord length. On the second half-turn its greatest magnitude is $2\pi r$, attained only at $\cos(2\pi d)=r/R$. To verify this square the bound and cancel to get $(R\cos(2\pi d)-r)^2\ge0$. Equating the derivative to $-2\pi a$ and solving for the cosine on that half gives the two displayed roots. The derivative of $Q$ is negative only between them.

Set $b_*=Q(t_+)$ and $c_*=Q(t_-)$. Besides the initial circle at $R-r$, two more components appear at each

$$
b_*+2\pi a j,\qquad j=0,1,2,\ldots,
$$

and join the next older components at $c_*+2\pi a j$. The signs of $d$ give the two copies. Consecutive half-line maxima increase by $2\pi a$, so the barrier toward zero opens first. This description also works if several lifetimes overlap. At $a=0$, all integer windings are optimal and their components merge simultaneously at $R+r$.

For the trial values the first birth is at 50.555318 mm and the first merge at 57.403850 mm. A continuous change from one turn to zero must pass through $d=t_-$, by continuity of lifted displacement. Conversely take all intermediate $0\le d\le1$ with a linear change of dial angle during the straight pen stroke. The maximum is $c_*$ because the endpoint cost $Q(1)$ is smaller. Thus the equality budget works. At 10 mm pulley radius the same interpolation needs no more than the larger endpoint price.

## Independent checks and mechanical limits

Run `py -3 -B lab/test_portal_cost.py` for [eight standard-library checks](../../lab/test_portal_cost.py). One check constructs the actual lifted cells on finite groups. For each varying direction it subtracts the near face from the far face shifted by the corresponding group element, with alternating signs. It then reduces that original boundary matrix in cost order over prime fields, without untwisting. Across the groups $\mathbb Z/2,\mathbb Z/3,\mathbb Z/4$ and $(\mathbb Z/2)^2$ it tests all 131 ordered generating triples, each at three weight lists over three fields. Other checks include larger cyclic and noncyclic examples, coefficient fields dividing the cover degree, rational samples of the filtered shear and its homotopies, and all three boundary challenges. The single-dial test counts permitted intervals directly on a grid of 4,096 ticks per turn over ten turns. These finite checks supplement the continuous proof.

The [reversible chamber theorem](../universal/universal_sublevels.md) also reduces every travel budget to a label complex, using a different geometry and a common admissible control. Here the permanent object is a torus, and every scored pen trace has an explicit length-nonincreasing deformation. The [older station-interface argument](../universal/universal_interfaces.md#a-calculation-for-circular-controls) explains the integer quotient in the presence of hidden angular paths. No historical priority is assumed for the results here.

**One limitation of the nonsingular construction.** The integral splitting makes the image of every homology inclusion a direct summand. Thus no two stages of this particular game can realize the index-two inclusion on first homology in the [diameter-slot puzzle](../tracks/gear_map.md#two-turns-can-be-cheaper-than-one). Equal ranks can hide very different motions. See the [diagram construction](../spaces/filtration.md) for a more flexible gate mechanism.

For a physical trial use the stationary-dial version. Check the maximum cost with a straightedge at the endpoints and midpoints of each varied direction. A transparent disk with edge graduations leaves the center accessible. A central spindle protruding above the writing plane blocks the diameter strokes needed at the thresholds. A changing angular calibration, noncircular tracks, errors spanning a full turn, or a physical prohibition on crossing the center requires a new analysis. The numerical thresholds assume the stated radii and ideal planar Euclidean travel. No fabrication or player testing has been performed.
