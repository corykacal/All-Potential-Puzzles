# Offset

Two slots each have whole-number endpoints. The cheapest way through either slot alone uses an endpoint. **Crossing A, returning through B and crossing A again forces the exact midpoint of both slots.** This happens with one travel meter and three ordinary sliders. For longer challenges a change of gearing can make the midpoint requirement appear or disappear.

## The ten-unit challenge

Use three sliders $0\le x,y\le1$ and $0\le z\le2$ on a carriage. The rail reading $q$ runs from 0 to 3. Start and finish with all sliders at zero. In the open strip $1<q<2$ engage one of the two guides below. At either boundary or outside the strip the sliders move freely.

| Guide | Couplings | Three readings in order |
|---|---|---|
| A | $x+y=1,\ z-x=0$ | $(s,1-s,s)$ |
| B | $y-x=0,\ z-x=1$ | $(t,t,1+t)$ |

Each parameter varies from zero to one. The two segments are disjoint since the offset $z-x$ differs. No separate selector is charged. For a tabletop rule, move three pointers against parallel scales. In A the first two move equally in opposite directions and the third follows the first. In B all three move together with the third pointer one unit ahead. The guides could use equal opposing racks in A and a sliding yoke in B. The analysis assumes exact couplings with no additional stored pose.

1. Cross forward in A, backward in B, then forward in A. Finish at rail reading 3.
2. Add the travel of all four readings in both directions, including the final slider reset. Keep the sum at most ten. Pauses and simultaneous adjustments are legal.
3. To reset for another attempt, reverse the play outside the next score.

**Solution.** Bring all sliders to $1/2$. Keep $x,y$ there throughout the three crossings. At rail reading 2 raise $z$ by one. At 1 lower it by one. Finish the last crossing and reset the sliders. The rail spends five, $x,y$ spend one each and $z$ spends three. Whole-unit positions on the crossings require at least eleven. With two crossings canceled, a direct single pass would be cheaper, but it does not solve the requested route.

## Sharp prices for both starting guides

Give each of $x,y$ price $\rho>0$ per travel unit. Rail and $z$ retain unit price. A setting record samples one point at each visit. Consider either alternating word of length $2k+1$ for $k\ge1$, starting in A or B. As in the [convex crossing theorem](../gates/convex_words.md#model-and-test), any extra complete crossings are allowed if canceling adjacent identical pairs produces the requested word. One interior sample from each surviving traversal bounds the slider variations from below by their successive absolute changes including both resets. The rail costs at least $2k+3$. Straight adjustments at the two boundaries and constant settings through the strip realize these lower bounds. We can therefore price sampled records exactly.

Define

$$
T_0=4k+4+2\rho,\qquad
\lambda_A=1+2k(\rho-1),\qquad
\lambda_B=-1+2(k-1)(\rho-1).
$$

Use the $\lambda$ of the **starting** guide. The exact minimum is

$$
T_{\rm free}=T_0+\min(0,\lambda).
$$

If only multiples of $1/d$ are legal in the strip, for a positive integer $d$, the minimum is

$$
T_d=T_{\rm free}+
\begin{cases}
\lambda/d & \lambda>0\text{ and }d\text{ odd},\\
0 & \text{otherwise}.
\end{cases}
$$

A single parameter $h\in[0,1/2]$ describes **all** minimizing records.

* On interior visits use $s=1/2+h$ for A, $t=1/2-h$ for B.
* If the word starts in A, choose its two endpoint readings of $s$ independently anywhere in $[1/2-h,1/2+h]$. If it starts in B, use $t=0$ on both endpoint visits.
* These records cost $T_0+2\lambda h$. Use the smallest allowed $h$ for $\lambda>0$, the largest for $\lambda<0$ and any for equality. With detents require $1/2+h$ and both endpoint readings to lie on the grid.

At unit prices $\lambda_A=1$ for every length. Any optimal A-first play must therefore hold the midpoint on every surviving crossing. The samples can be taken at **any** interior time of those traversals. In particular the ten-unit challenge cannot be solved by sliding through an opening to avoid a halfway stop.

## Why the threshold changes with length

For adjacent readings let $a=s-1/2$, $b=t-1/2$. The combined $x,y$ travel is

$$
|s-t|+|1-s-t|=2\max(|a|,|b|).
$$

The $z$ travel is $1+b-a$, nonnegative in either direction. View the visits as vertices of a path. Give each vertex its signed deviation $p_i$ equal to $a$ or $b$ and each edge the larger absolute deviation $h_e$ of its two ends.

**A first.** At a reset the $x,y$ cost of an A pose is $\rho$, and the $z$ cost is $1/2+a$. The latter cancels the endpoint deviation in the adjacent switch. Summing gives

$$
T-T_0=2\rho\sum_e h_e+2\sum_{i\ {\rm interior}}\sigma_i p_i,\qquad
\sigma_i=-1\text{ on A and }+1\text{ on B}.
$$

Let $H$ be the mean edge value. Remove the largest edge. Charge each interior vertex to its neighbor edge pointing away from the removed edge, left on the left side and right on the right side. Each retained edge is used once. Thus

$$
\sum_{\rm interior}|p_i|
\le\sum_e h_e-\max_e h_e
\le(2k-1)H .
$$

It follows that $T-T_0\ge2\lambda_A H$. Equality requires all edges to have the same value, each interior deviation to have this absolute value and the favorable sign, and the endpoint deviations to be at most that large in magnitude. Conversely these conditions attain equality.

**B first.** The two endpoints must have $t=0$. Replacing an endpoint $t>0$ by zero saves $(2\rho+1)t$ on its reset and $t$ on the adjoining $z$ switch. The $x,y$ switch can cost at most $2\rho t$ extra. With these endpoints fixed the first and last edges have $h_e=1/2$. Summing leaves

$$
T-T_0=2\rho\sum_{e\ {\rm internal}}h_e+2\sum_{i\ {\rm interior}}\sigma_i p_i .
$$

Here only the $2k-2$ edges between interior visits remain. For $k>1$ let $H$ be their mean. Remove a vertex of least absolute deviation from the path of $2k-1$ interior visits. Match every remaining vertex to the adjacent edge pointing toward that removed vertex. Therefore

$$
\sum_{\rm interior}|p_i|
\le (2k-2)H+\min_{\rm interior}|p_i|
\le(2k-1)H,
$$

where the minimum is at most every internal edge value. Hence $T-T_0\ge2\lambda_B H$. Equality again requires the common magnitude and favorable signs. For $k=1$ only the middle A deviation contributes, giving the minimum at $s=1$ directly.

In either argument $H\le1/2$. Its lower bound is zero with continuous slides or an even grid, and $1/(2d)$ on an odd grid. The records above attain the required ends and all the stated ties. The separate single-crossing cases cost $3+2\rho$ in A and 5 in B.

## Which guide needs a half step?

* At $\rho=7/8$, A-first challenges force half steps for three, five or seven traversals. At nine all common magnitudes tie. For eleven or more, moving the **interior** readings to whole positions is compulsory for optimality.
* At $\rho=9/8$, B-first challenges have the reverse change. Through nine traversals the whole positions are optimal. At eleven all common magnitudes tie. From thirteen onward the interior readings must be half steps.

This distinction concerns actual crossings. An ordinary continuous adjustment can still pass through intermediate positions in the rooms between crossings. A detent rule is imposed only inside the gate.

The optimum predicts the number of distinct **sampled records**, with no timing information. Write $g=2dh$. Possible values of $g$ have the parity of $d$ and range from 0 to $d$. At each minimizing $g$ an A-first word has $(g+1)^2$ records from its two independently selectable ends. A B-first word has one. Sum over the minimizing values at a tie.

## An unbounded price for whole positions

Build $m$ pairs of short sliders in place of $x,y$. In either guide require every copy to agree with the first pair by signed differences equal to zero. Keep a **single** $z$ slider. Give all readings unit price. The openings are still disjoint segments with integer vertices. This is exactly $\rho=m$ for the cost of a crossing record. Independent adjustments outside the gate cannot lower the bill, since the samples of all copies coincide. Moving the copies together realizes equality.

Start in A and set $k=m$. Free travel costs $6m+4$. Whole positions cost $2m^2+4m+5$. Their ratio exceeds $m/3$. Thus the multiplicative penalty can grow without bound even when each coordinate has range at most two and all meters use unit rates. The number of handles and traversals grow in this family.

## Giving both openings volume

The ten-unit effect also survives with full-dimensional windows. In the original three-slider box replace the guide equations by the following inequalities.

| Opening | Stops | Vertices |
|---|---|---|
| A | $x+y\ge1,\ z\le x$ | $(0,1,0)$ and the four corners of the face $x=1,\ 0\le y,z\le1$ |
| B | $y\le x,\ z\ge1+x$ | $(0,0,1),(0,0,2),(1,0,2),(1,1,2)$ |

The A cross-section at fixed $x$ is a square of side $x$. The B cross-section is the product of intervals $[0,x]$ and $[1+x,2]$. These descriptions give the convex hulls displayed and show that each window has interior. Their $z-x$ ranges are separated by a gap of one.

Take the word ABA at unit prices. Put $t=x$ at any sample in B. The sum $x+y$ must go from zero to at least one, down to at most $2t$ if $2t<1$, up to at least one and then back to zero. The third slider must reach $1+t$ or higher. Hence the total is at least

$$
5+2+2\max(0,1-2t)+2(1+t)=10+2|t-1/2|.
$$

At ten the B sample must have $x=y=1/2$ and $z=3/2$. Indeed a smaller $y$ would add a dip in $x+y$ and a larger $z$ would add travel. On a $1/d$ grid take $t$ as the least grid point at least $1/2$. Use $(t,1-t,t)$ on A and $(t,1-t,1+t)$ on B. This attains ten for even $d$ and $10+1/d$ for odd $d$. The full-dimensional example needs no exact equality constraint in either opening.

## Evidence and context

The mechanism uses integer signed sums and differences. At the center the requirements $x+y=1$ and $x-y=0$ act together through the incentive to keep $x,y$ unchanged across visits. The two-by-two coefficient matrix has determinant of magnitude two. Half-integral inverses are a classical topic in integer programming, see [Del Pia, Musitelli and Zambelli, introduction](https://personal.lse.ac.uk/Zambelli/papers/EJ.pdf). Here it is the coupling **between** visits by the travel objective that requires halves, despite integral vertices at every individual visit. Compare [Three Shunts](../gates/sliding_returns.md), where balancing different meters can demand a fractional record.

~~~console
python -B lab/test_half_detent.py
~~~

The [checker](../../lab/test_half_detent.py) computes both the optimum and the number of minimizing records by dynamic programming over every allowed tick. It matches 2,328 combinations of guide, length, rate and grid. It also checks 36 continuous instances with the [independent rational program](../../lab/convex_words.py), the growth family through 64 pairs, both changes of regime and all nine integer vertices of the thick windows using the [polytope compiler](../../lab/poly_gate.py). The proofs are mathematical. No linkage, detent tolerances or hardware trials have been verified.
