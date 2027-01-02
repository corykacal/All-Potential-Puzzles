# Torn programs beat every mixture of integer rules for the gears (2,3,4)

Three hidden handles drive two visible pointers, and turning them by $(2,3,4)$ moves neither pointer. Someone announces a pointer route, and whenever both pointers come back to an earlier setting all three handles must be back as well. How much longer than necessary is the handle travel in the worst case? The exact factor $V$ is still open, but the expected answer is refuted: no mixture of integer rules is optimal. A program that gives the hidden motion a sudden partial turn along the edges of a cell of pointer settings does strictly better, and
$$5.8992<V<5.9164<5.9171\le\text{every mixture of integer rules}.$$
For many other gear triples one integer inequality settles the exact factor. It holds for infinitely many triples with three different gains, and for $(2,3,4)$ it misses by $174$ against $169$.

Status: one-loop test and its infinite family **written**. Upper bound $5.9164$ **written**, with a rational certificate by program. Bound $5.9171$ for integer rules **written**, same kind of certificate. Lower bound $5.8992$ **written**, constants evaluated in floating point. Numerical location of $V$ **draft**. Nothing here is Lean-accepted or second-read.

This continues [the gear note](drive_opt.md). Its Theorem 4 showed only that advance notice improves on $\sqrt{58}$.

## Setting

Let $v\in\mathbb Z^3$ be the primitive invisible direction and $D=v\cdot v$. The visible settings form a torus $T$, the quotient of the plane $v^\perp$ by the projection $\Lambda$ of $\mathbb Z^3$. A visible displacement $u\in v^\perp$ needs free travel $|u|$. Actual handle displacements are $u+\omega v$ with a hidden part $\omega$, and their length is $\sqrt{|u|^2+D\omega^2}$. The program must be repeatable: equal settings get equal handles modulo whole turns. The factor is total handle travel over total free travel, and $V$ is the supremum over rectifiable routes, known in advance, of the smallest factor.

A Bézout vector is an integer vector $a$ with $a\cdot v=1$. It gives the integer rule that sends a handle displacement $y$ to $y-(a\cdot y)v$. On a free displacement the hidden part is $\omega=-a\cdot u$. These are all integer right inverses of the gear matrix.

**Averaging principle.** Suppose a randomly chosen repeatable program has mean travel at most $C|u|$ per infinitesimal displacement $u$, at every setting and in every direction. Then $V\le C$, since the mean over a route is at most $C$ times its free length and some program does no worse than the mean. A program that is good only on average over settings may first be translated by a uniform random amount in $T$.

## The one-loop test

**Theorem 1.** Let $x\in\mathbb Z^3$ be such that $b=v\times x$ is a primitive integer vector, and let $2|x\cdot v|\le D$. Put $N=b\cdot b=D|x|^2-(x\cdot v)^2$. Choose an integer vector $a$ with $a\cdot v=1$ and $a\cdot x=0$, and let $r\in\{0,\dots,N-1\}$ be the residue of $a\cdot b$ modulo $N$. If
$$D\,r(N-r)\le(x\cdot v)^2, \tag{1}$$
then $V=|x|\sqrt{D/N}$ exactly. One straight loop forces it, and two integer rules attain it.

**Proof.** The vector $a$ exists because $v$ and $x$ extend to a basis of $\mathbb Z^3$. It is unique up to multiples of $b$, so $r$ is well defined.

*Lower bound.* Trace the closed straight route whose lift is $x$. Its free length is $|z|$ with $z=x-\frac{x\cdot v}Dv$ and $|z|^2=N/D$. The handles must move by $x+jv$ for some integer $j$. Since $|x+jv|^2=|x|^2+2j\,x\cdot v+j^2D\ge|x|^2$, the factor is at least $|x|/|z|=|x|\sqrt{D/N}$.

*Upper bound.* The rules $a+kb$ are Bézout vectors. Pick the two values of $k$ for which $(a+kb)\cdot b$ equals $r$ and $r-N$, with probabilities $(N-r)/N$ and $r/N$. The plane $v^\perp$ has the orthonormal basis $z/|z|$, $b/|b|$. For a unit vector $u=\cos\theta\,z/|z|+\sin\theta\,b/|b|$ the hidden part is, up to sign,
$$\cos\theta\,\frac{-x\cdot v}{D|z|}+\sin\theta\,\frac{X}{\sqrt N},\qquad X\in\{r,r-N\},\quad \mathbb EX=0,\quad \mathbb EX^2=r(N-r).$$
Its mean square is
$$\cos^2\theta\,\frac{(x\cdot v)^2}{DN}+\sin^2\theta\,\frac{r(N-r)}N\le\frac{(x\cdot v)^2}{DN}$$
by (1). By concavity of the square root the mean travel per unit is at most $\sqrt{1+(x\cdot v)^2/N}=|x|\sqrt{D/N}$. $\square$

**An infinite family with different gains.** Take $v=(t,t+1,3t+1)$ with $t\ge2$ and $x=(1,1,3)$. Then $D=11t^2+8t+2$, $x\cdot v=11t+4$, $b=(2,1,-1)$ and $N=6$. With $a=(-1,1,0)$ we get $a\cdot b=-1$ and $r=5$. Condition (1) is $5(11t^2+8t+2)\le(11t+4)^2$, which always holds, and $2(11t+4)\le D$ holds for $t\ge2$. Hence
$$V=\sqrt{\frac{11(11t^2+8t+2)}6}.$$
For $(2,3,7)$ this is $\sqrt{341/3}=10.6615\ldots$. More generally fix $x$, $b$ and $a$ and replace $v$ by $v+sx$. Neither $b$, $N$, $a$ nor $r$ changes, and (1) holds for all large $s$ whenever $r(N-r)<|x|^2$. The side condition $2|x\cdot v|\le D$ also holds for large $s$.

**Small triples with different entries.** With $x$ running through the integer vectors with entries up to three in size, the test settles these triples with entries at most seven. The number is $V^2$.

| $v$ | $V^2$ | $v$ | $V^2$ | $v$ | $V^2$ |
|---|---|---|---|---|---|
| (1,2,4) | 21 | (2,3,7) | 341/3 | (3,4,7) | 148 |
| (1,2,6) | 41 | (2,4,5) | 81 | (3,5,6) | 126 |
| (1,3,6) | 46 | (2,4,7) | 966/5 | (3,5,7) | 581/3 |
| (1,4,6) | 53 | (2,5,7) | 364 | (3,6,7) | 846/5 |
| (2,3,5) | 76 | (2,6,7) | 1691/10 | (4,5,7) | 170 |

**What happens at (2,3,4).** The worst straight loop has $x=(1,1,2)$, $x\cdot v=13$, $N=5$, $b=(2,0,-1)$, $a=(-1,1,0)$ and $r=3$. Here $D\,r(N-r)=29\cdot6=174$ and $(x\cdot v)^2=169$. The test fails, and the straight loop gives only $V\ge\sqrt{174/5}=5.89915\ldots$.

## Coordinates for (2,3,4)

From here on $v=(2,3,4)$ and $D=29$. Let $w$ and $g$ be the projections of $(1,1,2)$ and $(0,0,1)$ to $v^\perp$. They form a basis of $\Lambda$, and
$$|\alpha w+\beta g|^2=\frac{5\alpha^2+12\alpha\beta+13\beta^2}{29}.$$
The area of $T$ is $1/\sqrt{29}$, so the area spanned by two vectors is their coordinate determinant divided by $\sqrt{29}$. The handles return after a closed route in the class $kw+lg$ exactly when its total hidden part satisfies
$$\omega\equiv c(k,l)=\frac{13k+4l}{29}\pmod1. \tag{2}$$
Indeed $k(1,1,2)+l(0,0,1)+(\omega-c(k,l))v$ must be an integer vector. The integer rules are the linear forms with $\omega(w)=\frac{13}{29}+k$ and $\omega(g)=\frac4{29}+l$. The Bézout vectors $(-1,1,0)$, $(1,1,-1)$ and $(0,-1,1)$ have $(k,l)=(0,0)$, $(0,1)$ and $(-1,-1)$.

## No mixture of integer rules is below 5.9171

**Proposition 2.** Every probability mixture of integer rules has mean factor at least $5.9171$ in some direction.

**Proof.** Take the directions $u_1=3766w-10g$ and $u_2=24w-17g$ with weights $0.77633$ and $0.22367$. For every integer rule the weighted average of its two factors exceeds $5.9171$. Only finitely many rules have to be checked, because the factor in direction $u$ is at least $\sqrt{29}\,|\omega(u)|/|u|$ and both values are bounded for a rule below the claim. The program takes $|k|\le12$, $|l|\le20$ with exact rational square-root bounds. Outside this box one of the two terms alone exceeds the claim: below it $|\omega(u_1)|/|u_1|\le1.42$ and $|\omega(u_2)|/|u_2|\le4.92$, that is $|\omega(w)-0.00266\,\omega(g)|<0.6$ and $|\omega(w)-0.709\,\omega(g)|<1.7$, which confines $\omega(g)$ to size below $4$. $\square$

The optimum of this linear program is $5.917199700320\ldots$. The three rules above are active with weights $0.595924$, $0.390481$, $0.013595$, and the dual directions are $w+\rho g$ with $\rho=-0.00265506$ and $\rho=-0.70833381$, with weights $0.776330$ and $0.223670$. These digits are numerical.

## Torn programs

Take the hexagon with consecutive edge vectors $e_1,e_2,e_3,-e_1,-e_2,-e_3$, where in the basis $w,g$
$$e_1=(0.59,-0.005),\quad e_2=(0.41,0.005),\quad e_3=(-1.41,0.995).$$
All determinants $e_1\wedge e_2$, $e_2\wedge e_3$, $e_1\wedge e_3$ are positive and their sum is one, so the hexagon is convex and its translates by $\Lambda$ tile the plane. Opposite edges differ by
$$e_2+e_3=(-1,1)=\lambda_1,\qquad e_3-e_1=(-2,1)=\lambda_2,\qquad e_1+e_2=(1,0)=\lambda_3 .$$

Inside each cell let the hidden part follow the linear form $\Omega$ with $\Omega(w)=0.135$, $\Omega(g)=0.175$. By (2), the program on neighboring cells agrees with repeatability if crossing the edge $e_i$ adds a hidden turn congruent to $c(\lambda_i)-\Omega(\lambda_i)$. Choose the turn of smallest size. Its size $J_i$ is the distance of that number to the nearest integer:
$$J_1=0.35034\ldots,\quad J_2=0.33637\ldots,\quad J_3=0.31327\ldots .$$

**Lemma 3.** For every $\varepsilon>0$ there is a repeatable program whose mean travel over a uniform random translation is at most $F(u)+\varepsilon|u|$ for every displacement $u$, where
$$F(u)=\sqrt{|u|^2+29\,\Omega(u)^2}+\sqrt{29}\sum_{i=1}^3J_i\,|e_i\wedge u|.$$
Here $\wedge$ is the coordinate determinant.

**Proof.** Replace each tear by a band of width $\delta$ along the edge in which the extra turn is made at constant rate, outside discs of radius a constant times $\delta$ around the corners of the cells. Around a corner the three signed turns add up to an integer, because the form $\Omega$ contributes nothing to a small loop and the handles return. On each disc extend the program from its boundary circle so that it is constant on radii, apart from a bounded linear part. This gives a program that is defined and locally Lipschitz away from the corner points, with hidden rate at most a constant over the distance to the corner inside the disc.

The mean over $T$ of the travel along $u$ is an integral over one cell. Outside bands and discs it is at most $\sqrt{|u|^2+29\Omega(u)^2}$. In a band the travel is at most the hidden turn rate times $\sqrt{29}$ plus a bounded number times $|u|$. The integral of the turn rate across the band is $J_i$ times the area swept by the edge in direction $u$, which divided by the area of $T$ is $J_i|e_i\wedge u|$. The bounded part contributes a multiple of $\delta|u|$. A disc contributes at most a constant times $|u|\int_0^{C\delta}\frac1s\,s\,ds$, which is also of order $\delta|u|$. All constants are uniform in $u$.

A rectifiable route has area zero. So for almost every translation it misses the finitely many corner points of $T$, keeps a positive distance from them, and is followed by a rectifiable handle path. The expected travel is obtained by integrating along the route. $\square$

**Theorem 4.** $V\le5.9164$ for $v=(2,3,4)$.

**Proof.** Use the rules $(-1,1,0)$, $(1,1,-1)$, $(0,-1,1)$ and the torn program with probabilities
$$0.581290,\quad0.380586,\quad0.008347,\quad0.029777 .$$
Let $G(u)$ be the mean travel, with $F$ in the last term. It is a norm on the plane. Suppose $d,d'$ are two neighboring directions, $m=d+d'$ and
$$G(d)|m|\le C\,d\cdot m,\qquad G(d')|m|\le C\,d'\cdot m .$$
For $u=\alpha d+\beta d'$ with $\alpha,\beta\ge0$, convexity gives $G(u)|m|\le\alpha G(d)|m|+\beta G(d')|m|\le C\,u\cdot m\le C|u||m|$. So $G\le C|u|$ on the whole sector. [The program](../../lab/torn_programs.py) checks this with $C=5.9164$ for $600$ rational directions covering a half turn, in exact rational arithmetic with outward square roots. Lemma 3 and the averaging principle finish the proof after $\varepsilon$ tends to zero. $\square$

With Proposition 2, integer rules are not enough. In particular no family of crossing routes can prove the value of the linear program as a lower bound, however often it visits its shared lines.

*Why tearing helps.* Consider the dual pair of directions of the linear program, close to $w$ and $24w-17g$. The linear rules cost at least $5.917$ there. A program that is constant along the second direction, has real slope $0.3\cdot\frac{13}{29}$ along $w$, and is torn along the two sides of a brick costs $6.080$ and about $5.096$ in the two directions, a weighted mean of $5.86$. It pays little more along $w$, because the cost of hidden travel is nearly linear there. In exchange the forced half turns in the second direction shrink from about $0.495$ to a mean of $0.347$.

## A lower bound above the straight loop

**Theorem 5.** $V\ge5.8992$ for $v=(2,3,4)$. An explicit finite route with two straight pieces forces it.

**Proof.** The route first traverses the closed loop $w$ from a point $O$ exactly $q$ times. It then follows the closed straight line with displacement $26g-37w$. That line consists of $26$ chords $h=g-\frac{37}{26}w$, each of which starts and ends on the $w$-loop and does not meet it in between. The free lengths are $|w|=\sqrt{5/29}$ and $|h|$, with $|h|^2=0.208579\ldots$.

Repeatability makes the handle path on all traversals of the $w$-loop the same modulo turns. Let $p(s)$, $0\le s\le1$, be its hidden rate per loop. Its mean is $c+n$ with $c=13/29$ and an integer $n$. The cost factor of the loop is $\int f(p)$ with $f(p)=\sqrt{1+\frac{841}5p^2}$.

If $n\ne0$ then $|c+n|\ge16/29$ and the loop has factor at least $7.22$. Let $n=0$ and $A=\int|p-c|$. Consider the chord that starts at $sw$. Close it up by the part of the $w$-loop from $(s-\frac{37}{26})w$ to $sw$. By (2) its hidden part $\Theta$ satisfies
$$\Theta\equiv\frac4{29}-\frac{37}{26}c-\delta=-\frac12-\delta\pmod1,\qquad |\delta|\le\frac A2 .$$
Here $\delta$ is the integral of $p-c$ over that part. The integral of a function of mean zero over an arc of the circle is at most half of its $L^1$ norm, and whole turns contribute zero. So $|\Theta|\ge\frac12-\frac A2$. The factor of the chord is at least $k(|\Theta|)$ with the convex increasing function $k(\Theta)=\sqrt{1+29\Theta^2/|h|^2}$, hence at least $k(\frac12)-k'(\frac12)\frac A2$, where $k(\frac12)=5.97987\ldots$.

Let $\mu$ be the fraction of free length on the chords. Put $\eta=\frac{\mu}{1-\mu}\cdot\frac{k'(1/2)}2$. Then the total factor is at least
$$(1-\mu)\left(\int f(p)-\eta A\right)+\mu\,k(\tfrac12).$$
For all real $p$ we have $f(p)-\eta|p-c|\ge f(c)+f'(c)(p-c)-\rho$, where by the conjugate $f^*(y)=-\sqrt{1-5y^2/841}$
$$\rho=\max_{y=f'(c)\pm\eta}\left(f(c)-yc-\sqrt{1-\tfrac{5y^2}{841}}\right).$$
This needs $f'(c)+\eta<\sqrt{841/5}$, which holds below. Integration gives the lower bound
$$(1-\mu)(f(c)-\rho)+\mu k(\tfrac12).$$
For $\mu=0.00187$ its value is $5.899229\ldots$, while $f(c)=\sqrt{174/5}=5.899152\ldots$. The fraction $\mu$ is approached with $q=15264$, and the bound depends continuously on $\mu$. $\square$

## Where the exact value seems to lie (draft)

The value of the full game equals a minimax over translation-invariant weights on directions against repeatable programs. The program may have isolated points around which the hidden angle winds once. Two computations locate it roughly.

* More flexible torn programs were added to the linear program one at a time, each minimizing the current dual weights. One family has affine cells with any hexagon, the other has four strips with two slopes each. The values settled at $5.91628$ and $5.91615$.
* Weight $1-\mu$ on $w$ and $\mu$ on $24w-17g$ was tested against programs on a grid of $288$ by $24$ points. Linear rules give $5.9046$ and $5.9056$ at $\mu=0.10$ and $0.12$, and the best torn state found gives $5.9089$ and $5.8965$. They cross near $\mu=0.107$ at about $5.905$. If the torn state found is the global minimum, then $V\ge5.905$.

So $V$ is probably between $5.905$ and $5.9162$. The best torn states have smooth parts with free boundaries, so a closed formula is not to be expected from a finite list of rules.

Other triples for which the best straight loop and the best integer mixture do not meet, with the two values: $(1,2,3)$ $3.0551$, $3.1489$. $(1,2,5)$ $5.0000$, $5.0326$. $(1,3,4)$ $4.1633$, $4.2428$. $(2,3,6)$ $7.6681$, $7.7201$. $(2,5,6)$ $9.5394$, $10.0890$. $(3,4,5)$ $7.0711$, $7.7614$. $(3,4,6)$ $8.5557$, $8.6051$. $(4,5,6)$ $10.0346$, $10.3310$. $(4,6,7)$ $13.0738$, $13.0767$. $(5,6,7)$ $11.2858$, $12.2749$. These are numerical. The exact result for $(1,1,m)$ with odd $m$ in the gear note shows that such a gap does not by itself mean that tearing helps.

## Routes that failed

* **Dual directions of the linear program as a crossing family.** Refuted by Theorem 4. A random search over starting states on grids of $34\times48$ up to $136\times192$ points first suggested the opposite, with a smallest nonlinear value near $5.94$. It had missed the brick state above. Started from that state, the same descent reaches about $5.80$.
* **One level of crossings only.** Using the $w$-loop at a single level and chords back to it gains only second order in the chord weight, because small deviations of the loop shorten the chords to first order. This is why Theorem 5 improves the straight loop by less than $10^{-4}$. With two or three levels of $w$-loops the nonlinear minimum at $\mu=0.05$ rises numerically to $5.9074$ and $5.9136$, above the linear value $5.9019$. So two levels should already prove $5.9019$.
* **Convex relaxation.** Replacing programs by probability distributions of local slopes, or by calibrations on the three-dimensional handle torus, gives only the factor one. Averaging over translations of the handle torus removes every test that is not constant. The integrality in (2) has to be used case by case.
* **Conservation along the levels.** Treating the levels of the $w$-loop as time gives a problem of least action. One can hope that a level crossed by a winding point, whose loop factor is at least about $7.69$, forces the same high value everywhere. It does not, since such levels can be crossed in zero time at finite cost.

## Checks

Run **python3 -B -m unittest lab.test_torn_programs**, about three seconds. It checks Theorem 4 and Proposition 2 in rational arithmetic, the cell geometry, the constants of Theorem 5 in floating point, the infinite family for $t\le8$ and the table. The exploratory programs behind the draft section are in partial/unequal_gains/ with one line each on what they compute.

No earlier result on this exact problem was found in a short search on repeatable redundant control and on circle-valued maps with prescribed winding. Maps of bounded variation into the circle with winding points are the natural setting for the full minimax, see [Ignat](https://www.numdam.org/item/10.1016/j.anihpc.2004.07.003.pdf). Nothing above relies on that paper.

## Open steps

1. Prove the two-level bound: for $\mu=0.05$ and $w$-loops at two levels joined by half chords in direction $24w-17g$ or $37w-26g$, show that linear rules are optimal. This would give $V\ge5.9019$.
2. Certify more flexible torn programs. The numerical gain below $5.9164$ is only about $0.0002$.
3. Decide for which triples tearing helps. It does for $(2,3,4)$ and does not for $(1,1,m)$ with odd $m\ge3$.
4. Put inequality (1), the infinite family and the finite certificates of Theorem 4 into Lean. They are pure integer arithmetic.
5. Second reading of Lemma 3 near the corners and of Theorem 5.
