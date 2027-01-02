# One fixed gate can draw any rational budget frontier

Four openings and three sliders suffice. Keep the geometry, prices and reset pose fixed. Change only the sequence of openings. **Any decreasing convex polygonal chain with integer vertices can occur as the efficient budget frontier, up to translation.** Clear denominators first for a rational chain. The number of crossings is linear in the integer chain's Manhattan length.

For words of length $L$ the maximum number of exposed corners grows as $\Theta(L^{2/3})$. The same bound holds for the worst number of exact dial readings needed to recover the frontier of a hidden word in this fixed gate. The observer knows the mechanism and word length. The readings reveal only the optimal weighted sum.

## The five-crossing challenge

Use the [sliding gate model](../gates/convex_words.md#model-and-test). The rail goes from 0 to 3. Three sliders $s,x,y$ start and finish at zero. Outside the open gate strip $1<q<2$ the sliders range over $[0,3]^3$. Inside the strip use one of these four guides.

| Opening | $s$ | $x$ | $y$ |
|---|---|---|---|
| F | 2 to 3 | 0 to 1 | 2 to 3 |
| R | 0 to 1 | 0 to 1 | 2 to 3 |
| P | 2 to 3 | $s$ to 3 | 2 to 3 |
| Q | 2 to 3 | 0 to 1 | 0 to $s-2$ |

All four regions have positive volume and are pairwise disjoint. P and Q use sliding stops. Raising $s$ forces $x$ higher at P but permits $y$ higher at Q.

| Price per unit moved | Rail | $s$ | $x$ | $y$ |
|---|---:|---:|---:|---:|
| Meter A | 1 | 3/2 | 1/2 | 1 |
| Meter B | 1 | 3/2 | 1/2 | 1/2 |

Pass through **F Q F Q F**, alternating directions. Finish with A at most $24+2/3$ and B at most $19+1/3$. Between crossings slide freely at either strip boundary. Reversing the whole play outside the scored attempt resets the mechanism.

**Solution.** Keep $s=2+1/3$ on every crossing, $x=0$ throughout, and set $y$ to 2 at F and $1/3$ at Q. Connect poses directly between crossings. In general replace $1/3$ by any $h\in[0,1]$. The bills are $(25-h,19+h)$. The argument below proves they give the entire efficient edge. It also applies when extra crossings are allowed whose adjacent equal letters cancel to leave the required word.

This already separates two uses of a grid. Every scalar price optimum admits integer visits. Yet for the caps $(25-1/d,19+1/d)$ with integer $d\ge 2$, any solution using visits on a $1/b$ grid must have $d$ dividing $b$. Indeed a solution must attain both caps exactly since their sum is minimal. Selecting a visit on each surviving passage and connecting directly cannot increase either bill, so even these straight bills attain both caps. The variation of every sampled slider starting and ending at zero is a multiple of $2/b$. Hence B is a multiple of $1/b$. No fixed visit grid handles all joint caps.

## Programming an edge

Let $\lambda\in[0,1]$ be the weight on A, with weight $1-\lambda$ on B. Write $t=1+\lambda$. The combined slider rates are $(3,1,t)/2$.

To program an edge changing bills by $(-u,+v)$ for positive integers $u,v$, put

$$
p=u+2v,\qquad q=u+v,\qquad t_*=\frac pq.
$$

Here $q$ denotes a count. Schedule $q$ occurrences of Q and $p-3$ of P. On a running balance start at 0, add $t_*$ for Q and subtract 1 for P. Whenever P remains and the balance is at least 1, use P. Otherwise use Q.

The balance finishes at 3 and never leaves $[0,3]$. While P remains, a Q step starts below 1 and adds less than 2. After the last P the balance goes directly up to 3. The rule cannot run out of Q while a negative step remains, because then reaching 3 would require a current balance above 3. In particular **every consecutive interval** of this schedule has net gain at most 3.

For a list of edges, put F between successive pulses within a block and R between blocks. Add one F at the very beginning and one F at the end. The word is reduced, of odd length, and every pulse has a separating letter on both sides. Write $k$ for the number of blocks, $n$ for the total number of P pulses, and $m$ for the total number of Q pulses. Its length is

$$
L=2(n+m)+1=2\sum_i(2u_i+3v_i-3)+1 .
$$

For example two changes $(-2,1)$ and $(-1,2)$ give **FQFPFQFQRQFPFQFPFQF** and the three extreme bills $(62,48),(60,49),(59,51)$.

~~~console
python -B lab/test_growing_front.py --edges 2,1 1,2
python -B lab/test_growing_front.py
~~~

## Exact scalar optimum

The minimum at dial setting $t$ is

$$
L+2+3(k+1)+n+\mathbf 1_{n>0}+t(m+2)
+\sum_{i=1}^{k}\min(q_i t,p_i).
$$

To see this, select one pose at each surviving visit. The rail spends at least $L+2$ and the variation of each slider dominates its variation along this list including reset. Conversely each list is attained by straight adjustments between constant crossings. This is the [convex visit table](../gates/convex_words.md#reduction-to-the-convex-table).

At the pulses write $h=s-2\in[0,1]$. On each block extend this list of $h$ by 0 at both ends. Write $V_i$ for its variation.

* Below level 2, the $s$ slider travels at least $4+2(k-1)$ including resets and the dips through R. The part above 2 contributes at least $\sum_i V_i$.
* If any P occurs, $x$ must reach 1 from reset and return. Each P adds at least $2(1+h)$ above that level because the neighboring F or R forces $x\le1$. With no P it can stay at zero.
* The $y$ slider must reach 2 and reset. Each Q costs an additional dip of at least $2(2-h)$ because both neighboring letters require $y\ge2$.

All bounds are simultaneous equalities for suitable poses. Take $s=1$ at R and $s=2+h$ at the pulses. At F use the adjoining pulse height, choosing either neighbor when there are two. Set $x=2+h$ at P, otherwise 1 if any P occurs and zero if none. Use $y=h$ at Q and 2 elsewhere.

After the constant terms, block $i$ therefore contributes
$$
\frac32 V_i+\sum_{\rm P} h+t\sum_{\rm Q}(1-h).
$$

Thresholding every $h$ by the same level in $(0,1)$ and integrating the binary costs over that level gives exactly the expression above. In a binary list, compared with all zeros, a run of ones saves
$$
t\cdot\#\mathrm{Q\ in\ run}-\#\mathrm{P\ in\ run}-3.
$$
At $t_*$ each such saving is nonpositive by the balance rule. Both the all-zero and all-one lists attain the minimum there. Below $t_*$ the all-zero list stays optimal, since every other cost has slope at most $q_i$. Above $t_*$ the all-one list stays optimal, since all slopes are nonnegative. This proves the formula even for continuously adjustable sliders.

As $\lambda$ increases past $v/(u+v)$ the active block switches from $qt$ to $p$. Its bill change is $(p-2q,p-q)=(-u,v)$. Distinct slopes give distinct switches. The changes appear in increasing order of $v/u$, exactly the order on the efficient boundary from smallest B toward smallest A. Collinear steps combine. Every intermediate point is attainable by interpolating the pulse values in the switching block. This proves the claimed universality. A single point needs only one F crossing.

## Sharp corner growth

The following upper bound applies more generally to any **fixed** gate of disjoint bounded convex openings described by integer coordinate bounds and inequalities $\pm x_i\pm x_j\le c$ with integer $c$. Assume nonnegative coordinates, positive rational prices, a reset at zero and unrestricted straight adjustments outside the strip. The two-meter budget set for a fixed reduced word is convex and upward closed as in [the meter argument](meter_probes.md#what-linear-prices-recover-in-a-passage-network).

There is a half-grid optimum for every scalar dial reading. For completeness choose $a$ uniformly in $(0,1/2)$. Round each fractional part below $a$ to 0, above $1-a$ to 1, and the rest to $1/2$. Restore the integer parts. This one map on the real line is nondecreasing, commutes with integer translations and negation, and preserves each input in expectation. Applying it to the entire list of visits preserves every bound, since a signed inequality is a comparison between a signed variable and an integer translate of another signed variable. Expected absolute differences are unchanged by monotonicity, so some rounding is optimal. For the four guides above even ordinary common-offset integer floors suffice because only differences occur, as in the [sliding-piece argument](../puzzles/continuous_ferry.md).

Consequently the dial value is the minimum of finitely many lines $\lambda A+(1-\lambda)B$ given by grid bills. The exposed corners are the pairs whose lines are active on an interval of positive length. After scaling by a constant depending on the fixed gate, all such pairs are integer points in $[0,M]^2$ with $M=O(L)$, since each step has bounded cost.

Along the lower chain of these points the total Manhattan length is at most $2M$. The edges have distinct directions. For $r>0$, at most $r^2$ directions can have integer length at most $r$ in this norm, and fewer than $2M/r$ edges can be longer. Taking $r=M^{1/3}$ proves $O(L^{2/3})$ corners. This counting method is classical, following [Jarník's lattice point argument](https://www.dml.cz/handle/10338.dmlcz/500690?show=full).

For the matching lower bound use every coprime pair $1\le u,v\le N$ in the fixed four-guide construction. At least $N^2/4$ pairs survive because the proportion with a common divisor is at most $\sum_{j\ge2}j^{-2}<3/4$. They all have distinct directions and use at most $10N^3+1$ crossings. For any sufficiently large prescribed odd length choose $N$ of order $L^{1/3}$ fitting that bound, then pad with copies of **RF** after the final F. Each adds two rail units and an excursion of $s$ from at least 2 down to at most 1 and back, adding exactly five to both bills at optimum. All other sliders can wait. The padding leaves the edge directions and lengths unchanged.

## Exact dial queries for a hidden word

Suppose an instrument runs the same hidden word on this known mechanism each time and reports only the optimal weighted value, as in [the one-dial experiment](meter_probes.md). The observer knows $L$ and may choose any exact weights adaptively. The goal is the full set of feasible bill pairs, with upward slack allowed. Distinct words with the same frontier need no distinction. If the word is supplied directly, no measurement is needed.

**Upper bound.** Use the known integer scale and bound $M$ above. Every crossing of two distinct active lines has denominator at most $2M$ in lowest terms, since their slopes are integers between $-M$ and $M$. Such crossings and the endpoints 0 and 1 are separated, when distinct, by at least $1/(2M)^2$. Thus at any of these positions, two value readings spaced by $\epsilon=1/(2M+1)^2$ recover an active affine piece by exact differences. Read to the right, except at 1 where the second reading is to the left.

Recover the extreme pieces at 0 and 1. If they agree we are done. Otherwise take the intersection of their lines and query there. If the value equals the crossing height, the lines are adjacent. Indeed between points where the respective lines are active, concavity forces equality to the first line up to the intersection and to the second after it. A smaller reading reveals a missing piece. Use one extra reading at distance $\epsilon$ to recover its line and recurse on both new pairs. The intersection of the tested lines need not be an actual change of slope, but its denominator obeys the same bound.

This is the [dichotomic approach to two objectives](https://arxiv.org/pdf/1610.07204#page=15) with a scalar value instrument and a known lattice scale. With $h\ge2$ active lines, four initial readings, $h-2$ discoveries at two readings each and $h-1$ adjacency checks use at most $3h-1$ readings. A single line uses at most four. Hence $O(L^{2/3})$ readings suffice.

**Lower bound.** Order the coprime directions above by increasing dial position. For each neighboring pair $d,e$, put two copies of the edge $d+e$ in a base program. A variant changes just this pair of copies to $2d,2e$. These are instructions to the compiler, so the mechanism and all prices are unchanged. The total edge vector, number of blocks, P and Q pulse counts and length are identical. Use identical padding if needed.

For a direction $d=(u,v)$ write $g_d(t)=\min((u+v)t,u+2v)$. It follows directly that
$$
2g_{d+e}(t)=g_{2d}(t)+g_{2e}(t)
$$
outside the **open** interval between their switch settings, including the endpoints. Inside the interval the left side is strictly greater, because the two minima on the right select opposite branches. The switch intervals for different neighboring pairs are disjoint.

On the base word, an exact deterministic procedure must query every such interval. Otherwise one altered word has the same transcript, even with adaptive choices, and a different affordable region. There are $\Omega(N^2)$ intervals in length $O(N^3)$. This proves the matching lower bound for the fixed gate, even with the exact length known.

## Checks and limits

The [checker and generator](../../lab/test_growing_front.py) compare the compiler to an independent dynamic program over all integer poses permitted by the four guides. The search retains the exposed lower hull separately at each last pose. A discarded line can never improve a future dial value because continuing from that pose adds the same available costs. These are sample checks.

| Largest component of the coprime directions | Crossings | Exposed corners |
|---:|---:|---:|
| 1 | 5 | 2 |
| 2 | 23 | 4 |
| 3 | 89 | 8 |
| 4 | 185 | 12 |
| 5 | 437 | 20 |

The checker also compares 49 short programs, verifies the five-crossing fractional budgets for denominators 3, 11 and 127 by [exact linear programming](../../lab/convex_words.py), tests the value-only search up through 160 corners, and checks every altered program for $N=4$ on the pieces of both value functions. All price readings are exact. The construction gives no tolerance to dial noise or promise about arbitrary irrational prices. It has neither a full Lean formalization nor physical trials. The fixed guides and word compiler are presented without a claim of historical priority.
