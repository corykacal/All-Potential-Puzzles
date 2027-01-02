# Three Shunts

Cross a gate five times. You can clear it with six units of travel on the three load sliders. **To win with both meters at 31, you must spend at least seven.** The shortest load motion puts too much travel on the expensive slider. A longer route spreads the expense.

## Challenge

Use a rail $q$ from 0 to 3 with a gate on the open strip $1<q<2$. Mount two banks of three unit sliders, all initially down. Read the first bank as the tag and the second as the load $(x,y,z)$. Outside the gate the six sliders move independently from zero to one. Inside it use the following guide.

| Pass | Tag | Load |
|---|---|---|
| 1 | $(1,0,0)$ | $x=0,\ y+z=1$ |
| 2 | $(0,1,0)$ | $y=0,\ x+z=1$ |
| 3 | $(0,0,1)$ | $z=0,\ x+y=1$ |

A tabletop interpretation uses three numbered channels. In each channel hold the matching load slider down and couple the other two by a cord over a pulley so their extensions sum to one. Engage the coupling for the crossing and release it at the boundary. A player can also enforce each row with a ruler. The tag travel is charged in either version. The analysis assumes exact readouts and no extra moving state in the couplings.

1. Start with the rail at 0. Cross forward through 1, back through 2, forward through 3, back through 1 and forward through 2.
2. Finish at rail reading 3 with both banks down. Touching a gate boundary allows any adjustment. Each meter charges total distance moved in either direction. Move simultaneously if helpful.
3. Keep both totals at most 31. Reverse a completed play outside the score to reset.

| Moving part | Meter A | Meter B |
|---|---:|---:|
| Rail or any tag slider | 1 | 1 |
| $x$ or $y$ | 2 | 1 |
| $z$ | 2 | 8 |

The mathematical version permits pauses, partial attempts and reversals. Record each complete crossing by its tag and cancel adjacent repeated tags in pairs. Require the remaining word to be 12312. Each window is a closed convex segment and the tags separate them. The [convex crossing theorem](convex_words.md#model-and-test) applies because the three tag readings keep the openings disjoint. Our cost proofs apply to the entire reduced word class. The same answers hold if only the five requested crossings are permitted.

## A sharp tradeoff

For $0\le v\le1$, hold these loads on successive crossings. Change settings by straight segments at the boundaries. Raise the first setting before entering and clear the last one after leaving.

| Visit | Pass | Load |
|---:|---:|---|
| 1 | 1 | $(0,1-v,v)$ |
| 2 | 2 | $(1-v,0,v)$ |
| 3 | 3 | $(1-v,v,0)$ |
| 4 | 1 | $(0,1,0)$ |
| 5 | 2 | $(1,0,0)$ |

The rail spends seven units. The tags spend ten. The load variations are $(4-2v,4-2v,2v)$. Thus the cost pair is

$$
(A,B)=(33-4v,\ 25+12v).
$$

At $v=1/2$ both read 31. At $v=1$ the load takes only six units but B reads 37.

**Exact budget region.** A pair of limits admits a solution if and only if

$$
A\ge29,\qquad B\ge25,\qquad 3A+B\ge124.
$$

Here is the lower bound. Every finite-cost play has finitely many complete traversals since each spends at least one rail unit. Select one interior load reading on each surviving traversal in temporal order. The rail spends at least seven. The successive tag readings, with zero at both ends, force at least ten. Extra motions cannot reduce these charges.

Write $X,Y,Z$ for the three load variations including initial extension and final retraction. Between visits 1 and 3 every load coordinate is forced to zero somewhere, counting the endpoints. Thus travel between the two unit loads costs at least two, by adding the travels to and from each coordinate's zero. The same argument works from visit 3 to 5. Reaching the first load and resetting the last cost at least one each. Hence $X+Y+Z\ge6$.

At visits 1 and 4 the load lies entirely on $y,z$. Each of those coordinates hits zero between the visits, so $Y+Z\ge4$ including the two outside portions. Visits 2 and 5 similarly force $X+Z\ge4$. Thus $X+Y+2Z\ge8$. It follows that

$$
A\ge\max(29,33-2Z),\qquad B\ge25+6Z.
$$

Eliminating $Z$ gives the three inequalities. Conversely, if the limits pass, use $v=\max(0,(33-A)/4)$ in the table. At the common limit 31, equality forces $Z=1$ and $X=Y=3$. Every solution spends exactly seven on the loads.

**Two falsifiable changes.** Fit detents so only multiples of $1/q_0$ are legal on each crossing, for a positive integer $q_0$. Compute load variation from the five sampled poses and reset endpoints. This can only decrease each bill. The sampled $Z$ is an even multiple of $1/q_0$ since the total rise equals the fall. Apply the same bounds to these samples. Even $q_0$ admits 31. Odd $q_0$ costs **$31+2/q_0$** at best, attained with $v=\lfloor q_0/2\rfloor/q_0$. In particular the two endpoint positions alone cost 33.

Alternatively keep continuous travel and replace B's price of $z$ by $t>0$. The optimum common limit is

$$
\max(29,\ 33-16/t).
$$

For $t\le4$ take $v=1$. For $t>4$ intersect the lower bounds $33-2Z$ and $25+(t-2)Z$ and take $v=4/t$. This gives a change at four from minimum load travel to a longer motion.

**Why the continuum matters.** For [isolated settings](../travel/return_words.md#reduced-words-and-their-prices), each fixed reduced word has one simultaneously cheapest vector. Even allowing several isolated letters to report the same tag cannot give this exact tradeoff in a finite design with positive rail prices. Within a bounded cost rectangle the crossing count is bounded, so only finitely many words contribute upper rectangles. Their minimal pairs form a finite set. The three sliding windows here give a whole segment of minimal pairs for one record.

**Even the unlabeled component counts separate the models.** Fix any A-limit strictly between 29 and 33. Increasing B through $124-3A$ adds the component 12312. No component vanishes or merges by the convex crossing theorem. Thus, over this bounded rectangle, the count jumps at infinitely many different B-readings as A varies. A finite gate with isolated settings has only finitely many candidate B-readings in that rectangle, independent of A. This argument needs no observer able to read the tags.

## An interval algorithm for arbitrary stops

Keep the two banks and allow any number of disjoint tags. Use $n$ load sliders summing to one during every crossing. Each tag specifies nonnegative upper stops at most one on those sliders. The allowed load is a clipped simplex. Fix a reduced word of length $r$. Write $c_{ij}$ for the stop on slider $j$ at visit $i$.

For any positive travel prices there is an exact linear description of the feasible budget region. Charge $r+2$ rail units and the straight tag transfers, including both resets. The rest is determined by a cover of the ordered visits. This works for arbitrary real stop heights.

* On each slider $j$, split $[0,\max_i c_{ij}]$ at the distinct stop heights. For each positive-width band $[a,b]$ list the maximal consecutive runs of visits with $c_{ij}\ge b$.
* For each such run $I$ create a variable $h_{j,a,b,I}\in[0,b-a]$. At each visit require that all variables whose runs contain that visit sum to at least one.
* Bill slider $j$ twice the sum of its variables. Multiply by that meter's price per unit of slider travel. The same variables must satisfy every meter.

**From motions to covers.** Take one load sample per surviving traversal. The amount in a band at extension $x$ is $\min(b-a,\max(0,x-a))$. It vanishes off the listed runs. Choose each variable as the peak band amount during its run. These peaks cover the unit load at every sample. A band begins and ends empty and also empties between consecutive runs, so its variation is at least twice the sum of its peaks. The variations of the bands of one slider add exactly to that slider's sampled variation, since for each step all bands change in the same direction. Thus the cover costs no more than the original play.

**From covers to motions.** Start empty. At each visit drop allocations on expired runs, keep all surviving allocations and fill the remaining demand from any live variables up to their specified heights. The cover inequalities guarantee enough room. An allocation never decreases while its run is live. Charge its rise and eventual drop, at most twice the assigned height. Sum allocations belonging to each slider to get its physical extension. This sum respects the stop since at most one run per band is live. The bands are accounting devices, so one need not physically fill a lower band before assigning weight to a higher one. The triangle inequality bounds the variation of the sum. Straight transfers between crossings realize the bill or better.

If all stops are multiples of $1/q_0$, minimizing **one** weighted bill always admits a $1/q_0$-grid solution. Before adding any meter inequalities, the visit matrix has consecutive ones in each column. This is the classical [interval matrix integrality property discussed by Fulkerson and Gross, Section 8](https://msp.org/pjm/1965/15-3/pjm-v15-n3-p.pdf#page=117). For a direct check, take any square submatrix, subtract each preceding row from its successor in descending order and inspect the columns. Each has at most one $+1$ and one $-1$. If every column has both, the rows sum to zero. Otherwise expand a sparse column and recurse. Thus each determinant is zero or $\pm1$. Adding unit bound rows preserves that property. Scale the right sides by $q_0$. At an optimal vertex the independent tight equations now give integral values by Cramer's rule. Greedy recovery preserves this grid. The detent calculation above shows exactly how minimizing the larger of two bills can break this guarantee.

## A threshold invisible on every proper alphabet

Use $n\ge3$ tags and $n$ load sliders. Tag $i$ caps only slider $i$ at $\delta$ with $0\le\delta\le1$. Charge one unit on every part. For a reduced word of odd length $r$, split it greedily into longest successive blocks each missing at least one tag. Let $k$ be the number of breaks and $D=\max(0,1-n\delta)$. The exact minimum is

$$
3r+4+2kD.
$$

The rail and tags cost $3r+2$. The load costs at least two to extend and clear. Each block ending at a break, together with the first letter of the next block, contains every tag. Across this span every slider comes down to at most $\delta$ somewhere. The total downward travel is therefore at least $D$ from any starting unit load. The ending load also sums to one, forcing an equal rise. Successive spans share at most one sampled endpoint. Their charges add.

For $D=0$ keep the uniform load. Otherwise keep $\delta$ on each slider and place the remaining $D$ on any tag missing from the current block. The next block begins with the formerly missing tag, so each break moves exactly $D$ from one slider to another. This proves the formula.

All words omitting even one tag have the same minimum for every $\delta$, no matter how long the word is. A full sweep first sees the difference. If $n$ is even append the first tag to make the sweep odd. The threshold at $\delta=1/n$ removes the extra charge for **every** word. Any pair of consecutive windows has a common legal load even at $\delta=0$. Optimizing switches independently misses the entire $2kD$.

For a second check use three tags and the short word 123. Give each of three meters the unit bill plus a surcharge of three per unit moved on its corresponding load slider. The optimal common limit is $15+4D$. The average bill gives this lower bound. At $\delta=0$ use loads $(0,1,2)/3,(1,0,2)/3,(2,1,0)/3$ in order. They give equal variations $4/3$. For $0<\delta<1/3$, multiply each load by $D$ and add $\delta$ to every coordinate. At or above that threshold keep the uniform load. The resulting limits at $\delta=0,1/6,1/3$ are 19, 17 and 15. The [independent rational optimizer](../../lab/test_convex_words.py) checks all three.

## Evidence and scope

~~~console
python -B lab/test_sliding_returns.py
python -B lab/test_convex_words.py
~~~

The [checker](../../lab/test_sliding_returns.py) exhausts 120,824 five-visit load records at detent denominators one through eight. It checks the tariff formula at seven prices and compares the greedy scalar rule with dynamic programming on 1,663 word and stop combinations. It also runs both directions of the interval algorithm on a separate four-visit example with varying stops. That last check concerns the load scheduling lemma, which works on even prefixes as well.

These are exact budget arguments for ideal reversible motions. The sharp cost proofs only need ordered samples and straight transfers. They do not require a continuous choice of traversal times across different plays. No friction, slack in the couplings, printed parts or hands-on trials were measured.
