# Two Laps

Arrange six little rockers around a drum. Join their ends with six sliding pins. Can you shut the ring and still move **every** handle all the way up and down, even while somebody holds the other handles wherever they please?

The most compact arrangement at rest jams on the first lap. A different order survives. At maximum stroke a single set of pieces works, yet **no rearrangement of two sets** into one big ring works. There is a sharp formula for any number of sets.

## Play on a drum

Each upright post carries one pin that slides vertically between two stops. A rocker spans the space from one pin to the next clockwise. Each rocker has its own pivot on a short sliding sleeve with a centre catch. There are two low pivots **L**, one high **H** and three reversing **R**. The first two rockers lift their far pins as you lift the near pin. The reversing rocker lowers its far pin. The pivot position and direction of the slot distinguish the pieces.

1. With the sleeves centred, arrange all six rockers clockwise. Their mountings have a definite direction. Rotating the whole arrangement changes nothing.
2. Engage each rocker with the two pins beside it. Leave the last connection open while adjusting the heights. Close the ring without forcing a pin through a stop.
3. Try both challenges. To reset, return to centre, release the connections and rearrange the rockers.

| Challenge | Stops on the pins | How to win |
|---|---|---|
| Close fit | From $3/16$ to $13/16$ of full height | Close the ring with the sleeves at centre. |
| Two laps | From zero to full height | Close the ring and pass the sweep below. Each sleeve moves $1/10$ of full height either side of centre. |

**The sweep.** Put the sleeve of the last rocker up. Work backwards, copying the previous setting unless the rocker you just set was R, in which case switch ends. Now go clockwise from the first rocker, moving each sleeve to its opposite end. Do this twice around the drum. A jam loses. These twelve moves test every possible combination of positions, including intermediate ones. You can start at any seam.

The heights and sleeve positions are visible. Touching a stop is legal. Score an order by its largest safe sleeve stroke or by how tightly the stops can be set at a specified stroke. Distances below use the **half-stroke** $e$, measured from centre. The sleeve movements are part of play. They can be set deliberately and independently.

## How the rocker works

Look squarely at one side of the drum, with the input post at horizontal coordinate 0 and the output at 1. Put two roller pins in one straight slot pivoting at $(a,b+d)$, where $d$ is this sleeve's displacement in $[-e,e]$. The slot can run on both sides of the pivot. If the pin heights are $x,y$, collinearity gives $x+a(y-x)=b+d$.

| Rocker | Pivot at centre $(a,b)$ | Twice the next height $2y$ |
|---|---|---|
| L | $(2,0)$ | $x+d$ |
| H | $(2,1)$ | $x+1+d$ |
| R | $(2/3,2/3)$ | $2-x+3d$ |

The L and H pivots sit on the extension of a side. The R pivot lies between the posts. Adjacent sides can use separate followers rigidly fixed to one sliding post at equal heights. The sleeve guides can extend beyond the pin stops. Assume long enough slots, separable followers for assembly, rigid parts, free motion in the guides and separate working planes with no collisions. We have not checked packaging, loads, play, pin capture, assembly clearances or player trials.

**Why seating is enough.** With centred sleeves disconnect the last follower. All remaining pin heights and the height demanded by the free end are affine functions of the first pin. The admissible first-pin positions form an interval. A closing pose can be built by setting all pins there with followers released, aligning the rockers and engaging the followers. From any other legal open-chain pose the straight interpolation to the closing pose stays legal. Once closed, a fixed sleeve setting gives a unique pose, affine in the sleeve displacements as proved below. Whenever two settings are legal the straight motion between them is legal, including return to centre from any legal sweep position.

## Answers and a jam to reproduce

Read clockwise, numbering the post just before the first rocker zero.

* **Close fit** has just one solution, `LRLRRH`. The six pin heights in fifths are $4,2,4,2,4,3$. In the second challenge start this order at `-++-++`. After four changes the requested setting `+--+++` would force post 4 to $133/130$. It hits the top before that move finishes.
* **Two laps** has just one solution, `LLHRRR`. Start at heights $(44,22,11,38,46,42)/65$, then set `---+-+` and sweep. Even at the worst setting every pin remains at least $19/650$ of full height from its nearer stop.

Here is the entire six-piece search. The middle column gives the smallest half-width of a band centred at $1/2$ with sleeves at rest. The last gives the largest safe half-stroke with full-height stops. Putting the single H first would leave just $\binom52=10$ choices of L positions. The representatives below begin with L instead.

| Clockwise | Rest | Stroke |
|---|---:|---:|
| LLHRRR | 43/130 | 3/25 |
| LLRHRR | 59/130 | 3/101 |
| LLRRHR | 11/26 | 5/137 |
| LLRRRH | 51/130 | 1/19 |
| LHLRRR | 43/130 | 11/133 |
| LHRLRR | 43/130 | 11/145 |
| LHRRLR | 43/130 | 11/151 |
| LRLRHR | 51/130 | 3/49 |
| LRLRRH | 3/10 | 13/145 |
| LRHLRR | 11/26 | 5/107 |

## Why two laps suffice

Number the $n$ rockers cyclically. Write their equations as

$$
2x_{i+1}=s_i x_i+c_i+(2-s_i)d_i,
\qquad (s_i,c_i)\in\{(1,0),(1,1),(-1,2)\}.
$$

Put $S=\prod_i s_i$. Starting at post $j$, one full circuit gives

$$
(2^n-S)x_j =
\sum_{t=0}^{n-1} 2^t
\left(\prod_{u=t+1}^{n-1}s_{j+u}\right)
\big[c_{j+t}+(2-s_{j+t})d_{j+t}\big].
$$

The denominator is positive. This determines the unique closed pose before enforcing stops. Denote the centred heights by $m_j$. The exact excursion on either side is

$$
v_j=\frac{e}{2^n-S}
\sum_{t=0}^{n-1} 2^t(2-s_{j+t}).
$$

Every coefficient is nonzero, so for $e>0$ there is exactly one endpoint pattern maximizing each individual height. It sets the sign of $d_{j+t}$ to the sign of the product in parentheses. Negating the pattern minimizes that height. These are separate tests for the posts. The vector of all maxima need not occur at once.

Write $P_j$ for the maximizing sign pattern in **fixed physical order**. Going from $P_j$ to $P_{j+1}$ multiplies all entries by $s_j$ and additionally multiplies the entry at rocker $j$ by $S$. This follows by appending rocker $j$ to the end of the circuit and removing it from the start.

* If $S=1$, two opposite patterns cover every extremum.
* If $S=-1$, flipping just entry $j$ moves from one of $\pm P_j$ to one of $\pm P_{j+1}$. Starting at $P_0$, the first lap sees one pattern for each post. The next lap sees the opposite patterns. All $2n$ are distinct since any proper nonempty stretch of flips changes some but not all signs, and a whole lap changes every sign.

The backward setup constructs $P_0$. Starting from centre or checking between flips cannot cost a winning order because the entire box is safe whenever these extrema are safe. This proves the sweep for continuous controls. It also counts the minimum number of settings needed to **exhibit every extremum**. Fewer tests may suffice to detect a particular jam.

## A sharp rule for any number of kits

**Claim.** Take $2k$ low, $k$ high and $3k$ reversing rockers for any $k\ge1$. The unique order maximizing safe independent half-stroke with stops at 0 and 1 is the clockwise repetition $(\mathrm{LLHRRR})^k$, up to rotation. Its exact limit is

$$
e_k=\frac{189}{1625}\,\frac{64^k-(-1)^k}{64^k-1}.
$$

In particular $e_1=3/25$, $e_2=189/1625$, and $e_3=4033/34675$. An extra kit can reduce the maximum and another can raise it again. Every even number has the same limit. With a half-stroke of $3/25$ no larger kit count works.

**Proof.** Let $E=e(2^n-1)/(2^n-S)$. Rotating the excursion sum by one term shows

$$
m_{i+1}=(s_i m_i+c_i)/2,\qquad
v_{i+1}=(v_i+(2-s_i)E)/2.
$$

Each $v_i\ge E$ by the sum formula. Here $E$ is a rescaled stroke, accounting for the fact that revisiting a sleeve after a lap encounters the **same** displacement. Treating those displacements as fresh independent choices on every lap would give the wrong answer for odd $k$.

For one LLHRRR block the centred heights have numerators $44,22,11,38,46,42$ over 65, and $v_i/E$ have numerators $175,119,91,77,133,161$ over 63. These two periodic lists remain unchanged under repetition, since each recurrence has a unique periodic solution. Thus the largest $E$ is

$$
E_*=\min_i \frac{\min(m_i,1-m_i)}{v_i/E}
=\frac{21}{65}\frac{63}{175}=\frac{189}{1625}.
$$

It remains to rule out every rival order, including orders spread across many kits. Suppose $E>11/95$, which holds at $E_*$. At the beginning of any block let the centred height be $x$. Necessarily $x\le 1-E$. Three short blocks are impossible.

| Block | End centre | Minimum end excursion | Necessary for fit |
|---|---:|---:|---|
| LR | $1-x/4$ | $2E$ | $8E\le x$ |
| LLL | $x/8$ | $E$ | $8E\le x$ |
| RRRRLL | $5/32+x/64$ | $47E/32$ | $94E-10\le x$ |

The first two would require $E\le1/9$. The last would require $E\le11/95$. The entries follow by iterating the two recurrences, starting with excursion at least $E$.

Each run of L therefore ends immediately before an H and has length at most two. Since L outnumbers H exactly two to one, every H has its own preceding LL. Between these LLH blocks the runs of R have length at most three, or RRRRLL occurs. There are exactly three R per H, so all runs have length three. This forces the proposed order. Converting from $E_*$ back to $e$ proves the formula.

**How to search for other kits.** Start with a promising short order, compute its limiting $E$, then look for short blocks that cannot survive that level even from the most favourable allowed start. For each block initialize a possible centre interval $[E,1-E]$ and an excursion lower bound $E$. Apply the two recurrences, taking the interval image for the centre. At every step intersect the centre interval with $[v,1-v]$ using the updated lower bound $v$. An empty interval certifies a forbidden block. Test whether inventory counts force a unique cycle avoiding those blocks. This is a sufficient certificate. Surviving a finite list of local checks alone does not prove the whole ring fits.

**A control experiment.** Mechanically couple corresponding sleeves in the two copies of LLHRRR. Every setting then repeats after six rockers, so the unique pose repeats too. The larger ring recovers the full $3/25$. Independent control, even with the same visible rocker sequence, was essential to the loss.

## What a fresh command on each lap changes

Consider the same cyclic list as instructions for an **open** chain repeated indefinitely. Choose an initial pin height once. At each step someone else may choose any new sleeve displacement, even on a return to the same rocker type and position. Does every resulting trajectory stay within the stops? This is the universal-control counterpart to [choosing controls to survive](../departure/viability_prior.md).

For this question the sharp optimum is $189/1625$ for **every** number of kits, again uniquely attained by repeating LLHRRR. In fact the periodic intervals from the proof with $E=e$ give the exact test for an arbitrary order. Each interval maps onto the next as its input and displacement range freely, so starting at a centre works if those intervals fit. Conversely, from any fixed start the reachable intervals have exactly the same centre and excursion recurrences with $E=e$, initialized at the chosen height and zero excursion. Their differences from the periodic values halve in magnitude at every step. If a periodic interval protrudes past a stop, some finite trajectory exits. The forbidden-block proof now applies directly.

This explains the one-kit bonus. A closed ring with three reversals fits at $3/25$ because its return equation has a negative sign and reuses the displacements. An adversary allowed to rewrite them on successive visits can defeat that same order at that stroke. Apply `+++-+-` then `---+-+` at the sleeve endpoints. Even ignoring earlier collisions, direct substitution gives $x_{12}=(x_0+4137)/4096>1$ from every allowed start.

## Prior work and checks

* The [slotted-lever example in Truitt and Rogers, p. 1–47](https://library.pyramidal-foundational-information.com/books/Analog%20computers%20Truitt%20and%20Rogers.pdf#page=59) illustrates mechanical affine arithmetic. The [linkage literature surveyed here](../spaces/face_prior.md#full-configuration-spaces-in-other-physical-models) covers far broader realization results.
* At rest the two positive rockers are inverse branches of binary doubling. [Glendinning and Sidorov](https://arxiv.org/abs/1302.2486) study orbits avoiding an interval under that map. Here the order is chosen from fixed stock, one branch reverses direction, and the entire circuit must fit for every simultaneous displacement. This is a periodic version of a [survival question](../departure/survival_prior.md), with free starting height and a short cyclic certificate in this special family.
* The excursion calculation is an affine image of a box, or zonotope. Compare [Lützow and Althoff, Definition 5 and Lemma 1](https://publikationen.bibliothek.kit.edu/1000171484/153044446#page=3). In the project's [Seven or Nine](../boards/interface_play.md) a sign reversal changes the families of shortest plays. Here the pin pose is unique and we count the endpoint settings needed to show every extreme.

The proposed contributions are the reversible assembly challenge, the clockwise sweep and the all-inventory optimum for this particular set of rockers. No claim of historical priority or tested hardware is intended.

```text
python -B lab/sleeve.py --swing 0 --band 5/16
python -B lab/sleeve.py
python -B lab/sleeve.py --show LRLRRH
python -B lab/sleeve.py --copies 2 --swing 3/25
python -B lab/test_sleeve.py
```

The [solver](../../lab/sleeve.py) evaluates an order with a linear number of exact arithmetic operations. The optional stock search enumerates small inventories. The [tests](../../lab/test_sleeve.py) compare the sweep against all endpoint patterns on every three- and four-rocker word, check collinearity with the actual pivot coordinates, replay a jam, enumerate the 1,160 double-kit orders, and check the three forbidden blocks and coupled-sleeve control.
