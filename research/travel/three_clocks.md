# Three Clocks

Rest one bead on pad zero of each of three parallel trays. Tilt the whole frame up, down, left or right. Let all beads settle before the next command. Win by landing all three on the marked pads at once. Passing a pad in flight does not count.

Use trays of 3, 5 and 7 pads. Mark pads **2, 1 and 2** respectively.

| Trays in play | Fewest tilts |
|---|---:|
| Any one tray | 4 or 8 |
| 3 and 5 | 32 |
| 3 and 7 | 8 |
| 5 and 7 | 44 |
| All three | **324** |

There is one shortest command sequence. We can make the ratio of the last two rows arbitrarily large. The mathematics below designs the targets to make the contrast optimal. Long solutions here can be repetitive. Length alone says little about human difficulty.

## Eleven rows of cells

The [generator](../../lab/three_clocks.py) uses an odd number $n\ge3$ of pads. Number them from zero. One letter $f$ swaps each pair $(0,1),(2,3),\ldots$ and fixes the last pad. The other letter $g$ swaps $(1,2),(3,4),\ldots$ and fixes zero. Each letter is its own inverse.

Pad $i$ lies at $(10i,2(i\bmod 2))$. Cut its horizontal lane 18 cells to the right. For each directed action $i\to j$ open three segments. Go vertically from pad $i$ to a cap row, horizontally right to a landing column, then vertically to the horizontal lane of pad $j$.

| Action | Cap row for $f$ | Cap row for $g$ | Landing column |
|---|---:|---:|---:|
| $i<j$ | 6 | −4 | $10j+4$ |
| $i>j$ | 4 | −2 | $10i+2$ |
| $i=j$ | 4 | −2 | $10i+6$ |

Each pair owns its two cap rows within its horizontal interval. Other pairs in the same family start at least two pad spacings apart, leaving a gap even for the long caps. The two loops use their own ends. Same-height pad lanes start 20 apart and extend 18. Each positive index is the larger member of just one pair, so every landing column is distinct. All segment ends have even coordinates, and no vertical passes through a right dead end with column residue 8 modulo 10. A crossing cannot prolong a segment by even one cell. Landings are strictly inside the intended lane.

Thus the [full decoder](../tilt/tilt_bound.md#decoding-every-attempted-move) applies. Every sequence has the same stage in every tray. A successful transfer takes at least four commands, with equality exactly for **URDL** implementing $f$ or **DRUL** implementing $g$. Retracing, stopping against a wall and using the right dead ends cannot shorten a solution. To reset from pads replay the letters in reverse order. A partial transfer can first be retraced to a pad or finished.

Each tray uses $47n-7$ open cells in an $11$ by $10n+9$ rectangle. Counting endpoints, the pad lanes and caps contribute $19n+18(n-1)+14$ cells, and the source and landing columns contribute $(9n-2)+(10n-2)$. Subtract the crossings. Every cap meets just its two endpoint columns. Pad lanes meet $2n-1$ source columns counted with multiplicity, and $3n$ landing columns. The latter count includes one additional crossing for each descending-index action and one for the upper fixed point.

## Why every goal has a unique shortest solution

Associate pad indices $0,1,2,3,4,\ldots$ with signed residues
$$
0,1,-1,2,-2,\ldots
$$
modulo the tray size. The swaps act by $f(z)=1-z$ and $g(z)=-z$, including their two fixed points. For pairwise coprime odd sizes $n_i$ the Chinese remainder theorem identifies the whole tuple with a single residue modulo $M=\prod_i n_i$. The same two reflections act on it. Its graph is one path on $M$ vertices with a loop at either end.

Use the unique centered representative $T$ in $[-(M-1)/2,(M-1)/2]$. Its distance in letters is
$$
d(T)=\begin{cases}2T-1&T>0,\\-2T&T\le0.\end{cases}
$$
Walk along the path by alternating $f,g$ starting with $f$. The shortest solution is unique even as a physical word. In the opening example use 40 repetitions of **URDL DRUL** and one **URDL**.

## A sharp bound for dropping any one tray

For at least two trays put $N_i=M/n_i$. Omitting tray $i$ leaves centered representative $z_i$ modulo $N_i$. Write $F=d(T)$ and $W=\max_i d(z_i)$. We seek a difficult simultaneous goal even when **every** proper subset is easy. Adding a goal cannot shorten the minimum, so the worst proper subset is measured by $W$.

**Theorem.** With $H=\max_i N_i$ we have
$$
F-W\le M-H.
$$
Indeed $T-z_i$ is a multiple of $N_i$ of absolute value less than $(n_i+1)N_i/2$. Hence $2|T-z_i|\le M-N_i$. The function $d$ changes by at most two per integer step, giving the bound. It is sharp for all sizes. Use $T=-(M-1)/2$, which reduces to $z_i=-(N_i-1)/2$. Every tray targets its last pad.

### Finding the easiest subsets at the maximal gap

There is a faster alternative to checking all goal tuples. Suppose $\max n_i<2\min n_i$, so $H<2L$ for $L=\min_i N_i$. Put $\delta_i=(H-N_i)/2$ and $\Delta=(H-L)/2$. Among targets with the largest possible gap, the feasible $W$ before excluding home pads are **exactly**
$$
\Delta,\Delta+1,\ldots,H-1.
$$

To prove this, a proposed $W$ fixes the full distance $F=M-H+W$, hence the whole target. Write $c$ for the signed residue at index $W$. The full representative is $(M-H)/2+c$ for odd $W$ and $-(M-H)/2+c$ for even $W$. In the first case $z_i=c-\delta_i$, in the second $z_i=c+\delta_i$. Indeed reducing drops a signed multiple of $N_i$ and these expressions are centered because $\Delta<L/2$ and $|c|\le(H-1)/2$. The values span $\Delta$. All integers with distance at most $W$ fit in the interval $[-\lfloor W/2\rfloor,\lceil W/2\rceil]$ of width $W$. The witness $c$ is one endpoint, and the others extend toward the opposite end. The interval contains them all exactly when $W\ge\Delta$.

Start at $\Delta$ and skip any case with $T$ divisible by some $n_i$ to eliminate home pads. The first survivor is the unique easiest worst subset among all nonhome targets maximizing the absolute gap. A survivor always exists by the last-pad example. For sizes $9,11,13,17$ the procedure gives pads $5,1,1,4$ with $F=20021$ and $W=573$. The scan needs just two candidate distances in this example.

For fixed $k\ge3$ choose $n_i=s+i k!$ for $0\le i<k$ and $s\equiv1\bmod k!$ sufficiently large. Any prime shared by two sizes divides $k!$, which is impossible. Here $\Delta$ has order $s^{k-2}$. Among $k+1$ successive even candidates starting at or just above $\Delta$, each tray can forbid at most one since the full signed residues change by one. Thus the gap is maximal with $F$ of order $s^k$ and $W$ of order $s^{k-2}$ in linear space. This order for $W$ cannot improve if every omission is strictly easier. Two equal $z_i$ would solve all trays together, whereas any two distinct ones differ by a nonzero multiple of the product of the other $k-2$ sizes.

## The unique best triple

Use sizes $p=m-2,q=m,r=m+2$ for odd $m\ge5$. They are pairwise coprime. Require a nonhome target in every tray and $F>W$. First minimize $W$, then maximize $F$. The unique winner has pad indices $(2,1,2)$ for every $m$. It also uniquely maximizes $F/W$.

**Lower bound on the worst pair.** Suppose $W\le2m$. The three omitted representatives lie in $[-m,m]$ and must be distinct. Sort them. The gap between any two is a positive multiple of the remaining tray size. If the endpoints omit $q,r$, the adjacent gaps sum to at least $q+r>2m$. If they omit $p,q$, that sum is at least $p+q=2m-2$ and divisible by $r$, which has no multiple in $[2m-2,2m]$. So they omit $p,r$. The two adjacent gaps total at least $p+r=2m$, forcing the endpoints to be $-m,m$. Both solve the middle tray, giving a forbidden home target. This proves $W\ge2m+1$.

**Attainment.** The pad triple represents $(-1,1,-1)$ in signed notation. Check the centered residues directly by reduction.
$$
T=\frac{m-1}{2}(m^2-4)-1,\qquad (z_p,z_q,z_r)=(m+1,-1,1-m).
$$
Consequently
$$
F=(m-1)(m^2-4)-3,\qquad (d(z_p),d(z_q),d(z_r))=(2m+1,2,2m-2).
$$
This attains both $W=2m+1$ and $F-W=M-H$. The additive upper bound implies $F/W\le1+(M-H)/(2m+1)$, with equality requiring both bounds. A fixed full distance specifies exactly one target. This proves both uniqueness claims, including $m=5$ where the comparable-size hypothesis fails.

## What Lean proves

[ClockGap](../../proofs/ClockGap.lean) starts with centered representatives, divisibility and the signed price function. It proves the upper bound for an arbitrary family, the matching last-pad arithmetic, the two inequalities for the candidate interval, the triple packing bound and the price and uniqueness of the displayed optimum. The packing proof needs only the middle goal to be nonhome. The tray geometry, identification with modular reflections, existence of the common representatives by the Chinese remainder theorem, asymptotic family and the implementation of the search stay outside this file.

## Prior work and checks

The automaton encoding and synchronized modular clocks have precedents. [Fekete et al., Observation 9, Lemma 10 and Section 6](https://www.ibr.cs.tu-bs.de/users/fekete/hp/publications/PDF/2026-tiltautomata_socg.pdf#page=9) give a four-tilt binary encoding and synchronize tally automata for gathering. [Akitaya et al., Theorems 4–5 and 7](https://erikdemaine.org/papers/2048_CCCG2020/paper.pdf#page=3) use congruences for meeting times and coprime periods for reachability. [Ang and Shallit](https://arxiv.org/pdf/0910.1528#page=1) study the maximum shortest common word of two automata. [Funke et al.](https://cdn.aaai.org/ojs/10656/10656-13-14184-1-2-20201228.pdf#page=1) discuss shared unit steps and distinguish simultaneous finishing from visiting goals separately. Here the optimization compares the entire challenge against **all** omissions, with nonhome targets and free full tilts. This comparison establishes scope, without a historical priority claim.

~~~console
python -B lab/three_clocks.py 5 --search --check
python -B lab/test_three_clocks.py
~~~

The [tests](../../lab/test_three_clocks.py) search the open cells under all four commands for every nonempty subset and every goal at $m=5,7,9$. They check shortest-word multiplicity and independently optimize the goal tuple. They also search first returns for odd sizes through 35, test the formulas for odd $m$ through 499 and compare the gap scan with exhaustive searches. These are mathematical results and discrete checks. Free stopping mid-lane, friction, diagonal tilts and physical trials are outside this model.
