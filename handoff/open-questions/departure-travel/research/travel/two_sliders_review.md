# Second reading of "Two sliders can have an optimum that no repeating route attains"

This is a check of [two_sliders.md](two_sliders.md), its Lean file and its test program. **The result stands.** Two sliders per device are enough for an optimal price difference that no repeating route attains, and the dearer device cannot do with one. Two things needed correction: the note said more about the Lean file than the file proves, and one sentence described the six base points wrongly. Both are corrected in the note.

Status: theorem 1 is reviewed, with its central inequality and the approach to 100 Lean-accepted for $r=0$. Theorem 2 is reviewed.

## Does the Lean statement say what the note says?

Yes for the difference $P-Q$, no for the opposite one.

* `Hull N u v t p` says that $p/N$ is a convex combination of the three corners with weights that are multiples of $1/N$. Every rational point of a triangle has rational weights, so for a finite lap one common $N$ covers any choice of rational poses. The corners in `Dear` and `Cheap` agree with the table for $r=0$.
* `Lap n w` demands $n>0$, period $n$ and different neighbors at all places, including the closing step. `bill` includes the closing step.
* `never` gives poses $p$ of denominator 2 with $N\,\mathrm{bill}(p)<2(100Nn+\mathrm{bill}(q))$. After division by $2N$ this is: for every play of Q there is a play of P that costs less than 100 per crossing more. With the best rational play of Q it gives $P(w)-Q(w)<100n$. The best play is rational, since it solves a linear program with rational data.
* `nearly` gives for every $k$ a lap with $n\ge k$ and a play $q$ such that every play $p$ satisfies $100n+\mathrm{bill}(q)/N\le\mathrm{bill}(p)/M+20$. Since $Q(w)$ is at most the cost of $q$, this is $P(w)-Q(w)\ge100n-20$.
* `dear_apart` and `cheap_apart` are correct for poses with any common denominator.
* **Not in Lean:** the bound $Q-P\le88n$, which is needed for the absolute difference in theorem 1, and the limiting bills. The note listed only the passage to limits, the version $r=1$ and theorem 2 as missing. This is corrected.

The file compiles with Lean 4.12.0 in about half a minute, without `sorry`. The four theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Verdict per step

| Step | Verdict |
|---|---|
| Table of openings, range $[0,320]^2$ after the shifts by 60 and 30 | holds |
| (1), the price of a forward step in P is $m+t-s$ | holds, all seven steps recomputed for $r=0,1$ |
| Third corners of P do not help on forward steps | holds, each points away from both neighbors of its opening |
| (2), the lower bound for Q with the errors $e$ | holds, all seven steps recomputed by hand. The corner check is enough because both sides are affine in the pair of poses, and the reading is an affine function on each triangle |
| Side steps: P at most $m$, Q at least $m^0-48$ | holds. The sums of the two corner distances are at most 45 for the eight side pairs, and $m-m^0$ is 0 or $r$ |
| (3), $e\ge2\lvert\text{error in }\ell\rvert$ | holds. Compared numbers are at least 1, for FG at least 3, where $\frac23\lvert y-x\rvert\ge2\lvert\log y-\log x\rvert$ |
| Balancing identity with $\beta=2r/\log6$ | holds, all seven steps recomputed. This was named as the weakest step. DA uses $\beta\log2=2\theta$ and GA uses $\beta\log3=2(1-\theta)$ for $r=1$ |
| (4), including the sign of the error term | holds, $\beta/2=1/\log6<0.56$ |
| $\lvert\psi\rvert\le13.6$ | holds. The stated range of $\varphi$ is generous, the exact one for $r=1$ is $[0,2.39]$ |
| Reversed steps and the sum over visits | holds. A turn gives at most $2\cdot13.6-40=-12.8$, a visit with a side step at most $-25.5+13.6=-11.9$ |
| Equality case, $2^a=3^b$ | holds. Every closed forward walk passes A and splits into the two loops |
| $Q-P\le88n$ | holds. Every pose of P is within 20 of the middle of its long side, so each step costs at least $m-40$. Every pose of Q is within 24 of its base point, so each step costs at most $m^0+48$ |
| The bound is approached | holds, including the closing cost of at most 20 and the limit $\theta$ of the fraction of loops ABFG |
| The limiting bills | holds. One has $P\le\sum m+o(n)$ and $Q\ge\sum(m^0-100)+o(n)$, and the difference of the two right sides is $nD+o(n)$, so both are equalities up to $o(n)$ |
| Passage from laps to all routes | holds by the closing estimate in [route_rates.md](route_rates.md#closing-a-route). The means of laps are dense in the set of rates, and an eventually periodic route has the rate of its lap |
| Theorem 2 | holds. The charges at the visits of P are independent, the pieces between turns add up, and $Q(\gamma\bar\gamma)\le2q$ uses only the symmetry of the norm |
| Consequence for irrational or unattained maxima | holds, for the device with the larger bill at the optimum |
| "Six different corners of a rectangle" | fails as worded. The base points are $(0,0),(100,0),(200,0),(0,100),(100,100),(200,100)$, the corners of two squares with a common side. Nothing depends on the wording. Corrected in the note and in the filing text |

## Programs

The seven tests of `lab/test_two_sliders.py` pass, in about seven seconds. The first line of that file still says "about a minute".

## Not checked

* The separate floating point run over 1972 laps and 600 random laps that the note mentions.
* The cited papers (Siefken, the survey of ergodic optimization, touring orthogonal polygons) were not opened.
* The proof in `route_rates.md` was read but not reviewed in full.
* No search for earlier results was repeated.

## What follows from it

The two open questions of the note, one slider on the cheaper device and fewer than six openings, remain open. Partial results are in [rotation_carrier.md](rotation_carrier.md).
