# One spare loop frees a clasp of arbitrarily wide bands

[Alexei Vernitski, *There are hard braids*](https://arxiv.org/pdf/2611.27472), Section 6 and Question 3, asks how many extra crossings the band diagrams $V_m$ need if one may work on at most $2m$ adjacent strands. His Theorem 24 rules out zero and gives a solution with zero extra crossings on $2m+1$ strands. Here is a proposed answer at the smaller width.

**For every $m\ge2$, exactly two extra crossings suffice.** One insertion of an inverse pair suffices for the entire solution. For example the eight-cord puzzle can be solved with at most 66 crossings present, using only windows of at most four cords. At $m=1$, the width-two rule alone cannot solve it even with insertions. The elementary three-cord rule at $m=1$ has peak two extra crossings by [One bight](hand_bight.md).

## Play and prices

Use four ordered bundles $A,P,Q,B$ of $m$ individually distinguishable cords. Read the diagram from start to finish, keeping the overstrand at each crossing. Each local replacement is between two cuts and inside $k$ consecutive positions. It must represent the same geometric braid, with the same endpoints, using at most the original number of crossings in the window. Independent crossings can commute. Also allow a small out-and-back loop of one cord over or under its neighbor, adding two crossings. Count the **peak** above starting length and the **total** number of loop insertions separately. Equivalently, twice the insertion count is the sum of all positive length changes. A length-preserving replacement costs no insertion, even when it leaves a cancelling pair on different cords. The conclusions concern this precise move convention. Cyclic shifts and reversal with inversion are optional. The solution needs neither.

Write $C(U,V)$ for passing the left bundle $U$ over the right bundle $V$. The clasp $K(U,V)$ makes this pass, then passes $V$ over $U$ to restore their order. Choose the return schedule by reversing the order of crossing events and switching which cord is above. This is equivalent to the usual block schedule by commutations. A superscript $-1$ instead reverses a diagram while keeping the same cord above at each event.

Set $K=K(P,Q)$ and $T=K(A,B)$. Let $E$ move $P$ left over $A$ and $F$ move $Q$ right over $B$. Start with

$$H=EFTF^{-1}E^{-1},\qquad V_m=KHK^{-1}H^{-1}.$$

The goal is the empty diagram. Initially there are $16m^2$ crossings. All mixed crossings put upper cords $P,Q$ above lower cords $A,B$.

## Switch one detour

Here is the key local maneuver. Start with $A,x,B$ where $x$ is one upper cord. A **left detour** moves $x$ over $A$ to the left, performs $T$, then returns $x$. The **right detour** goes over $B$ instead. Both have the same endpoints, upper path when isolated and lower braid. Separating the upper and lower heights shows equality, as in Vernitski's Lemma 26. Usually this exchange requires all $2m+1$ cords in a single window.

1. Split $B=bB'$ at its first cord. Arrange $T=C\,T'\,D$, where $C$ moves $b$ left under $A$, $T'=K(A,B')$, and $D$ moves $b$ right over $A$. This is precisely the schedule just specified.
2. Immediately after $C$, the order is $x,b,A,B'$. Insert a cancelling pair with $x$ above $b$ and commute its second crossing past $T'$. The pair uses no cord of $T'$.
3. In the first three operations, $x$ passes over $A$, $b$ passes under $A$, then $x$ passes over $b$. Reverse this order by $m$ triangle moves and commutations. Each triangle is legal since $x$ is highest. At the other end do the corresponding reverse slide using $D$, again with $x$ highest. Thus $x$ first passes right over $b$, then $C$ occurs, then $x$ makes a **left detour around $T'$**, then $D$ occurs, and finally $x$ passes back over $b$.
4. Switch this inner detour directly. Its support is $1+m+(m-1)=2m$ consecutive cords. Its switch saves exactly two crossings because $B'$ has one fewer cord. The new trips over $B'$ commute past $C,D$, giving precisely the full right detour.

This saves the one strand of working width at the price of one temporary pair.

## Finish while reusing the same pair

In the first $H$ only, switch the cords of $P$ starting at its rightmost cord. At each step the remaining left trips concern $A$ and a prefix of $P$, and the right trips concern $B$ and the complementary suffix plus $Q$. These groups are disjoint, so commutations expose the required detour. This is the first half of Vernitski's Stage 1.

After each switch except the last, retain the two refunded crossings as an inverse pair anywhere inside the smaller window. This makes that replacement length-preserving. To move the pair over any neighboring crossing, slide its generator index one position at a time to match that crossing. Adjacent indices use only three positions and both cancelling pairs are identities. Then move the pair past the crossing using only two positions. Repeat to reach the next insertion site, changing the pair's sign if needed. Thus one pair can serve every switch. On the final switch take the shortening.

The modified $H$ is $M T M^{-1}$ with $M=C(PQ,B)$. Move $K$ through $M$, commute it past $T$ on disjoint cords, then move it through $M^{-1}$ and cancel it with $K^{-1}$. Both slides use only elementary triangles. A single cord traversing entirely below a bundle can move its pass through each crossing by a triangle with the traveling cord lowest, commuting past unrelated crossings.

It remains to erase $M T M^{-1} H^{-1}$. Write $M=F C(P,B)$ up to commutation. In $M^{-1} E F$ commute $E,F$ and cancel $F^{-1}F$. The result $C(P,B)^{-1}E$ sweeps $P$ left over all of $AB$. Use the same elementary slide, now with the traveling cord highest, to move $T$ through the sweep. Cancel $T T^{-1}$ and retrace the remaining passes.

Theorem 24(ii) rules out starting without an increase. Crossing parity is fixed by the endpoint permutation, so even if arbitrary expanding windows are allowed the first increase is at least two. At width two, project the crossing *indices* onto generators $a=\sigma_1,b=\sigma_2$, discarding every other generator and retaining signs. Every two-position replacement preserves this word up to free cancellation, as do distant commutations. Cyclic shifts and reversed inverses preserve whether its free reduction is trivial. For $V_1$ the projection is the nonempty cyclically reduced word $b^2a^{-1}b^2ab^{-2}a^{-1}b^{-2}a$. Thus width two cannot solve it.

## Intermediate widths and elementary moves

For $3\le k\le 2m+1$, put $r=\min(m,2m+1-k)$. The same solution works with **peak at most $2r$**. Split off one more cord recursively until the residual clasp and traveler fit the window. After $r$ splits the inner switch saves $2r$ crossings. If all $m$ right cords are gone, the residual clasp is empty and the left detour simply cancels against itself. No large window is then needed. The total insertion count is at most $r$ using the same parking trick. To park multiple pairs, move each to the beginning before exposing the next. Even in the empty case each nested pair can be moved away as soon as it becomes adjacent. We leave optimality at intermediate widths open.

There is a separate result for **elementary moves only**, where a general replacement on three strands is unavailable. Always split all $m$ right cords. Spend $m$ pairs per traveler and cancel them before the next traveler. This uses $m^2$ insertions with peak $2m$ extra crossings and $8m^3$ triangles. The detour changes cost $2m^3$ triangles and the three full sweeps cost $2m^3$ each.

The elementary total of $m^2$ insertions is optimal. Project the whole play onto any transversal of the four bundles, retaining the same four physical cords throughout. Elementary moves restrict to elementary moves or no change. Each projected start is $V_1$, hard under elementary moves by Vernitski's Theorem 6. Thus all $m^4$ transversals must see an insertion. An insertion affects at most $m^2$ transversals since both its cords must be retained. This lower bound counts all insertions over time. A [separate peak argument](band_peak.md) gives exactly two extra crossings with free cyclic cuts. With the cut fixed at least four are required for $m\ge2$, sharp at two. See also the [crossing-track lower bounds](hand_bight.md).

## Reproduce

Run `python -B lab/test_band_loops.py`. The [checker](../lab/test_band_loops.py) replays the complete detours and final sweeps for $m=1,\ldots,6$, in elementary mode and every working width from 3 through $2m+1$. It verifies adjacent positions at insertion, legal overstrand orders at triangles and the actual support, endpoints and unchanged lower diagram of each wide switch. It checks the starting projections through $m=5$ and rejects an oversized switch. The replay spends fresh pairs each time and tests the peak. Pair recycling is proved above, separately from this computation.

This is a diagram puzzle using local rules for flexible cords. We have not built a device that enforces the windows, and crossing count does not measure tension or required clearance. The proposed answer to Question 3 is unreviewed. No historical priority is asserted.
