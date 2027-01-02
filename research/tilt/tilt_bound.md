# How much room does a tilt maze need?

**Result.** In a flat grid maze, some $n$-state puzzles with only two choices per state, each acting by a permutation, require $\Omega(n^2)$ **open cells**, even if the designer may take arbitrarily many tilts per choice. This matches the quadratic upper bound of [Fekete et al., Observation 9 and Lemma 10](https://www.ibr.cs.tu-bs.de/users/fekete/hp/publications/PDF/2026-tiltautomata_socg.pdf#page=9) up to a constant. In a fixed dimension $d\ge2$ the lower bound is $\Omega_d(n^{d/(d-1)})$. The three-dimensional exponent is $3/2$.

The key is that a player is free to tilt in an unexpected direction. Reusing a lane at a different time can let the player splice the beginning of one solution to the end of another.

A [six-command construction](tilt_depth.md) attains the three-dimensional bound for every binary table and handles arbitrary commands with a common decoder. At most five prescribed tilts can force quadratic volume. The three-dimensional bound is also attained by the [eleven-command table construction](tilt_space.md) and the [eight-command permutation construction](tilt_router.md). The former covers arbitrary binary tables, including the hard permutation instances. The latter also controls every nonempty subset of balls. For bounded jumps [Three Clocks](../travel/three_clocks.md) instead uses just eleven planar rows. The worst-case lower bound does not apply separately to every table.

## The experiment

A single bead starts at a specified grid cell. A full tilt chooses one of the $2d$ signed coordinate directions and moves the bead to the far end of the maximal consecutive run of open cells on that axis. A blocked tilt leaves it still. The player must let the bead settle before the next tilt. We observe the cell after each tilt, ignoring any cells passed in flight. Each state of a desired directed graph has its own distinct marked cell or **port**. Travel is priced in tilts.

Either of these two contracts suffices for the lower bound.

* **Deadline.** For a common positive $H$, from any port the other ports attainable in at most $H$ tilts are exactly its out-neighbors other than itself.
* **First return.** Ignore the cost. Between a departure from one port and a stop at another, with no internal stops at ports, exactly the required nonidentity arcs are possible. Returns to the starting port are allowed.

There need be no prescribed words for the arcs. Paths can depend on their starting port. Different choices may take different times. Ports may have different numbers of choices. We count every free cell, including the interiors of the runs. Multiple beads, timed gates, hidden copies of a port and unequal arc-specific deadlines are outside this statement.

## A lane can serve only a few destinations

Choose one witnessing route per directed nonidentity arc, omitting blocked tilts. Keep repeated arcs if desired and count them in the degrees. Let $a$ be maximum outdegree and $b$ maximum indegree.

**Run lemma.** At most $(a+1)b$ chosen arcs ever move along one given maximal straight run, counting both signs together. This bound counts arcs once even if the bead reuses a run many times.

Take a use of that run with the shortest prefix before the move. Denote its source by $s$. Given any other use, follow the selected prefix, take the sign of the other move and then follow its suffix. The bead starts that move on the correct run. Hence the signed endpoint is exactly the one needed by the suffix. A blocked tilt in the splice is harmless. Under a deadline the new cost is at most that of the other witness. Under first return every internal stop is inherited from one of the witnesses. If the switch would stop again at the initial port before the end, that port would have been an internal stop on the other witness.

Thus every target of an arc using this run lies in $\{s\}\cup N^+(s)$. At most $b$ arcs can end at each of those targets. In particular, for two permutations at most **six** arcs use any given run. This remains true if the controls are unrelated and one player takes a thousand times as long as another.

Every grid adjacency crossed by a moving bead belongs to a unique run on its axis. If a cut of the open cells separates two sets of ports, then
$$
\#\{\text{arcs crossing the cut}\}
\ \le\ (a+1)b\cdot\#\{\text{open grid adjacencies crossing the cut}\}.
$$
Assign each arc to just its first crossing.

## A short cut even on a sparse board

Let $V$ count open cells and $\alpha=2^{-d-2}$. For $n>1/\alpha$ there is a cut with between $\alpha n$ and $n/2$ ports on its smaller side and at most
$$
2^d d\, V^{1-1/d}
$$
open adjacencies across it. The bounding box can be arbitrarily large.

Choose a smallest axis-aligned integer cube containing at least $\alpha n$ ports. Count its side $L$ in cells. Then $L\ge2$. Splitting its coordinates in halves covers it by at most $2^d$ cubes of smaller side, so it contains fewer than $2^d\alpha n=n/4$ ports. If $L\le\lceil V^{1/d}\rceil$, cut along the cube boundary. There are at most $2d L^{d-1}$ crossing grid adjacencies, as required.

Otherwise partition the grid into cubes of side $\lfloor V^{1/d}\rfloor$ with a uniformly chosen integer offset in each coordinate. A given grid adjacency crosses with probability the reciprocal of that side. The expected number cut is at most $dV/\lfloor V^{1/d}\rfloor$, so some partition meets the bound. Each tile contains fewer than $\alpha n$ ports. Add tiles until their union first reaches $\alpha n$ ports. Fewer than $2\alpha n$ are included and its boundary cuts only previously counted edges.

## Two choices force a large cut

For completeness, take independent uniformly random permutations $P,Q$ of the $n$ ports. For any fixed $S$ of size $s$ with $\alpha n\le s\le n/2$, the probability that exactly $j$ arrows of $P$ leave $S$ is
$$
\binom{s}{j}\binom{n-s}{j}/\binom{n}{s}.
$$
If the total leaving under both permutations is at most $\tau n$, each count alone is at most $\tau n$. With $\tau=\alpha^2/256$, independence and a union bound over all sets of this size give failure probability at most
$$
\frac{(n+1)^2(e/\tau)^{4\tau n}}{\binom{n}{s}} .
$$
Indeed $\binom{n}{j}\le(en/j)^j\le(e/\tau)^{\tau n}$ on that range, with the zero case immediate. The denominator is at least $(n/s)^s\ge2^{\alpha n}$. Since $4\tau\log_2(e/\tau)<\alpha$, even the sum over sizes tends to zero. The strict inequality follows by substituting $\alpha=2^{-d-2}$ and bounding $2^{-d-2}(2d+14)<64$.

Thus for all large $n$ some pair has more than $\tau n$ outgoing arcs on **every** such cut. Self-loops do not cross. The previous two estimates give
$$
 V\ \ge\
 \left(\frac{\tau n}{6\cdot 2^d d}\right)^{d/(d-1)} .
$$
If a connected example is wanted one can condition the first permutation to be a single cycle. This event has probability $1/n$, greater than the exponentially small failure bound for large $n$.

## A matching flat construction with a smaller option for local actions

The binary simulation of [Fekete et al., Observation 9 and Lemma 10](https://www.ibr.cs.tu-bs.de/users/fekete/hp/publications/PDF/2026-tiltautomata_socg.pdf#page=9) already gives a quadratic planar upper bound with four tilts per letter for the deadline test. Here is a sparse version for **permutations** that also respects first returns and can exploit the ordering of states. A board with local transitions need not pay the worst-case area.

Number the states $0,\ldots,n-1$. Put port $i$ at $(12i,12i)$ with the positive vertical direction up. Write $f,g$ for the two permutations. Draw the following axis-aligned segments, including every integer cell between endpoints. Open exactly their union.

* For $j=f(i)$ put $c=2$ if $i\ge j$ and $c=4$ otherwise. Set
  $a_i=12\max(i,j)+c$, $u_i=12\max(i,j)+c$.
  Draw from port $i$ **up** to $(12i,u_i)$, right to $(a_i,u_i)$ and down to $(a_i,12j)$.
* For $j=g(i)$ put $c=2$ if $i\ge j$ and $c=4$ otherwise. Set
  $b_i=12\max(i,j)+4+c$, $l_i=12\min(i,j)-c$.
  Draw from port $i$ **down** to $(12i,l_i)$, right to $(b_i,l_i)$ and up to $(b_i,12j)$.
* On each port row $12j$ open the segment from the port to
  $(12\max(j,f^{-1}(j),g^{-1}(j))+10,12j)$. Its right end is a dead end.

The active horizontal rows are all distinct. For a given maximum in the upper family the two possibilities are the source itself and a smaller source with that target. Bijectivity allows at most one of the latter. The same argument with minimum handles the lower family. The vertical columns are distinct by the maximum argument and their residues. A right dead end has column residue ten, unused by any vertical. Every segment has even endpoint coordinates. Therefore an incidental perpendicular crossing cannot extend a segment by even one cell. Between successive even lines, only the intended parallel segments exist. A bead passes through interior intersections without being able to turn.

## Decoding every attempted move

At a port, tilting vertically leads to the top or bottom of its column. A horizontal move right from the port enters its dead end. From a column end the player can change to the other end or move right to the outer end of that cap. From this outer end the player can go left again or move vertically to the destination row. From that landing the player can undo the vertical move, commit by going left to the target port or commit by going right to its dead end. A dead end allows only a left move back to its own port. Unlisted moves are stationary.

The following consequences hold even on several independently constructed trays under the same tilt sequence, one bead per tray.

* The stage of this description is shared by every bead. Until commitment the same source index is valid, including on a reversed excursion. A commitment applies $f$ on **every** tray for the upper excursion and $g$ for the lower one.
* The first settled port reached after leaving a given port is itself or one of the two intended successors. The direct words **URDL** and **DRUL** take exactly four tilts per operation. Every commitment needs at least four tilts since the previous one, including the initial approach for the first.
* Thus a shortest solution between tuples of ports has exactly four times the minimum number of letters in the product automaton. Its words correspond bijectively to the shortest binary words. A detour via a dead end, a blocked tilt or any retracing would prevent equality.

For every directed action $i\to j$, each of its three drawn segments has length at most $12|i-j|+8$. Each port row length is at most ten plus twelve times the sum of its two incoming displacements in index. Consequently the number of open cells is
$$
O\left(n+\sum_i (|i-f(i)|+|i-g(i)|)\right).
$$
The same layout lies within a strip of width $O(1+\max_i\max(|i-f(i)|,|i-g(i)|))$ about the diagonal. In particular bounded jumps allow a linear-area strip if it is cut along the diagonal. The tilt axes still follow the grid.

## What was checked

[TiltRuns](../../proofs/TiltRuns.lean) proves the splice and capacity bounds from the abstract endpoint rule. If distinct closed successor sets, indexed by distinct sources, share at most one target, the deadline case even allows at most $a+b$ arcs. The earliest source can account for $a$. For two users with other sources the one that arrives earlier can reach both targets, so both targets must be the single common one with the earliest source. Under first return any prefix can precede any suffix, so every user shares one source or every user shares one target. The resulting bound is $\max(a,b)$. Lean assumes this extra intersection condition for the improvements. It does not prove the grid separator, expander existence or physical construction.

Run `python -B lab/test_tilt_board.py`. The [compiler](../../lab/tilt_board.py) emits just the open cells. The [tests](../../lab/test_tilt_board.py) trace both words and search all first returns from each port for all 617 ordered pairs of permutations on one through four states. They also compare shortest lengths, multiplicities and a canonical witness for pairs of trays with independent cell and table searches. Each maze is an ideal grid. The model does not license stopping halfway, diagonal force, bouncing at an intersection or observing passage in flight.

The geometric argument is related to [Thompson's VLSI bisection lower bound, Theorem 1](https://caltechconf.library.caltech.edu/180/1/CDThompson.pdf#page=10). Here the paths are permitted to cross or reuse any lane, and we derive the capacity restriction from the semantics of the player's commands. The [earlier four-tilt permutation layouts](https://erikdemaine.org/papers/Tilt_ALGOSENSORS2013/paper.pdf#page=8) and the binary automaton construction cited above are precedents for compiled tilt motions. We make no priority claim for the grid or command encoding.
