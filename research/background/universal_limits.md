# What can a universal puzzle model preserve?

**Use a common way to ask questions. Do not assume a common finite state space.** One angle can generate infinitely many distinguishable futures. A tiny physical mechanism can demand memory from its player. A proof that uses only one bit can certify a mission whose full history cannot be replaced by that bit.

These are stress tests for the [universal framework](universal.md), [research atlas](atlas.md) and [model contract](model_contract.md). The named examples are mathematical proposals. No hardware performance or historical priority is claimed.

## First decide which answer must survive

| Claimed transfer | Small test that can defeat it | Repair to try |
|---|---|---|
| Same successful records imply the same guaranteed solution | A concealed selector may reject an otherwise successful move | Keep failed outcomes and attach choices to observations |
| A rule can be implemented because it works in every physical state | Two hidden states require opposite first commands | Choose one action for the entire information history |
| Current physical possibilities suffice for optimal control | The same hidden part may have accumulated different wear | Carry cost and mission memory per possible state |
| A finite mechanism implies a small player strategy | Late Address hides its scan before revealing the requested bit | Count the player's memory separately |
| A broad acceptance region implies a finite exact command graph | Drift Dial revisits both sides of its boundary arbitrarily closely | Check a separation margin and sensitivity to future inputs |
| A smooth motion produces a finite crossing word | A tip can cross a line infinitely often while coming to rest | Count full traversals of a band or retain a richer event model |
| A common optimum preserves play | A hidden extension can reject a longer test or alter route counts | Compare the specific records, protocols and counts at issue |

## When complete records suffice for a strategy

Consider one player with perfect recall. At each decision the player sees a report, remembers previous reports and commands and chooses a command. The environment can choose any allowed response. Assume a common command alphabet. Expose the command menu when the player can see it. Otherwise include attempts at unavailable commands as explicit outcomes, including failure where appropriate. Decide who may stop and whether a blocked command costs time.

Define a **complete record** as the alternating public reports and commands of a maximal play, annotated for the verifier with its outcome, relevant events and cost. Include deadlock, refusal, timeout, hidden motion that never returns control and infinite play when possible. Give such outcomes explicit verdicts. The player cannot use annotations they did not actually observe.

**Policy filtering lemma.** Suppose two devices have equal sets of complete records. Any deterministic observation-based policy then has the same set of possible annotated outcomes on both. With record inclusion, the device with the smaller set admits at most the outcomes of the larger one under that policy.

To prove this, discard each record containing a command inconsistent with the policy on the preceding public history. Every play of the policy survives. Conversely, a surviving record already has a realizing play of the device. The policy issues precisely its commands at each decision, so the same environmental choices realize the play under the policy. The filter depends only on the public history, so it preserves equality and inclusion. Assume every admissible policy has at least one maximal outcome. Otherwise an empty outcome set can make an impossible command look like a guarantee.

This is a semantic criterion, potentially as expensive as recording the whole puzzle. It covers worst-case outcomes for this single-player interface. It loses multiplicities and probabilities. A surrounding mechanism may see ports hidden from the player, and two cooperating players may have different private histories. Compare those interfaces separately. For compositional conditions see [replacement](replacement.md), [output-feedback controller refinement](https://arxiv.org/abs/2002.02687) and [testing with explicit quiescence](https://ris.utwente.nl/ws/files/247005786/Tretmans1999automatic.pdf).

### Two commands separate a route from a guarantee

Both devices display the same blank face. One attempt, left or right, ends the game.

| Device | Hidden selector | Left | Right |
|---|---|---|---|
| A | Either setting | Win | Win |
| B | 0 | Win | Lose |
| B | 1 | Lose | Win |

Their successful command sets are identical. Each state of B has a winning action. Yet no policy guarantees success on B. The successful-word discrepancy in the atlas is infinite because no successful word is lost. The failed outcomes carry the entire difference.

The wrong proof chooses an action *after* selecting the hidden setting. The [Lean interface note](../boards/interfaces_lean.md#which-information-must-survive-the-join) checks this separation and its minimality for individually solvable one-decision settings.

To transfer a reference policy, first decode the reference public history from the available concrete history, without looking ahead. Select one implementable action for all concrete worlds consistent with that history. Every resulting concrete response must correspond to a permitted reference continuation, with the right observations, cost bound and terminal behavior. If one reference action expands to several physical moves, prove that the internal protocol terminates or explicitly account for its possible divergence.

### A two-command diagnosis that no preset test guarantees

Two covered blocks differ only in the mark beneath a sliding shutter. The investigator must say which block is present. First press the shutter. Either a left or a right stud rises, independently of the block type. Now choose one stud to depress. Choosing the raised one exposes the mark. Choosing the other returns a blank. Either choice ends the trial. Allow both commands, including the blank outcome, on either side.

The optimal adaptive cost is two. The first report cannot identify the block. Following it to the matching stud always can. Yet for each preset command sequence there is a common transcript on both blocks. The opposite stud could have risen. With two or more trials a fixed stud selection still lacks a guarantee if the shutter may change sides at every reset. If the same side stays selected, two preset trials testing opposite studs suffice.

Thus “every fixed experiment can be mimicked” has a different order of choices from “every policy can be mimicked.” Record equality would be stronger than the nonempty intersections here. Compare [Kushik and colleagues on adaptive distinguishing experiments](https://doi.org/10.1007/s10009-014-0357-7), the [fixed-price versus adaptive track tests](../observation/diagnosis.md), and the [cost of moving the probes](../puzzles/tactile.md).

### A local matching proof can fail on equivalent devices

Early Coin and Late Coin offer exactly two commands in sequence. Push returns a blank signal. Read returns red or blue and terminates. In Early Coin an internal selector chooses its permanent color on push. In Late Coin the single intermediate state branches only on read. No interface can inspect the selector between commands. Costs depend only on the command.

All maximal public records agree. Try to match each transition of Late Coin by one transition of Early Coin, keeping their successor states related. At the blank report the unique Late state must match an Early state with one fixed color. That state cannot match both possible next reports. **Failure to find this statewise proof does not establish a public distinction.** A set containing both Early possibilities suffices for this comparison. A new port that senses an already-seated selector may distinguish the devices. See [Lynch and Vaandrager on forward and backward simulations](https://www.sciencedirect.com/science/article/pii/S0890540185711340).

### Every finite experiment can agree and eventual success still differ

A hidden counter is initially some arbitrary positive integer. Pressing decrements it and releases at zero. A second version also permits a seized counter which never decrements and never releases. Both have identical finite unfinished prefixes and identical finite completions. Continuous pressing eventually succeeds in every world of the first device but has no uniform finite command bound. The second admits an infinite failure. Any proposed finite distinguishing test can be mimicked by choosing the first counter long enough.

This example uses infinitely many initial possibilities. For a fixed policy on a finitely branching tree with finitely many roots and all maximal runs admitted, unbounded lengths of unfinished prefixes would give an infinite unfinished branch. Repeatedly choose a child with unbounded remaining depth. Thus guaranteed eventual termination **does** imply a uniform step bound there. This argument fails if an external fairness rule excludes that very branch.

### Even all possible records can miss probability

Press until a detent releases. On A each attempt succeeds independently with probability 1/2. On B half the units are permanently stuck and the others behave like A. Treat every sequence consistent with locally possible outcomes as a possible play. Both admit any finite number of failures followed by release, and both admit perpetual failure. Neither guarantees release against an adversary.

Under the probability laws, failure after n presses has probability \(2^{-n}\) on A and \(1/2+2^{-n-1}\) on B. Eventual release has probability one on A and one half on B. A hidden parameter chosen once must remain fixed through subsequent presses. A resampled fault is another device. For distinctions between sure and probabilistic objectives see [Chatterjee and Doyen](https://arxiv.org/abs/1107.2141).

## Memory belongs to several different places

### Two rails with hidden wear

Exactly one of two rails is fragile. The player never learns which. A demonstration makes n visible left or right presses, returning the handle to center between presses. The player must then make n more presses. A press on the fragile rail costs one unit of hidden wear. The other rail costs nothing. There is no feedback during the player's turn. Minimize the worst possible total wear, including the demonstration.

**The optimum is n, and achieving it requires exactly n+1 distinguishable memory states at the handoff.** The two rail totals sum to 2n. Either rail might be fragile, so the larger total must be at least n. If the demonstration made j left presses, make exactly n−j more left presses and j right presses. This balances the totals. Remembering j suffices. Two different j values require different numbers of subsequent left presses, so merging them at the handoff fails on at least one demonstration.

For n = 1 the same physical belief, “either rail may be fragile”, occurs after both demonstrations. A rule looking only at that belief and the centered handle must give the same answer. It can incur wear two. Remembering the previous press and doing the opposite guarantees one. The missing data are the accumulated costs **associated with each possible rail**, not merely the largest cost so far. That largest cost is one in both histories.

With a fixed wear budget, augment each possible world by remaining allowance before applying the [belief recursion](hidden_state.md). If wear changes friction or breaks a part, it also belongs in physical state. If it only affects scoring, it can remain in mission memory. A finite proof of an optimum need not reproduce all such memory. In the [Crescent proof](../observation/history_proof.md), parity and two adjusted prices bound the optimum, while parity alone permits a false acceptance.

### Late Address, a tactile strip that must be remembered

A one-way reader presents n freely chosen binary bumps. The player gets one tactile reading per bump. The strip disappears behind a shutter. Only then is a station number i revealed. Set one answer lever to the bit at i. A wrong answer loses. The scan has no controllable timing, no marks or external notes are permitted, and every mechanism visible at the handoff is reset to the same position. Any persistent player aid counts toward memory.

There are **exactly \(2^n\) required memory states at the handoff**, equivalent to n bits. Storing the strip suffices. If two distinct strips leave the controller in the same state, choose a station where they differ. The same address is then followed by the same response, wrong on one strip. This is the one-way [INDEX argument](https://theory.stanford.edu/~tim/w15/l/w15.pdf#page=33) applied to a tactile mission.

Reveal the address first and allow the reader to announce when that station passes. Now only the chosen bit has to survive the handoff. If the player must count stations, include that counter in the scan phase. Changing the order of the same clues can change the required memory by an exponential factor in the number of controller states.

For each fixed n this is a finite problem. Across all lengths no single finite-state controller can solve every version. A single idealized reader accepting arbitrarily long **finite** strips also defeats every finite-memory controller, since it contains every length as a case. It assumes unbounded input capacity and eventual end-of-strip. An endless strip would create a different termination problem. A finite physical tray has a capacity to record.

This is distinct from [Crosscheck](../puzzles/tactile.md), where the player chooses the next measurement and physically moves the measured objects. Its row-versus-ring cost difference depends on the available schedules. Late Address fixes the measurement order and tests storage.

## Drift Dial, one angle with no finite exact record graph

An ideal sealed rotor starts at angle zero, measured in turns modulo one. Each press advances it by a fixed irrational fraction \(\alpha\), for example \(\sqrt{2}-1\). A final test succeeds precisely in the open arc \(I=(1/4,1/2)\). It ends the attempt. Pressing again without testing is allowed. There is no automatic release on entering I.

**Every start angle has a bounded wait for a successful test.** The forward multiples of an irrational turn are dense on the circle. One elementary proof puts N+1 multiples into N equal bins. Two lie in the same bin, giving a positive step count whose rotation is a nonzero distance less than 1/N from a full turn or zero. Repeating that count walks a fine mesh around the circle in one direction or the other. Since N is arbitrary, every open arc is visited. The open sets \(I-j\alpha\), for nonnegative integers j, therefore cover the circle. Compactness gives a finite subcover. Its largest index bounds the wait for any starting angle. This is an existence bound for a suitable test time per start. With a completely hidden arbitrary initial angle and no feedback, no single test time works for all starts.

**No finite automaton recognizes exactly the successful press counts.** After two different prefix lengths i and j, the rotor angles differ by a nonzero turn d modulo one. A proper open arc and its translate by d differ on an open subarc. By density, a common suffix of presses can put one rotor strictly inside I and the other strictly outside. Testing then gives opposite results. Thus every prefix length needs a distinct future behavior. This is the [distinguishable-suffix test](https://theory.stanford.edu/~trevisan/cs103-14/lecture15.pdf). See also [coding rotations on intervals](https://arxiv.org/abs/math/0106217).

**A finite bench test can be misleading.** For any fixed maximum H ≥ 1, none of the first H presses from zero lands exactly on the rational boundaries. Let m be the smallest circular distance to either boundary over counts 0 through H. A rational advance within m/(2H) of \(\alpha\) has precisely the same test verdicts through H. Its future is periodic and therefore eventually disagrees with the irrational device. A gear ratio specified by integer tooth counts is rational. The irrational rule models an ideal continuous drive, not a claim that physical precision can establish irrationality.

For a finite mission, replace the all-time question by a tolerance calculation. With initial angle error at most e and per-press angular error at most b, a verdict at count j is certified if the nominal distance to the closest boundary exceeds \(e+jb\). The condition is sufficient. Failure of the inequality alone does not exhibit a bad trial.

### Two finite indexed dials with an arbitrarily late first difference

How much of the last effect survives with **only rational parts**? Use the same open quarter-turn window and a sealed, indexed rotor. One press costs one. A free terminal test reports only success or failure. The player has no view of the indexing and no side channel through sound, force or travel. If resets are offered, each restores zero in the same unit.

| Dial A, turns per press | Dial B, turns per press | First successful test on either | First count giving opposite verdicts |
|---|---|---|---|
| 12/29 | 29/70 | 1 | 32 |
| 408/985 | 985/2378 | 1 | 1,087 |
| 13,860/33,461 | 33,461/80,782 | 1 | 36,926 |

For the smallest pair, press 32 leaves A at index 7 of 29 and B at index 18 of 70. Only B succeeds. No adaptive experiment spending fewer presses can guarantee identification, even with resets. Every shorter trial gives the same report on both, so the entire sequence of decisions is the same. Testing once at the listed count suffices.

**Construction and proof.** Start with \(p=41,\ q=29\). Repeatedly replace the pair by \((17p+24q,12p+17q)\). Direct expansion preserves \(p^2-2q^2=-1\), and both integers stay congruent to 1 modulo 4. Put

\[
r=p+q,\qquad \beta=(p-q)/q,\qquad \gamma=q/r,\qquad N=(p+3q)/4.
\]

Each press adds \(\beta\) turns on A and \(\gamma\) on B. Since \(p/q=\sqrt{2-1/q^2}\) lies between 1.4 and 1.5, both pass the first test after zero. Their difference in advance is exactly \(1/(qr)\). For every count \(0\le t\le N\), B lies \(t/(qr)<1/(2q)\) turns ahead of A because \(N<r/2\).

The positions of A lie on the grid of multiples of \(1/q\). The half-turn boundary is halfway between grid points. The only grid point from which the small extra motion can change the verdict is \(1/4-1/(4q)\), just short of the lower boundary. Reaching it requires

\[
4tp\equiv -1\pmod q,\qquad\text{equivalently}\qquad 4t\equiv p\pmod q,
\]

using \(p^2\equiv-1\pmod q\). Up to N this occurs just twice, at \((p-q)/4\) and N. The first count lies below \(r/4\), so B still falls short. At N, B reaches \(1/4+1/(2r)\). This proves the first difference. The ideal irrational dial with advance \(\sqrt 2-1\) lies between the other two on each short forward displacement. It agrees with B through N because its extra advance over A per step is \(1/[q(p+\sqrt 2 q)]\) and \(4N>p+\sqrt 2 q\).

**Finite verification.** Direct integer remainder checks for counts zero through N gave 8, 272 and 9,232 successful counts for A in the three rows. B had exactly one additional success in each row, at N. To reproduce, for each fraction \(a/d\) test \(d<4(ta\bmod d)<2d\).

**Tolerance.** A always stays at least \(1/(4q)\) from either boundary. For B, \(r\equiv2\pmod4\) makes the quarter-turn margin at least \(1/(2r)\). Since q is odd and coprime to r, B first reaches the half-turn boundary at \(r/2>N\). Thus \(e+Nb<1/(2r)\) protects every verdict through N on both devices, with errors measured in turns. The bound is sharp for independent adversarial initial and additive step errors of either sign. On B at N, coordinated negative errors totaling \(1/(2r)\) can put the rotor exactly on the excluded boundary. A detent that recenters the angle needs a different error model. A visibly different reset, click count or torque would create an earlier distinguishing experiment.

### Longest possible delay with a single quarter-turn window

Allow a different fixed start angle inside each sealed dial. We can now attain **two limits at once**. For the following periods the first difference occurs as late as mathematically possible, and each dial has the greatest possible worst-case angular clearance from the window boundaries over a complete cycle.

Choose an integer \(b\ge2\), put \(a=b+1,\ q=4a-1,\ r=4b-1\). Use the same test window \((1/4,1/2)\) on both dials. After j presses their angles in turns, modulo one, are

\[
A_j=\frac12+\frac{(j+1)a}{q}+\frac{5}{8q},\qquad
B_j=\frac12+\frac{(j+1)b}{r}-\frac{3}{8r}.
\]

For \(b=2\) the dials have 11 and 7 stops. Both succeed at counts 2, 6, 9 and 13, and fail at every other count through 15. At count 16 only B succeeds. Try these two settings as a blind paper game with a keeper turning the hidden circles and divulging just the final yes or no.

**Upper bound.** The periods q and r are coprime. Suppose the verdicts agree at every count from zero through \(q+r-2\). Label the vertices \(0,\ldots,q+r-1\) of a cycle by connecting each index to the index q ahead modulo \(q+r\). Coprimality gives a single cycle. Delete the last vertex. Every remaining edge connects indices differing by q or r, so the common verdicts at its ends are equal by periodicity. The remaining path connects all tested indices. Their verdicts are therefore constant and include a complete period of each device. They agree forever. This is the coprime case of the [Fine–Wilf theorem](https://doi.org/10.1090/S0002-9939-1965-0174934-9).

**Attainment.** Measuring angles relative to the upper edge in units of one index step, the open window on A has endpoints \(-a+1/4,0\). Thus A succeeds when \((j+1)a\) has residue \(-a,\ldots,-1\) modulo q after allowing for its \(5/8\) offset. On B, the \(-3/8\) offset instead selects residues \(-b+1,\ldots,0\) modulo r. Multiplication by four inverts each step size modulo its period. Hence over one cycle B succeeds at counts \(2+4i\) for \(0\le i<b\). A succeeds at exactly those counts plus \(q-2\). Since \(q-2=r+2\), repeating these lists through count \(8b-1\) gives the same two groups on both devices,

\[
2+4i,\quad r+2+4i,\qquad 0\le i<b.
\]

B next succeeds at \(2r+2=8b=q+r-2\), where A fails. This reaches the upper bound, including when blind resets are offered. The first successful test on either still takes only two presses.

**Clearance optimum.** The positions on a dial with d stops form an equally spaced grid over its cycle. In units of grid spacing the two window edges differ by \(d/4\), so for these d their fractional parts cut the unit circle into lengths \(1/4\) and \(3/4\). No grid offset can be farther than \(3/8\) from both fractions. Relative to the upper edge those fractions are 0 and \(1/4\). Both offsets above equal \(5/8\) modulo one, the midpoint of the longer interval. The uniform angular margin is therefore \(3/(8d)\) turns on each dial. This optimizes absolute angle error with exact indexing. With additive drift through count \(8b\), initial error e and step error u, a sufficient condition is \(e+8bu<3/(8q)\).

## A sufficient condition for finite exact behavior

There is a useful positive result for deterministic sampled systems. Let X be a reachable metric space that can be covered by finitely many balls of every positive radius. Use finitely many commands with total deterministic transitions. Encode unavailable commands explicitly. At each state collect its discrete observations, goal and failure flags, and any immediate response or cost for each command into a signature. Include mission memory where relevant.

Assume two bounds.

1. Whenever two signatures differ, the states are at least δ apart for one fixed δ > 0.
2. Every finite common command word w, including the empty word, sends a pair of states at distance d to states at distance at most Kd for one finite K ≥ 1, independent of the word length.

Cover X by finitely many balls of radius δ/(3K). Any two reachable states in one ball remain closer than δ after every common word, so they always give equal signatures. Equate states that agree on signatures after every possible suffix. This relation has finitely many classes, since every ball meets at most one class. It is preserved by each command, since one may prepend that command to any suffix. Its classes give an exact finite deterministic model.

This is an existence proof. Choosing arbitrary nearest grid points after each action can accumulate error and need not implement the quotient. A computable transition table needs a separate construction or certified partition. The separation argument is related to [Rabin's isolated-cutpoint result](https://www.sciencedirect.com/science/article/pii/S0019995863902900). For approximate symbolic control under stability hypotheses see [Pola, Girard and Tabuada](https://arxiv.org/abs/0706.0246).

**Each bound matters.** Drift Dial has distance-preserving presses but lacks a uniform signature margin. Its final test can emit the verdict and transition to a common absorbing state. For the opposite example, encode an infinite sequence of binary digits as ternary digits 0 and 2 in the unit interval. Put 2 at positions \(1,2,4,8,\ldots\) and zero elsewhere. A command removes the leading digit. A report reads just that digit. Different reports are separated by at least 1/3 in the encoded real number. Yet removing successive digits exposes arbitrarily small initial differences. The resulting sequence is not eventually periodic because the gaps between successive 2s are unbounded. A deterministic finite-state machine with one repeated command would eventually repeat. This example assumes exact access to an infinitely precise state. It is a mathematical counterexample to using the margin alone.

## Compact route families with two costs

The [single extra route test](universal.md#the-single-extra-route-test) asks when repeating a stage often enough makes additional routes irrelevant to all final upper budgets. A pointwise test allows a different number of repetitions for each added route. A uniform test needs a common bound. Here the number of measured costs changes the answer.

**Claim.** Let P be a finite nonempty set of old cost vectors in the nonnegative plane. Let Q be compact and contain P. Assume that for every \(p\in P\) and \(q\in Q\) some positive integer n permits replacing \(np+q\) by the sum of \(n+1\) old choices at no greater cost in either coordinate. Then **one n works for every pair**. The [three-cost segment](universal.md#the-single-extra-route-test) shows this fails in three dimensions even with continuous control. One cost is immediate by choosing the cheapest old route.

**Proof.** A replacement still works after adding more copies of p to both sides. We can therefore take a maximum over finitely many bounds. Consider the upward closed convex polygonal region

\[
C=\operatorname{conv}(P)+\mathbb R_{\ge0}^2.
\]

Its lower boundary has vertices, line segments of negative slope joining successive vertices, and two axis-parallel rays. A point p of P is either on this boundary or in the interior.

**Vertices.** At each vertex v choose a strictly positive linear price \(\lambda\) with unique minimizer v on P. Such a direction lies strictly between the normals of the adjacent sides, including at the two end vertices. For a singleton P the claim is immediate. Otherwise the smallest positive gap \(g=\min_{u\in P\setminus\{v\}}\lambda\cdot(u-v)\) exists. In a replacement of \(nv+q\), each output other than v consumes at least g of the price difference \(\lambda\cdot(q-v)\). Compactness bounds this difference uniformly. Cancel common copies of v and pad if needed. The bounded number of remaining outputs gives one repeat count \(n_v\) for this vertex over all Q. The same bound works if p lies on a ray above or to the right of v, since \(p\ge v\).

**Interior.** A point p in the interior admits a convex combination of old choices strictly below it in both costs, by moving a small distance down and left inside C. Approximate the coefficients by rational proportions without losing strictness. Repeat the resulting finite batch until its savings relative to the same number of copies of p are at least p coordinatewise. This covers the substitution of one p by any nonnegative q.

**Sloping edge.** Write \(p=L+\tau(R-L)\) for the two end vertices L and R and \(0<\tau<1\). If \(\tau\) is rational, groups of copies of p have exactly the same cost as integer numbers of the two endpoints. Make enough groups to obtain \(n_L\) copies of L and apply its uniform test.

Suppose \(\tau\) is irrational. Let \(\mu>0\) be a price vector supporting this edge, so \(\mu\cdot L=\mu\cdot R=\mu\cdot p\) is the minimum price on P. The assumed replacement implies \(\mu\cdot q\ge\mu\cdot p\). Fix one q.

- If the inequality is strict, the full supporting line contains an open interval strictly below q in both coordinates. Subtracting \(np\) from the cost of m copies of R and \(n+1-m\) copies of L gives

  \[
  L+(m-n\tau)(R-L).
  \]

  The fractional parts of \(n\tau\) are dense, as in [Drift Dial](#drift-dial-one-angle-with-no-finite-exact-record-graph). We can hit that interval for arbitrarily large n with integer m. Keeping \(m-n\tau\) in a fixed bounded subinterval ensures \(0\le m\le n+1\) for large n. Both inequalities have slack, so the same substitution works on a neighborhood of q.
- If equality holds, use the uniform count \(n_L\) already proved for L. There are only finitely many possible vectors \(z-n_L L\) with z a sum of \(n_L+1\) old choices. Every member of Q dominates at least one of them. At q the only such vector it can dominate is q itself, since each has price at least \(\mu\cdot L\) and both price coordinates are positive. Each other vector still exceeds some coordinate throughout a sufficiently small neighborhood of q. Thus every nearby member of Q dominates q. Any substitution for \(np+q\) works throughout that neighborhood.

These neighborhoods cover Q. Compactness gives a finite subcover and padding yields the required uniform count for p. Taking the maximum over P finishes the proof.

**Closed sets suffice in the plane.** Even if Q is unbounded, the assumed replacement applied to an old minimizer of either coordinate shows that every q costs at least that minimum in the same coordinate. If q exceeds the maximum old value in one coordinate, it dominates an old minimizer of the other coordinate. Such a q needs only a direct substitution. Intersect Q with the closed rectangle between the two old minima and maxima. For closed Q this leaves a compact set containing P and every remaining case. The [bounded nonclosed example](universal.md#the-single-extra-route-test) shows why retaining limit points matters.

This result uses both additive costs and free redistribution of choices between independent stages. It supplies existence of a bound. Computing one from a particular description of a continuous family, or choosing replacements without knowing future actions, requires additional reasoning.

## Continuous paths can defeat event counting

### Positive sampled clearance

Suppose clearance c(t) changes by at most K times elapsed time. For samples including both endpoints with maximum interval Δ, every time is within Δ/2 of a sample. The entire route has positive clearance if the smallest sampled value is greater than KΔ/2. The bound is sharp under that hypothesis. On one interval of length Δ, the function

\[
c(t)=m-K\min(t,\Delta-t)
\]

has positive endpoint values m but reaches zero or less when \(0<m\le K\Delta/2\). A bound on the velocity of a center alone may omit fast-moving rotating tips. See [LaValle on checking path segments](https://www.lavalle.pl/planning/node217.html) and the [physics note](physics.md).

### Infinitely many crossings before rest

An ideal tip has signed position \(x(t)=(1-t)^5\sin(1/(1-t))\) until time 1 and zero afterward. It changes side infinitely often before time 1. Its speed and acceleration both tend to zero, as their largest terms are of orders \((1-t)^3\) and \(1-t\). Thus finite duration, bounded speed and even continuous acceleration do not imply a finite word of all sign changes.

For an alternative event definition, count only full traversals from one flank of a strip to the opposite flank, with flank spacing s > 0. Rearm at the flank just reached. With speed bounded by V over duration T, disjoint completed traversals cost at least s of travel each, hence at most \(\lfloor VT/s\rfloor\) occur. This changes the rule if contact with the centerline itself triggers a latch. Such a latch needs its own behavior at accumulating events. See [Johansson and colleagues on Zeno executions](https://web.ece.ucsb.edu/~hespanha/ece229/references/JohanssonEgerstedtSCL99.pdf).

### An optimum can be missing

Imagine a guide that takes one unit of travel plus an adjustable positive stand-off d. With the stop installed \(0<d\le1\). Without it \(0\le d\le1\). Both infima are one. Only the second admits a one-unit witness. The four-way comparison in the [atlas](atlas.md) explicitly assumes attained minima. Replacing every minimum by an infimum preserves the numerical union identity but loses statements about fastest records unless attainment is checked separately.

## A short adversarial review

For each proposed reduction ask which two histories it merges. Try to find a common next experiment that yields different reports, costs, reset states or success. If no single word distinguishes the devices, try a policy that branches on a clue and check the losing outcomes too. For a continuous realization, try a reversal between samples and a repeated input near a threshold. When evidence concerns only one horizon or one controller, keep that restriction on the result.
