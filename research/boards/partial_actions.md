# What a turn carries through time

**A schedule can be part of the key.** In the proposed puzzle below, 26 individual exchanges suffice. Every solution using only those 26 exchanges needs 26 beats. A longer route with 42 exchanges finishes in **24 beats**, and no schedule finishes sooner. The same trajectories certify both optima. The cost being minimized changes the answer.

This note gives a modular representation, an exact correspondence for a row of disks, and a counterexample to identifying moves by their endpoint permutations. The hardware is a proposal. The proofs use the stated controls, synchronization and event costs.

## One interface for a turn, a lock and a housing

Start with the [model contract](../background/model_contract.md). Let $Q$ be the physical configurations sufficient to determine future possibilities. For an execution $γ$ in $Γ$, retain its source and destination, duration, controlled command, internal motion, timed interface signals, public observations and ordered events. Record resources $r$ and verification evidence $E$ separately. The player need only see the public part.

The following operations apply to a finite sequence of executions. They require no finite bound on the number of states.

1. **Join successive motions.** Match the full ending configuration to the next starting configuration. Shift the second clock forward by the first duration. Join trajectories and event lists, preserving the order of events at a shared instant. Assign each boundary event to just one fragment. The zero-duration empty motion is the identity. This gives a category of legal paths when cutting and rejoining at permitted boundaries preserves admissibility. If interruptions matter, retain the unfinished controller phase too.
2. **Couple simultaneous motions.** Select trajectories over a common time interval that satisfy the declared joint controls, port equations and collision conditions throughout. Include any waiting explicitly. A shared duration is charged once. Two exchanges performed in parallel can still consume two units of wear. A third mechanism can be attached in either order if all shared signals and cross-part constraints remain available. Both constructions then select exactly the triples satisfying the conjunction of those constraints. Hiding a port prematurely breaks this argument. [Lynch, Segala and Vaandrager](https://groups.csail.mit.edu/tds/papers/Lynch/LSV-hybrid.pdf) give a formal account of hybrid trajectories and composition.
3. **Carry a record.** Over each configuration $q$ keep a set $F_q$ of admissible records. A path $γ:q→q'$ carries a relation $T_γ$ from $F_q$ to $F_{q'}$. Require the empty path to carry the identity and successive paths to satisfy $T_{γδ}=T_δ∘T_γ$ in execution order. An absent output means this record cannot take this path. If a failed attempt gives feedback or changes the world, include it as an explicit alternative execution. Keep who controls each alternative. A mission observer $M$ may merely score the path. A latch that prevents the next motion belongs in the legal state.

**Exact lift.** A base path with fragments $γ_1,…,γ_k$ is feasible from record $f$ to $g$ exactly when $(f,g)$ belongs to their composite relation, provided the recorded constraints are complete. Expanding relational composition supplies every intermediate record and hence a legal lifted path. Conversely each lifted path supplies those intermediate witnesses. If two records are independent given the full execution, update them componentwise. A product of independently chosen *endpoint* updates can wrongly combine the first record from one trajectory with the second from another.

This separates three uses of symmetry.

| Hypothesis | What follows |
|---|---|
| Every generator permutes one fixed set and is always enabled | Generated group and its arrangement orbits |
| A reversible generator is bijective only between its legal domain and image | Partial bijections. Its inverse undoes it on those states alone |
| Physical histories have duration, wear, one-way latches or irreversible observations | Keep directed paths and their effects. Reversing a spatial route need not undo the whole execution |

Even a fully reversible turn followed by its inverse can cost two beats. Canceling the pair is valid for its final permutation on the allowed domain. It can erase a checkpoint or change a time-dependent interaction. See [algebra](../background/algebra.md), [component replacement](../background/replacement.md) and [limits on finite observers](../background/universal_limits.md).

**Safe compression test.** For fixed endpoints, declare two fragments equivalent if they have the same record relation, time, resources, public trace and all signals accessible to the surrounding parts. For additive costs and time-shifted signal concatenation, this equality survives attaching any common prefix or suffix. The proof substitutes equal relations into the composition formula and shifts each following signal by the same duration. It survives a parallel attachment only if the other component sees no additional interaction and its compatibility test uses just those signals. For example, equality of final angles is insufficient if a shared shaft can stop the motion halfway. This test preserves possible boundary records. To preserve interactive choices during the fragment, expose intermediate decision points and compare their branching too.

## Passing Bay with a schedule lock

Place two amber disks at the left of a row of $n≥1$ blue disks. Move the amber pair to the right end without changing the order of either color. The rightmost amber is the leader. Label its progress $p$ and the follower's progress $q$, measured by how many blue disks lie to the left of each. At rest,

$$
0≤q≤p≤n.
$$

These coordinates determine the entire row. In order, the blocks are $q$ blues, the follower, $p−q$ blues, the leader and $n−p$ blues.

Each beat starts and ends with all disks docked. A controller enables one of the following strokes or its exact reverse.

| Stroke | Change in $(p,q)$ | Forward guard |
|---|---|---|
| X, leader passes one adjacent blue | $(1,0)$ | $p<n$ |
| Y, follower passes one adjacent blue | $(0,1)$ | $q<p$ |
| D, both pass in the same direction simultaneously | $(1,1)$ | $q<p<n$ |

A reverse stroke is legal precisely on the forward image. In particular reverse D requires $0<q<p$. Opposite-direction simultaneous passes are excluded. All selected exchanges complete in one beat. Each X or Y costs one exchange and D costs two. These are controller rules for this version.

**Physical correspondence.** Use the [Passing Bay](../background/rotations.md) clear dimensions, one disk of diameter 0.8 per unit cell. For each chosen adjacent unlike pair, isolate a width-2, height-1.9 chamber and perform a half-turn at center radius 0.5. The swept footprint fits inside width and height 1.8. Different active chambers have disjoint interiors. Their exchange motions fit concurrently. The follower has a blue neighbor on the right exactly when $q<p$. For a forward double pass, that blue is different from the one ahead of the leader. When $q=p$ the ambers touch neighboring cells and a double pass would reuse a disk. This proves the listed guards in both directions under the isolated-pair rule. It assumes one programmed exchange per chamber, no lifting, no additional open dividers and no early undocking. Free hand motion in an open tray would need a separate proof.

## Measuring a moving schedule

During a stroke let $p,q$ interpolate by normalized actuator travel, for example the fraction of a half-turn completed. For D the two actuators must advance by the same fraction at every instant. A passive register starts at zero and accumulates

$$
z=∫(p\,dq−q\,dp).
$$

Use piecewise smooth trajectories. Each permitted stroke follows a straight segment in progress coordinates, possibly at varying speed. Its increment from $(p,q)$ is $pΔq−qΔp$. A tabletop player can subtract $q$ for X, add $p$ for Y and add $p−q$ for D. Use the signed displacement formula for reverses. **Unlock at $(n,n)$ when $z=n$.** Write $Z=z−n$ for the terminal error. An arrival with the wrong reading may be reversed.

**Why a permutation is insufficient.** From $(1,0)$ when $n=2$, XY, D and YX all produce the same row. Their increments are respectively 2, 1 and 0. Even the two serial orders, both costing two beats and two exchanges, give different records. Independent spatial swaps cease to commute when their shared register is attached.

**Why equal duration is insufficient.** Suppose two forward actuators over the same unit interval use progress fractions $t$ and $t²$ instead of matching fractions. Their extra contribution is $∫_0^1(t·2t−t²)\,dt=1/3$. The endpoints and elapsed time agree with D, but the integer update fails. The discrete proof needs synchronization, or an explicit rule that updates only from commanded strokes.

### A reusable summary for this register

For a fragment keep its displacement $(a,b)$ and its signed integral $v$ measured from its own starting point. Concatenating two summaries gives

$$
(a,b,v)·(c,d,w)=(a+c,b+d,v+w+ad−bc).
$$

The cross term comes from translating the second fragment by the first displacement inside the integral. Bilinearity gives associativity and reversal gives $(-a,-b,-v)$. To apply a summary at $(p,q)$, add $v+pb−qa$ to the incoming register. This is a small noncommutative group of summaries. Keep the actual domain of each guarded path beside the summary. Identical triples can have different legal starts. The law is a special case of [Chen's identity for iterated integrals](https://arxiv.org/abs/1603.03788). It summarizes this observer, with no implication that it decides collision, legality or visibility.

## Exact range at minimum exchange count

The final progress sum is $2n$. Each individual exchange changes it by one, so a route with $2n$ exchanges uses forward strokes only. In coordinates $u=p+q$ and $h=p−q$ these routes are precisely [small Schröder paths](https://oeis.org/A224704/a224704.pdf). X goes up, Y down, and D moves two units horizontally at positive height. Each path corresponds to one command word, independently of actuator speeds.

**Theorem.** With $d$ double strokes, where $0≤d≤n−1$, the possible terminal errors at minimum exchange count are exactly

$$
Z=d,\ d+2,\ …,\ n(n−1)−d².
$$

The beat count is $2n−d$. In particular zero error forces $d=0$.

**Lower end and parity.** Integration by parts gives $Z=2∫p\,dq−n(n+1)$. At the $j$th advance of the follower, let $p_j$ be the leader's progress just before the stroke. The contribution after subtracting $2j$ is $2(p_j−j)$ plus one for a double stroke. The guard gives $p_j≥j$. Thus the error is at least $d$ and has its parity. The word $X D^d Y (XY)^{n−d−1}$ attains the lower end.

**Upper end and no holes.** Reorder adjacent letters YX to XY, DX to XD, or YD to DY. Each replacement raises the error by two and preserves legality. In the last case the original D already required positive height after Y. The other two replacements move an ascent earlier. Sorting in the order X, D, Y ends at $X^{n−d} D^d Y^{n−d}$, whose error by substitution is $n(n−1)−d²$. Sorting any route proves the upper bound. Sorting the lower witness visits every claimed intermediate value.

## A faster route that does more work

Take $n=13$. Under the lock, all minimum-exchange solutions need 26 beats. The following route uses 24 beats and 42 exchanges. Negative powers repeat the reverse stroke.

$$
X\ D^4\ X^2\ D^{-4}\ Y^2\ D^{10}\ Y.
$$

| After block | $(p,q)$ | Register $z$ |
|---|---|---:|
| Start | (0,0) | 0 |
| X | (1,0) | 0 |
| Four D | (5,4) | 4 |
| Two X | (7,4) | −4 |
| Four reverse D | (3,0) | −16 |
| Two Y | (3,2) | −10 |
| Ten D | (13,12) | 0 |
| Y | (13,13) | 13 |

### Why even arbitrary reversals cannot beat 24

Let $T$ count beats, $H$ be the maximum height $h=p−q$, and $I=∫h\,du$. At the two diagonal endpoints $I=z$, because the difference of the integrands is $d((p²−q²)/2)$. A winning path needs $I=13$.

The number of single strokes is even because height returns to zero. Each double stroke contributes an odd number to $2∫p\,dq$, each single an even number. Thus $T$ has the parity of $Z$, so a faster win would have $T≤22$.

Let $2a$ count singles. The net advance satisfies $26≤2a+2(T−2a)$, hence $1≤H≤a≤T−13≤9$. Height zero forbids the initial double stroke. For $H=1$ all doubles have height one and each single has average height one half. Therefore $I≥26−a≥17$.

For $H≥2$, distribute the expression

$$
I−26+(H−1)(T−13)
$$

over the strokes. A stroke of average height $b$ and signed advance $Δu$ contributes

$$
(b−1)Δu+(H−1)(1−Δu/2).
$$

This is nonnegative for doubles, since $1≤b≤H$ and $Δu=±2$. At each band between heights $k−1$ and $k$ there are equally many up and down singles and at least one pair. For one such pair, $b=k−1/2$ on both strokes. Minimizing the expression independently over $Δu=±1$ gives the pair lower bound $min(H+2k−4,3H−2k)$. These bounds are all nonnegative, so discard extra pairs.

| Maximum height $H$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Sum of one bound per band | 2 | 7 | 16 | 27 | 42 | 59 | 80 | 103 |
| Lower bound on $I$ at $T≤22$ | 19 | 15 | 15 | 17 | 23 | 31 | 43 | 57 |

The second line subtracts $9(H−1)$ from 26 plus the first line. Every bound exceeds 13, excluding all faster wins. This proves the **24-beat optimum** without bounding the register or assuming the route is simple.

## Testable consequences and limits

* A small independent check at $n=2$ gives the three complete forward schedules XXYY, XDY and XYXY. Their terminal errors are 2, 1 and 0. Permitting double strokes on the diagonal or forgetting the register changes the answer.
* For $n=13$ a nine-bit counter modulo 512 suffices to verify the 24-beat optimum. Each beat changes $z$ by at most 13 in magnitude. Through beat 24, $|z−13|≤325<512$. A modular hit during that horizon is an exact hit. No such equivalence is claimed for unbounded play.
* The actuator coupling, register and one-beat time for two simultaneous strokes are explicit assumptions. A passive physical realization would need a selector for disjoint chambers, a common progress constraint, a reversible integrator or exact event counter, and a way to prevent incomplete strokes from cheating the lock. Test all of them before treating the mathematical scheduler as a mechanical device.
