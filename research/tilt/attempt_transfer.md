# A wrong tilt, a spoiled attempt and a way back

In the [nine-win puzzle](../universal/solution_size.md), the bits 11 send the player back to the start. Before even finishing the first bit, one bad tilt can send the bead into a blind end. Can a reversible hand maze copy **both** mistakes and all the ways to continue?

Yes, with a checkpoint after each settled tilt and one alternating bit in the travel limits. The same board handles arbitrarily many commands. There is also an exact test halfway through a hand movement for whether the selected command can still succeed. Reporting this result takes one more bit. These two bits have different jobs.

This addresses the [comparison of solution records](../background/universal.md#one-solution-record-in-two-physical-models). The experiment below specifies when the machines report back. It replaces the original acyclic hand board. It does not give a gravity implementation or identify a half-completed hand motion with a bead in flight.

## A checkpoint after every command

Take any finite deterministic table $f(q,i)$ on $n$ states, with $k\ge1$ commands $0\le i<k$. Declare a start state, what the player sees at each step, how to report a goal and whether to continue after a win. For the [tilt maze](tilt_space.md), take **all reachable resting cells** as the states and the six signed axes as commands. Slide to a wall to get each table entry. A blocked tilt returns its own state. Reaching a blind end, changing a tentative bit and issuing a restart command are ordinary entries. The player can see the resting cell or any agreed function of the state, command and resulting state. A monitor such as the [bit decoder](tilt_space.md#a-common-decoder-for-arbitrary-tilts) can read the common command history.

The hand maze has two marked positions per state, numbered $2q+p$ for $p=0,1$. Start with $p=0$. At each mark the player announces $i$ and gets fresh limits on the total variations of the three coordinates. Put
$$
m=pk+i,\qquad
A_m=(32+2m,\ 32+2(2k-1-m),\ 32).
$$
A command completes on reaching **any other mark** under these limits. Returning to the same mark never completes it. The operator checks only different-mark arrival and the three readings. The next phase is determined by the number of completed commands, independently of what the player sees.

**Theorem.** With a translating sphere, there is exactly one reachable other mark, $2f(q,i)+1-p$. Every completion spends exactly $A_m$. Its space of timed motions, allowing final waits, is contractible. The housing uses $2n+30nk$ rectangular boxes. One phase is insufficient in general under this rule.

Each landing is a full reset of the local travel counters at a specified pose. Thus for **every prefix**, each possible next command and every observation match in both directions. A player can stop on a loss, try again, or continue after mistakes. A reset of the logical puzzle is an actual table transition or sequence of transitions, charged as usual. The phase keeps alternating. Any policy depending on the reported history receives the same reports when commands complete. Even an infinite command stream can be implemented by concatenating witnesses on successive unit time intervals. The comparison excludes infinitely many commands completed in finite time.

Each fixed finite command word gives a product of contractible motion spaces with one time interval per command. As in the [common landing test](../universal/universal_realization.md#why-actual-common-landings-force-products), the complete physical pose agrees at the join. Here the cuts are scheduled, so restriction and concatenation are continuous inverse maps even for words revisiting a station. Total Manhattan travel is $(94+4k)$ times word length. The three separate per-command caps still matter. The sum alone would admit the wrong wires.

For a binary program with $s$ states the eleven-tilt compiler has at most $42s$ reachable stops. Each state contributes a pad, one blind end at that pad and at most ten intermediate turns plus ten blind ends for each of two bits. Merging some of these stops only reduces the count. Thus even matching **every individual tilt** uses linearly many hand-maze boxes in the original program size. This counts boxes, with no bound on practical tolerances.

### Why an alternating bit helps

For one phase, suppose a command has a state-independent budget, all motions are reversible at equal cost, and the only completion test is arrival at another checkpoint. If the command takes $s$ to $t$, reversing the successful motion makes $s$ reachable from $t$ by **the same command**. With compulsory first arrival the reversed path can stop at the last departure point of the forward path. Thus every deterministic command must act as an involution. Even with multiple representatives this applies to reported states if each representative implements the prescribed behavior. A three-cycle already fails. A tilt that moves once and then sticks fails too. This obstruction does not apply to a direction sensor or an external controller deciding which destination is correct.

Alternating prices make the reverse trip eligible in the wrong phase. The two copies are also what allow a blocked command to land at a physically different mark.

### Exactly two effort meters suffice

For some tables, even with alternating limits, **all $2k$ cap vectors must be pairwise incomparable**. Use $2k+1$ stations around a logical cycle with command $i$ adding $i+1$ modulo $2k+1$. At a given phase, if two caps were comparable, the larger would admit the smaller command's distinct destination. Across phases, if one cap dominated another, play the smaller command first and reverse its motion under the larger cap at the next turn. The reverse displacement is among $k+1,\ldots,2k$ and no command permits it. Both phases occur, and this reasoning only needs one reachable checkpoint in the smaller command's phase. It works for arbitrary reversible motions with state-independent caps and the different-mark arrival rule. In particular one scalar meter cannot realize the table.

Conversely, compress the three readings to **two** by charging
$$
(V_x+(k+1)V_z,\ V_y+(k+1)V_z)
$$
and applying the same linear map to $A_m$. Every completion must pay at least 32 vertically since it reaches a different station. The new bounds then force the two original horizontal caps. They also force $V_z<64$ since $32+4k-2<32(k+1)$. Thus only one complete wire can occur. Its two horizontal minima still force the correct code and saturate both horizontal limits. This forces $V_z=32$ as well. The successful motion families are identical under both tests. A partial motion that exceeds any original cap under the two-meter rule is necessarily spoiled.

## A housing with cycles and equal endpoint prices

Use the [three-meter construction](../universal/universal_compile.md#geometry) with the [tight insets for a round piece](../universal/round_compiler.md#shape-of-the-legal-passages). There are no tips. Write $N=2n$, $M=2nk$, $a=1/[100(N+M+1)]$ and choose $0<r<a/2$. The station column for $u$ has interval $[c_u-a,c_u]$ where $c_u=2+4ua$. Mark the point
$$
(c_u-r,\ 3,\ -r).
$$
Each of the $M$ wires joins $u=2q+p$ to $v=2f(q,i)+1-p$. Keep parallel wires. Sort them by $u+v$ and break ties by input order, using zero-based rank $j$. Give each three private columns $P,R,Q$ and four rows in order
$$
u,\ H_1,\ P,\ L_1,\ R,\ H_2,\ Q,\ L_2,\ v .
$$
Take
$$
\begin{aligned}
P=H_1&=4+4ja, & R=L_1&=1+8ja, & L_2&=2+4ja,\\
Q&=16+m-4r+(c_u+c_v)/2+R-P,\\
H_2&=16+(2k-1-m)-4r+L_1+L_2-H_1 .
\end{aligned}
$$
Use width $a$ to the right of $P,Q,H_1,H_2$ and to the left of $R,L_1,L_2$. Column boxes have $z\in[-a,0]$ and cover the entire row range with a margin $a$, including $y=3$. Row boxes have $z\in[h,h+a]$ for $h=4-2r$ and span their two endpoint column intervals. A shaft at each end spans $[0,h]$ vertically on the product of the column and row intervals.

The important change is the **average of the two station boundaries** in $Q$. For fixed $m$ the second peaks in $x$ have spacing at least $4a$ since the station sum is nondecreasing. Those in $y$ have spacing at least $8a$. Changing $m$ separates the bands by an integer shift with total rank-dependent spread below $1/10$. Other intervals stay in separate bands as in the original construction. Thus all nonincident boxes have at least $a$ of separation in some coordinate. Only the eight intended shafts per wire connect rooms.

**Proof of the prices.** Collapse extra room depths to levels $-r,h+r$. The projection to the incidence graph is continuous, and graph travel costs at most the vertical variation of the original path, by the [collar calculation](../universal/round_compiler.md#shape-of-the-legal-passages). Each shaft has effective length four. Every path to a different station must traverse at least eight full shafts because private rooms have degree two. The cap 32 therefore forces one entire wire in either direction, with no graph backtracking. Even an excursion deeper into a room would exceed the cap.

Sample the mandatory shaft cores in order. For $x$ the two peaks are at least $P+r,Q+r$, and the private valley at most $R-r$. For $y$ the path alternates from 3 through two high-low pairs and back to 3. The minimum variations are consequently
$$
\begin{aligned}
V_x&=2(P-R+Q)-c_u-c_v+8r=32+2m,\\
V_y&=2(H_1-L_1+H_2-L_2)+8r=32+2(2k-1-m).
\end{aligned}
$$
These bounds are achieved together at the indicated inset extremes, keeping each shaft's horizontal coordinates fixed and moving on the inset room levels. Reversing this motion gives the same prices. Different codes have incomparable budgets. At the starting station every incoming wire has the opposite phase code, and exactly one outgoing wire has the requested code. This proves uniqueness and exact payment. In particular motion after arrival can only be a wait.

For contractibility use the [timed contraction](../universal/round_compiler.md#contracting-all-the-detours) on the unique wire. Here the projected progress is monotone. Each edge midpoint has a positive time neighborhood in its core. A continuous mark is the mean time weighted by a triangular bump near that midpoint, as in the cited proof. Consecutive marks flank a single room. Shrink vertically to that room with joins at the marked positions, straighten the horizontal motion inside its convex inset, and slide the marks to midpoints. The first and last segments have a fixed endpoint on the station level, so the same contraction works there. The resulting allowable shaft tuples are convex and contain the common minimizing witness. These changes respect all three caps.

## Can this unfinished attempt still succeed?

Fix the last checkpoint, phase and announced command. Allow arbitrary partial motions within the caps. A prefix is **live** if some continuation completes this command without a reset. Otherwise it is **spoiled**. No restriction is imposed on turning back until a budget or the housing stops the player.

The following test handles a stop even in the rounded part of a mouth. It uses the current pose and the three spent readings $b$, together with the offered command and starting station.

1. Identify the one required wire. Reject a point off it or in extra room depth beyond the collapsed levels. Let $s$ be progress along this wire in the incidence graph from 0 to 32. Require $b_z=s$. A completion must use the unique monotone graph route. Any wasted vertical variation is fatal.
2. Number the shafts $j=1,\ldots,8$ in traversal order. For each remaining shaft with $s<4j-2r$, take its inset core rectangle. The open core spans progress $4(j-1)+2r$ through $4j-2r$. The test asks if some open core is still ahead. At the far boundary itself there is no need to reenter it.
3. On each horizontal axis start at the actual coordinate. Clamp it to each listed interval in turn, adding the absolute change each time. Finally add the distance to the target mark. Call the totals $D_x,D_y$. Accept precisely if $b+(D_x,D_y,32-s)\le A_m$ coordinatewise.

**Proof.** Every remaining mandatory core must be sampled. On a line the closest point of an interval to the current position is on the straight segment to every possible sample in that interval. The triangle inequality, applied successively, therefore proves optimality of clamping. The rectangles let both axes use their optimal samples together.

To realize the bound from an entering collar, move to the first clamped point at the present height. The allowed section is convex and contains the core. Hold that point through the shaft. In an exiting collar with no remaining core, keep the current pose horizontally until the room since the sections expand. In a room, join to the next sample or the finish by a chord. Use the same rule for all later crossings. This proves sufficiency from the actual prefix, without rearranging any past motion.

### Exactly one bit for the remaining possibilities

Specify an optional interface that allows a pending command to be cancelled. On cancellation retrace the unfinished motion under a **separate recovery allowance** of $A_m$. Restore the previous checkpoint, retain the phase and clear the counters. Reversal always fits. Recovery is an operation of the protocol, and its travel is outside the score for completed commands.

At any sampling step allow an arbitrary further finite legal fragment, including a wait. Report arrival immediately or report that the command remains pending. Optionally expose the live bit. With the checkpoint and command fixed the complete possibilities are

| Current situation | After one fragment | Cancel |
| --- | --- | --- |
| Live, pending | Live pending, spoiled pending, or the unique landing | Previous checkpoint |
| Spoiled, pending | Spoiled pending | Previous checkpoint |

Every entry is possible **from every history in its row**. Waiting suffices for a self transition. A live prefix has a completing suffix. Take a short initial part of that suffix with positive travel and immediately reverse it. The part can be made small enough to spend at most half the remaining allowance on every coordinate, because accumulated variation of a continuous finite-variation motion is continuous. Choose it before arrival. This loop spoils the command. A completion after it would, on deleting the loop, pay strictly less than the unavoidable minimum in some coordinate. A spoiled prefix can never become live by extension.

Thus the table gives a bisimulation for these sampled events, including arbitrary finite repetitions, infinite waits, and cancellation. The two pending rows cannot be merged if the possible continuations of **each particular history** must agree. At the initial mark a tiny out-and-back motion along $y$ and an equally long wait can have identical poses but different chances of finishing. One bit is necessary and sufficient for this distinction. If the meter values themselves are public, those values must also be retained.

For an exact comparison at these extra samples, put a **deferred command** in front of the tilt machine. It remembers the proposed tilt and this one bit. A sample may leave the proposal pending, spoil it or fire the actual tilt as the table permits. Cancel clears the proposal. The hand machine realizes every transition of this protocol, and conversely. Treat the fragment outcome as nondeterministic on both sides, with the player choosing proposals, sample requests and cancellations. Both admit endless waiting under this convention. Any progress assumption has to be added on both sides. A bare, already executed tilt has no such cancellation semantics. The comparison without the extra protocol is at settled commands only.

### Putting the pending bit into the tilt maze

One can also give a fully informed operator control of these outcomes on both machines. This changes who gets to choose. On the hand side, use the constructive suffix test to complete a live attempt or the short loop to spoil it. On the tilt side compile a **new** finite table with the following ports.

* Each of $2n$ checkpoints has one idle port. From idle, code $i<k$ proposes the command and moves to its live port. Spare codes wait.
* For each checkpoint and command there are two pending ports. Code 0 waits, 1 spoils, 2 completes a live attempt and 3 cancels. Completion enters the next idle port. Cancellation enters the old idle port. Impossible or spare codes wait.

Use $w=\lceil\log_2\max(k,4)\rceil$ bits for every code, read most significant bit first. Give each of the $2n(1+2k)$ ports a binary decision tree with $2^w-1$ internal states, including its root. The last bit goes straight to the next port. The [tilt compiler](tilt_space.md) uses eleven tilts per bit, hence $11w$ prescribed tilts per event. Observe at code boundaries. Under arbitrary tilts the common decoder still reports every completed bit. Keep the incomplete code until it finishes. It cannot produce a different unreported completed event. This variant stores the pending status in the grid itself.

This distinction follows the separation of discrete events and motion in [hybrid I/O automata](https://groups.csail.mit.edu/tds/papers/Lynch/LSV-hybrid.pdf) and the usual matching of labeled steps in [strong bisimulation](https://doi.org/10.1017/S0960129522000020). The price construction and the one-bit test above concern this particular interface. They do not equate the fine-scale observations, elapsed time, dexterity or recovery effort of the mechanisms.

## Reproduce

Run **python -B lab/test_attempt_transfer.py** from the root. The [checker](../../lab/test_attempt_transfer.py) uses exact rational boxes and a sphere of radius $a/3$. It checks the contact geometry of a one-state table with two loops and a directed three-cycle. It tests the two-meter rule for cycle alphabets of sizes 1, 2, 3 and 6, a spoiled loop, the shaft core boundaries and motion permitted by the extra space in a spherical collar. A separate grid replay proposes, waits, spoils, unsuccessfully tries to fire, cancels, proposes again and succeeds.

For the four-bit, nine-win example it enumerates the raw stops of the actual voxel maze by sliding under all six directions. The 202 stops become 404 marks. Reading both orientations of each wire from its shaft boxes recovers all 2,424 phase-dependent transitions. The example replays a blocked command, entry into a blind end and return, a tentative bit reversal, a restart after 11, a win and a restart after victory. The nine shortest 44-tilt wins therefore have nine corresponding motion components with 44 scheduled commands each, costing $44\cdot118=5192$ units of Manhattan travel apiece. This last comparison counts completed commands without cancellations.

There is also an immediate prediction for the [53 equal-weight wins](../spaces/solution_prior.md#reproduction-and-physical-scope). Number the directions $+x,-x,+y,-y,+z,-z$ from zero. All 110-command wins there have the same direction counts $(30,10,20,10,25,15)$, so summing $m$ gives $255+6\cdot55=585$. Each winning sequence in this new hand maze therefore spends **$(4690,4770,3520)$** with the original three meters, even while the board also implements every wrong command.

These are mathematical and digital checks. Exact readings, fixed checkpoints and contact at equality are idealizations. There has been no fabrication or player trial.
