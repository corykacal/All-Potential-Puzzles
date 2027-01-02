# One extra seat and two branches

**At every fixed width $b\ge2$, signed trace feasibility is PSPACE-complete for two total buttons, two colors and pairwise forward-distinguishable reference states.** One button is a permutation and may be required to use one branch. This holds with no seat limit, or with a budget of **just one more seat** than the reference size. At the reference size itself the same decision on forward-distinguishable inputs is a direct indegree check.

This settles the small widths left by [Fixed width with forward distinction](trace_distinct.md). For arbitrary $2\le k\le b$ we construct instances whose two possible minimum widths are $b$ and $kb$. Allowing these parameters to grow gives an [approximation lower bound](#cost-and-approximation).

Use the [signed trace contract](branch_back.md#exact-signed-trace-compiler). All states and physical seats must be reachable from the start by forward commands. Each button has one working branch per seat. A branch is a partial injection, costs one step in either direction and can be undone. Its number is hidden. The player observes the initial color and each button, direction and resulting color. The goal is to reproduce exactly the finite traces possible from the reference start.

Maximum incoming count per button suffices as width by numbering arrivals independently. A forward prefix determines a unique continuation language. Every seat therefore projects to a reference state when forward observations distinguish the states, and every state occurs. For each inverse move the incoming source languages must cover the prescribed union. Conversely a projection respecting forward moves, colors and these unions suffices by induction on trace length. At equal size the projection is a bijection. We use the [polynomial space upper bound](../travel/trace_price.md#polynomial-space-without-listing-covers).

## The gate

Use intersection emptiness for inverse finite automata on two positive generators, PSPACE-complete by [Birget and Margolis, Theorem 3.1](https://arxiv.org/pdf/math/0701264#page=7). Positive letters act by partial injections and negative letters by their inverses. A common accepted word must run to completion in every machine and finish in a final state.

Begin with many named total columns and visible colors called roles. Unspecified entries are identities. Column $H$ sends $kb$ gate states $G_{j,m}$ to a target $T$. They share one role and form $k$ rows with $0\le j<k$ and $m\in\mathbb Z_b$. No other $H$ arrows enter $T$. Our aim is to make **each row cover all rows** if the intersection is empty, and to give **each gate state an exclusive trace** otherwise.

Column $P$ cycles $m$ within each row. Query columns 0 and 1 immediately report $m$ and $m+j$ respectively, modulo $b$. They go to terminals indexed by the query and reported value. Every row supplies every answer to either query. The two answers on separate trials identify the state. Every covering subset needs at least $b$ members.

Two conventions keep inverse degrees small.

* Each terminal under column $a$ has its own role. Pressing $a$ again sends it to a private tail with another private role, where every column is identity. This removes the terminal self-loop from the incoming count. In particular $H$ sends $T$ to such a terminal $W$ with tail $D$. The target $T$ has its own role.
* At a gate state $x$, send $Z$ forward to its own mirror $x'$. The mirror role identifies only the original role. A return column sends $x'$ back to $x$. The mirror is otherwise fixed. Thus forward $Z$ and inverse return allow visits to the mirror, but every exit goes back to the **same** gate state. Apply this convention later at each generator junction with two forward columns leading to its one mirror.

## Storing a whole row of possibilities

A regular role has a finite list of names. Each name has an ordinary state for every sheet $j$ and every mask $m\in\mathbb Z_b$. The sheet is the row from which the simulation is run. A distinct access column per regular role and name sends **every** $G_{j,m}$ to the corresponding ordinary state, keeping $j,m$. It fixes all other states. A role also has special states without sheet or mask. They receive no access arrows.

Most ordinary moves preserve sheet and mask. A matching walk can keep all $b$ masks available for a given name on the other sheet. If the original walk takes an inverse access back to the gate, these masks can therefore return to the **whole** other row. It is essential that every position of a row participate in every access.

Here is how to keep that uncertainty while distinguishing states by forward words. Within a regular role number the names from zero. Give name $i$ on sheet $j$ the code $ki+j$. Write all codes with a common number of base-$k$ digits in this role, least significant first. On query $q\in\{0,1\}$ drop the first remaining digit $e$ and change the mask to
$$m+qe\pmod b.$$
Merge results with the same remaining code and mask. A new visible role records only starting role and depth. Give each special its own path through the same roles, advancing on either query. Use only nodes reached by these queries. Other columns are identity at intermediate levels.

When no digits remain, the next query $q$ goes to a terminal reporting $m+q$ modulo $b$. Index this terminal by starting role, query and answer. A single special in the role always reports zero. At one top role there will be $k$ specials, the $h$th reporting $h$ on either query.

**Forward identification.** Follow query 0 to the last test and compare the two possible final answers. Equal answers identify a special by its constant. Otherwise the first answer gives the current mask. Changing just one digit step to query 1 adds that digit to the final report. The digit is recovered because $k\le b$. This distinguishes all ordinary states including intermediate ones.

**Two matching rules.**

1. For an ordinary walk with the same name on another sheet, a first positive query immediately reaches the identical node by choosing the appropriate mask. The first digit discarded is precisely the sheet.
2. For a special walk, an ordinary simulation can traverse arbitrarily many partial probes and reversals. Each digit operation translates the full set of masks bijectively. On reversal choose the previously intended name and discarded digit. The inverse translation again leaves all masks available even if the reversing query differs from the forward one. Thus a final answer can always be matched, reaching the exact same terminal.

Each query has at most $k$ arrivals at an ordinary digit node, one per possible dropped digit. At a final terminal it has at most one ordinary and one special arrival. Intermediate specials stay separate from ordinary nodes.

## The two climbs

The top role has one ordinary name and special states $S_h$ for $0\le h<k$. Column $Z$ sends its ordinary state $(j,m)$ to $G_{j,m}$ and $S_h$ to $G_{h,0}$. Thus reversing $Z$ from a whole row offers all ordinary masks on that sheet and one additional special.

Below the top build $k$ sides indexed by $h$, with distinct roles on each side. Each of these regular roles has one special. Every step described between ordinary names within this part preserves sheet and mask. Parallel special steps go between the specials of the roles.

* At leaf level take disjoint copies of the machines with starts $V_i$, one sentinel $W_i$ per machine and an absorbing name $X_x$ per machine state $x$. Start the whole puzzle at the special leaf on side zero. Column $P$ cycles the sides at the leaves while preserving names, and cycles the special leaves.
* For each generator $a$ make a junction role. An ordinary transition $x\xrightarrow a y$ has its own junction reached by $L_a$ from $x$ and $R_a$ from $y$. Each sentinel and absorber has its own junction reached by both columns. Send each missing half-edge of $x$ to the junction of $X_x$. Both columns from the special leaf reach the special junction. Put the mirror convention on each junction for $L_a,R_a$. Each of these columns now has at most two arrivals per junction.
* **Start climb $Z$.** Give $V_i,W_i$ an immediate common parent. No other ordinary leaf goes up. Group parents in pairs, with a possible singleton, repeatedly until one name remains. Use fresh roles at every level. Send this last name to the ordinary top name. The special path ends at $S_h$. For a given ordinary top state there is one last arrival per side.
* **Test climb $Y$.** All leaves go up. Separate the successful class (nonfinal machine states and all absorbers) from the failing class (final machine states and all sentinels). Within each class group in pairs or singletons until just one name per class remains, continuing singleton groups to keep the depths equal. Each step has its own role on this side. Success and failure names at the same depth have the same role.
* Now take one more $Y$ step to a final role on this side. **Forget the sheet**, retaining the class and mask. The special reaches its own state there. Apply the query construction to this role using just the class codes 0 and 1, with no extra sheet digit or direct access. Finally $Y$ goes to terminals indexed by side, class and mask. The special goes to the terminal for success and mask zero.

All grouping steps use $Z$ or $Y$ throughout the corresponding climb. None has an identity loop at a receiving node of the same climb since it continues upward. The last sheet-forgetting step takes $k$ arrivals. Every state is reachable. From special leaves one can climb to position zero of every gate row, then cycle to all positions. Access reaches all regular ordinary names and all remaining states are reached by the displayed moves. Query tests, the gate tests and the return from a mirror give forward distinction within each shared role.

## Why a partial return cannot expose the row

Suppose the intersection is empty. We prove equality of the row unions. Follow an arbitrary trace from one row and start with the entire other row as possible matches. Stop a comparison when endpoints agree, since every suffix then works. Whenever the matches again include a whole gate row we can restart the argument on the shorter remaining trace. This is induction on length.

Gate permutations and visits to mirrors preserve the whole row of possibilities. Gate queries and $H$ reach the same terminal or target. Access or inverse $Z$ may take the original walk to an ordinary name. The other row then supplies the same name with every mask. Follow its ordinary walk retaining these masks. The possible name steps are identical on the two sheets, including reversed grouping steps. A first query reaches the identical node by the first matching rule. A $Y$ step forgetting the sheet can likewise match the exact mask. An inverse access or a $Z$ step returning to the gate supplies the entire matching row. Identity choices cause no problem, including the self-loops at access targets.

The remaining case is an inverse $Z$ to $S_h$. The other row supplies every ordinary top mask. Until a shared terminal or return to the gate the original walk remains special. No ordinary arrow enters the special region. Ignore unfinished probes for now.

A sentinel can follow all leaf excursions, including side changes and visits to junction mirrors. It can ascend and descend along its own $Z$ branch and follow every partial $Y$ trip, retracing its original branch on return. If the special goes back to a gate state the sentinel supplies all masks there. If the special completes a query, the second matching rule gives the same terminal.

Only a completed $Y$ test needs a different choice. Find the **last descent to a leaf from its immediate $Z$ parent** before this test. It exists since the special started at the top. Use a sentinel until that step, then descend to the corresponding machine start instead. Each machine is available this way by choosing its own sentinel from the beginning. This works even after a single upward step followed by a descent.

Thereafter ignore partial test climbs, which can return to the same leaf, and side changes, which preserve the ordinary name. The remaining generator excursions
$$
L_aR_a^{-1},\quad R_aL_a^{-1},\quad L_aL_a^{-1},\quad R_aR_a^{-1}
$$
simulate a positive generator, its inverse or a stay. If some simulation needs a missing half-edge, select it and return from that junction to the absorber. It can match the remaining excursions. Otherwise every machine reads the same legal word and some machine finishes nonfinal. Either way there is a successful test climb. The step forgetting the sheet still allows every mask. Select zero to reach the special terminal. When returning from an unfinished trip past that step we may always restore the original sheet.

Reinsert partial probes at any point using the second matching rule. All ordinary possibilities used above carry the full mask set independently of the chosen name path. Thus the argument works for arbitrary signed traces, including those ending mid-excursion.

## How a common word separates every predecessor

Suppose there is a common accepted word. From $G_{j,m}$ first use a fixed power of $P$ taking position $m$ to zero. Follow inverse $Z$ to $S_j$, descend the special side $j$ to its leaf, play the word as generator excursions without stays, then complete $Y$ to the success terminal with mask zero. Demand the indicated roles.

Every other gate state either fails to have the special descent or offers it on a different side. The top role is shared, but the next step exposes the side. Ordinary descents end at starts or sentinels. A sentinel fails, and from a start the legal excursions are forced to end final because each defined junction has its prescribed unique source under each inverse half-edge. Mirror and identity moves cannot substitute for a move to another role. Hence this trace is exclusive to $G_{j,m}$. All $kb$ predecessors are mandatory at every copy of $T$.

## Two buttons and one extra seat

Adapt the [cyclic selector](trace_distinct.md#two-total-buttons-and-two-colors). Keep $T,W$ outside the cycle so copying the target costs a single seat. Given $c$ columns and an $h$-bit code for each visible role, make $d=c+2h+3$ phases per remaining state. Button $A$ rotates forward by one phase. Button $B$ executes the column selected by the phase and retains the phase, with the exception of the $H$ arrows into $T$. Start at the first phase of the special starting leaf.

All $c$ real phases are red. Append one red phase, $h+1$ consecutive green phases, another red phase and the $h$ bits of the role code in the two colors. On these appended phases $B$ is identity. The red $T$ and green $W$ are fixed by $A$. Button $B$ sends $T$ to $W$ and $W$ to the $H$ phase of $D$. All states remain forward reachable and $A$ is a permutation.

One full rotation reads the phase and role uniquely by locating the longest green run. Only $T,W$ give constant readings. Forward distinctions within a role carry over by rotating to the chosen column each time and reading a full rotation after each move. The distinguishing tests above need no visit to $T,W$.

The row comparison still holds at the $H$ phase of the gate. Until a first visit to $T$, any signed walk from this phase stays at rotating states. Indeed the only other entrance to $W$ comes from the isolated tail $D$, itself accessible only via $W$. Erasing rotations and identity padding gives a named walk up to and including that first visit, if any. Match its roles as above and reinsert the rotations and padding, with identical phase and color at every step. At $T$ all suffixes agree. Conversely an exclusive named trace or a single gate query can demand the role after every step by reading a full rotation. The rotation is forced and returns to the same state. These tests avoid $T,W$, so a matching trace decodes to a matching named trace.

## Cost and approximation

Write $v$ for the binary reference size. In the reference the maximum $B$ indegree outside $T$ is at most $k$. Pairing, the missing half-edges, mirrors, access with identity, terminal exits and the two arrivals at gate position zero each need at most two. Top merging across sides, forgetting the sheet, gate queries and digit drops each need at most $k$. These bounds are per column and remain separate at distinct phases.

For any integer $t\ge1$, with at most $v+t-1$ seats the minimum width on this family is
$$
\begin{cases}
\max\{b,\lceil kb/t\rceil\} & \text{if the intersection is empty},\\
kb & \text{if there is a common accepted word}.
\end{cases}
$$

Every realization has at most $t$ copies of the target, since all other reference states must occur. At least $kb$ incoming arrows from gate states are distributed among these copies. Each copy needs at least $b$ distinct sources by query zero, and all $kb$ in the common-word case. The reference itself attains the latter width.

For empty intersection take $s=\min(t,k)$ copies of $T$ and one seat elsewhere. Fix each target copy under $A$ and send it by $B$ to $W$. Assign a different complete row to each copy, then distribute remaining arrivals evenly in round-robin order. Every gate state remains reachable independently of $T$, so all copies are reachable. Each receives a covering row and at $W$ the $s\le k$ predecessors all represent $T$. All other inverse covers are unchanged. This proves attainability even with a one-branch requirement on $A$.

Now take $k=2$. One additional seat already gives the unlimited optimum. For any fixed $b\ge2$, feasibility at width $b$ therefore decides intersection emptiness, proving the claimed completeness. Width one requires permutations and is [decidable in polynomial time](trace_fixed.md#what-the-player-observes).

**Approximation.** For every fixed $0<\varepsilon<1/4$, a polynomial-time algorithm returning a feasible width at most $v^{1/4-\varepsilon}$ times the unlimited optimum would imply $\mathrm P=\mathrm{PSPACE}$. The same holds with the supplied budget $v+k-1$.

Take $b=k$ and let $n\ge2$ count all source machine states, with two generators. The $k$ sides together use $O(kn)$ ordinary names, since pairing layers sum geometrically with at most logarithmically many extra singletons per side. Each name has at most $k^2$ sheet and mask variants. Probe layers have depth $O(\log n)$ and never grow in size within a role, since each retained code already uses every mask. Terminals use $O(k)$ states per role and mirrors and tails add at most a constant factor. There are $O(kn)$ columns including access, and $h=O(\log(kn))$. Thus
$$
v=O(k^4 n^2\log n).
$$
Set $k=n^r$ for a fixed integer $r$ with $4r\varepsilon>2(1/4-\varepsilon)$. This construction remains polynomial and eventually $v^{1/4-\varepsilon}<k$. Comparing the algorithm's answer to $kb$ decides emptiness for all sufficiently large inputs. The finitely many smaller inputs do not affect the implication.

## Replays and limits

Run `python -B lab/test_trace_narrow.py`. The checker refines forward observations, counts each button's incoming arrows and verifies reachability at every target count from one through $k$ on the named examples. It tests signed containment directly by following one source walk against sets of matching states. At a fixed left state a smaller matching set is a harder obligation, allowing supersets to be discarded.

Examples include a common word requiring an inverse, a triple with every pair intersecting but empty full intersection, and $(k,b)=(3,3),(3,4)$. The binary controls rebuild both buttons and both colors, then check the actual signed predecessor languages with no role labels at widths two and three. The smallest binary reference tested here has 27,437 states and its split version has 27,438.

This is a finite-state model. The result assumes hidden branch numbers, exact finite histories including observations after every move, and freedom to choose different inverse branches on different visits. It gives no geometric realization, hardware test or bound for observers who track branch identity.
