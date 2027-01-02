# Which marks let a referee score every play?

A referee can score [Counterweight](../puzzles/overlays.md) without seeing the board, station names or direction of travel. On the ten-station pair, circle just **four rows** in the legend. At each completed crossing announce its ordinary label and whether its row is circled. Even a deliberate wrong turn that gives the right total price must be rejected.

The same four marks work across an unbounded family. Allow the two rings to exchange which side carries a triangle and the minimum rises to **five**. Let the reader recognize direction on marked ring rows and four suffice again. These are counts of marked sites on one binary channel. The scorer also needs memory. See the [runnable examples and all minimum layouts](sensor_lab.md) for the eight- and ten-station cases.

## The observation contract

Use a finite directed multigraph with allowed starts and a set of states where stopping is permitted. A hidden sheet is part of the state. To require one scorer across sheets, take their disjoint union and include all their starts. Changing sheets during a play requires its own transitions. A known sheet can instead be announced at the start.

Each transition carries a public label, a private event and a site. The same physical site may occur on many transitions. A fixed assignment $f$ gives each site a report. For binary ink a marked site reports 1, the others 0. A special blank site always reports 0. Every transition emits exactly one pair of public label and report, even when the bit is zero. Include any publicly known commands in the label.

Run a deterministic finite automaton on the private events. Its verdict matters when the player stops. Give it a transition for every event, including rule violations. Keep physically possible losing plays. For forced stopping on first arrival, remove outgoing transitions at those terminals. A stop is known to the referee. A possible continuation does not count as a second verdict. The model covers finite records with no lost, inserted or silent steps.

### Test an assignment

Take the product of world and mission. Start a breadth-first search from **all pairs of initial product states**. Advance both copies by one transition with identical public label and report. Keep the two edge IDs at each discovery. Fail at any pair where both may stop and the verdicts differ. Include the initial pairs in this test.

**Criterion.** A passive scorer exists exactly when this search exhausts the pairs without failure. A failed search produces two shortest conflicting plays sharing a record. Indeed each search path unpacks to two such equally observed histories, and conversely every equally observed pair can be advanced in lockstep. A conflict defeats any scorer. Without one, a finite scorer can retain the subset of product states consistent with the record. At the stop accept if that subset contains a winning terminal. Every other possible terminal then agrees. Impossible records are unconstrained.

The [machine-checked bounds](sensors_lean.md) are $N(N+1)/2-1$ crossings for $N$ reachable product states and $h(h+1)/2$ with forced stopping and $h$ nonterminal states. A shortest witness never needs to repeat an unordered pair, since the two suffixes can trade places. Do keep diagonal pairs. Two physically different transitions may start at the same state.

### Synthesize an assignment

On the product synchronized by **public labels alone**, take a path ending in a disagreement. Write its aligned site pairs as $(a_i,b_i)$. Every valid marking must satisfy

$$
\bigvee_i (f(a_i)\ne f(b_i)).
$$

In binary this is a disjunction of exclusive ORs. A zero-length disagreement gives the empty, impossible clause. All these clauses together are sufficient by the criterion. There are two useful finite procedures.

* **Search by price.** Find a cheapest assignment satisfying the clauses collected so far. Run the paired test. If it fails, add the clause from the witness and repeat. Each failure excludes at least the tested assignment. A passing candidate is optimal because every globally valid assignment survived every clause. Exhaustion proves infeasibility. The [executable solver](../../lab/sensors.py) minimizes the number of marks. The same argument works with weighted sites and fabrication constraints if the price search remains exact.
* **Compile once for many sensor alphabets.** Start with every site, including blank, in its own block. Along a paired path merge the blocks of the two sites compared at each step. The resulting partition describes exactly how the path can remain ambiguous. The assignment must be constant on each block. At the same paired state keep only the finest incomparable partitions seen so far. A finer partition requires fewer equalities and therefore covers every ambiguity of a coarser one. Appending any fixed suffix preserves refinement. Propagate new survivors until no change. The set of partitions is finite, though it can be large.

Collect the surviving partitions at disagreements and again discard coarser ones. A marking fails exactly when some retained partition refines its partition into equal-report classes. This gives a **canonical test for transferring a sensor design problem**. With the same sites and arbitrary finite report alphabets, two specifications admit exactly the same assignments iff these final antichains coincide. Indeed the forbidden partitions form an upward closed set under merging, uniquely determined by its finest members. Each partition is realizable by a distinct report per block, reserving zero for the block containing blank. With only $k$ reports, compare the upward closures restricted to at most $k$ blocks. The unrestricted antichains can then differ. Equal admissible markings still allow different scoring programs.

For example, give a referee three public questions comparing A with B, B with C, and A with C. Each question secretly taps just one of its two sites, and the referee must infer which. Every binary assignment fails, exactly as if one question compared A with itself. Three colors solve the first game. The second has an unavoidable ambiguity with any number of colors.

## A seven-card puzzle

Number seven wells 0 through 6 in a circle. Put a token in each well you choose to mark. The keeper announces a card number $i$, secretly chooses the left or right route on that card, and reads its two wells in order. Report only occupied or empty twice. The referee knows the layout, card and routes. **Place the tokens so the referee can always tell which route was chosen.** A screen or a second person can hide the selections. Add indices modulo seven.

| Deck | Left route | Right route |
|---|---|---|
| Original | $i, i+1$ | $i+1, i+3$ |
| Rewired | $i, i$ | $i+1, i+2$ |

**First round.** Use original cards 1 through 6. Wells 2 and 4 are blocked empty. Spend at most three tokens. There is one solution. Then allow every well and any number of tokens, restore card 0 and try again. Finally play all seven rewired cards.

**Solution.** The original card fails exactly when $\{i,i+1,i+3\}$ is monochromatic. The seven triples form the Fano plane. Each unordered pair occurs once since the three cyclic differences are 1, 2 and 3. A mixed triple uses two unlike pairs. Seven mixed triples would need 14, while a split into $x$ occupied and $7-x$ empty gives at most $x(7-x)\le12$. So the full original deck is impossible.

Six mixed triples use all 12 unlike pairs. With three tokens the missing triple $\{0,1,3\}$ must be all occupied or all empty. If empty, only two unblocked wells remain outside it. Thus occupy **0, 1 and 3**. Every other triple intersects it in one well. For the rewired deck each consecutive triple must be mixed. **0, 2 and 4** work. Two tokens cover at most six triples.

**One movable token changes the answer.** Play all original cards with 0, 1 and 3 occupied for the first tap, then remove the token at 3 before the second tap, resetting each round. First readings agree only on cards 0, 4 and 5. Their second comparisons are respectively $(1,3),(5,0),(6,1)$, each separated by the new arrangement. The change is scheduled independently of the first reading. Zero changes failed above. An in-memory enumeration of the 128 fixed masks gave 0 solutions on the original and 28 on the rewired deck. Among all $128^2$ ordered mask pairs for the original, 2,184 worked, including 98 changing just one well.

### Why a graph of pair conflicts can lie

The two decks have identical lists of comparisons **at each tap**, once card identity is dropped. First taps compare $(i,i+1)$ in both. Second taps compare $(i+1,i+3)$ or $(i,i+2)$, the same list after reindexing. Even these ordered, time-specific counts lose which comparisons belong to one witness. Feasibility changes.

For one winning route AB versus one losing route CD, either A differs from C **or** B differs from D. Enforcing both costs two marks where one suffices. Ignoring both because neither is individually necessary would allow zero. Adding marks can also break a working reader. Marking A alone succeeds and marking A and C fails. When only one comparison per witness can matter, ordinary [graph coloring](sensor_bounds.md#a-cover-with-two-openings) applies.

**Complexity.** Existence of any static binary marking is NP-complete even for acyclic card worlds with only two private taps after public selection. Membership follows from paired search. Reduce [Schaefer's not-all-equal problem, NP2](https://www.khoury.northeastern.edu/home/lieber/courses/csg260/f06/materials/papers/max-sat/p216-schaefer.pdf) on sets of size at most three. Use a well per element. For each triple $a,b,c$ make a public card with left taps $a,b$ and right taps $b,c$. It is readable exactly when the triple is mixed. Repeat an element for a pair. A singleton or empty set gives an impossible card with identical taps. Give the first tap a private left or right event and remember one bit of verdict. A constant-size mission suffices. This reduction uses shared physical sites across cards. It has no general hardness implication for a particular printable geometry.

## Counterweight with almost no ink

Use the [ordered Ring Census sheets](../puzzles/rings.md). Split $n$ stations into two odd cycles of lengths $p,q\ge3$ with $p+q=n$. The left cycle uses stations 1 through $p$, the right uses $p+1$ through $n$. Ring row $i$ joins station $i$ to its increasing successor, wrapping within its cycle. These are **ring ordinals**. Add $n+2$ for physical row numbers. A spoke is marked in both directions throughout.

The [direct mission](../puzzles/overlays.md) goes from Start through the gate to Hub and ends through the exit. Each excursion uses a spoke, one full directed lap and the same spoke back. Earn from station 1 toward 2, spend from station $n$ toward $n-1$. Add or subtract one per ring move, staying within the scale. Start and finish at zero after positive play. Success needs both roles. All sheets are solvable at capacity $n-1$.

| Allowed ordered splits | Minimum marked sites | Marked spokes | Marked ring rows or directions |
|---|---:|---|---|
| Any nonempty collection with $q\ge5$ | 4 | $1,n$ | $1,n-2$ |
| All odd splits including either triangle | 5 | $1,n$ | $1,2,n-1$ |
| All odd splits with directional ring marks | 4 | $1,n$ | $1\to2$, $(n-1)\to(n-2)$ |

**How to score.** Require the public gate, excursions and exit in order. Require both spoke bits of every excursion to be 1. Try each permitted split as the one fixed sheet for the entire record. For a proposed sheet require lengths $p$ for earns and $q$ for spends. Enforce the balance rule. Accept if any proposed sheet passes. In the four-mark layouts the only lit ring step is **first** for earn or **second** for spend. In the five-mark layout earn lights the first **two** steps, spend only the first. All other ring steps must be dark.

**Why the roles are forced.** The spokes ensure a return to the same anchor. For four marks a lit first step forces left. A dark first step on the left moves away from the marked edge and cannot reach a lit second step. For five marks the left lit first step reaches station 2, whose two incident ring edges are marked, forcing another light. On the right two lit steps would bounce back along the sole marked edge. The remaining dark steps would have to form an odd closed walk in a path, which is impossible.

**Why the sheet is forced.** An odd closed walk on a cycle of odd length $d$ takes at least $d$ steps. Its signed displacement is an odd multiple of $d$. Equality forces a single lap in one direction. Both roles occur, so both proposed lengths are at least the respective actual lengths. Their sums equal $n$, forcing both equalities. The reverse lap has a different light pattern in each case. The exception for undirected four marks would be a right triangle, where both directions give 010. A directional mark makes the reverse 000. This proof of sufficiency works at any common capacity, even if many schedules win.

### Lower bounds

Every solvable sheet needs at least two marks per ring including its spokes. With no ring mark, reverse a successful lap. With just one marked ring edge and all spokes dark, an undirected edge permits a reverse lap starting at a shifted station so the single light occurs at the required step. For a directed edge unused by the lap, rotate the starting point. If used, change an unlit end step. For a last step change its destination to the other neighbor. If the last step is lit, change the origin of the first step instead. The sole lit edge used elsewhere has a different source or respectively a different target. Return via the appropriate dark spoke. In every case splice the substitute Hub-to-Hub walk into a success. Its record is unchanged and its verdict is wrong.

Suppose four undirected marks cover both extreme sheets $[3,n-3]$ and $[n-3,3]$. Each ring has exactly two marks. Two edge marks with no spoke mark admit a reflection exchanging those edges. Reflect the whole lap, including its spokes, for a counterfeit. Thus each ring has one marked edge and one marked spoke.

On either triangle the marked edge must touch the anchor, or reversing the lap preserves the middle light. The marked spoke must touch an endpoint of this edge, or reflection swapping those endpoints preserves the entire marking. Hence the **right** triangle puts its marked edge at ordinal $n-1$ or $n$. That same row remains the sole marked right edge on the sheet with the **left** triangle. A genuine right spend there lights only its first or last step.

The left triangle can copy either pattern. Choose the endpoint of its marked edge whose spoke has the required bit. One endpoint has each bit. Go around with the light first or last as needed. Pad to length $n-3$ with dark two-step returns at that endpoint, after a first light or before a last light. This counterfeit defeats even a scorer told the sheet. The argument includes $n=6$, where the two extremes coincide. For fixed undirected endpoint sites the same lower bound holds because all four sites would have to exist on both sheets. The constructions use edges common to every permitted sheet.

### Tests and a decoder trap

On $[5,5]$ and $[3,7]$ mark physical rows **3, 12, 13, 20**. These are the two anchor spokes and edges AB and HI. On $[3,5]$ and $[5,3]$ try the five-mark version, then change to the two directional arrows. Compare against [the executable examples](../../lab/test_sensors.py).

An independent in-memory check took each actual sheet and each proposed sheet at every even $n$ through 100. Start with one path at each anchor. For each required bit advance counts along every matching ring edge, saturating at two. Sum counts back at the anchors. Multiply the respective earn and spend counts. The product was 1 exactly for equal sheets and 0 otherwise in all 35,720 four-mark comparisons and all 38,024 comparisons apiece for five marks and directional marks. This tests the lap argument. The paired test also covers arbitrary failed plays.

The [older directed reader](../puzzles/overlays.md#why-use-three-exceptions) with one complemented column admits a 38-crossing cheat under its local decoder on $[3,7]$. **The observations themselves suffice** for the pair $[m,m]$ and $[m-2,m+2]$ at every odd $m\ge5$. Require consistent lengths from one sheet as above. Left earns read all ones. Only the left can produce this, since a right lap attempting all ones immediately bounces between the last two stations. A proposed spend reads one then zeros. On the true left ring a false spend of length $d$ has signed displacement $2-d$. At the correct sheet's spend length this is neither zero nor divisible by the left length. On the unequal sheet a proposed equal-sheet spend of length $m$ can indeed be faked, but its matching earn of length $m$ cannot close on the $(m-2)$-cycle. In the opposite substitution the proposed earn is too short. On the true right ring the prescribed length and first light force the intended direction. This also passed all 92 ordered sheet comparisons through $n=100$. Failure of one scoring rule is weaker evidence than an opposing pair of plays.

## Scope and precedents

[Rahmani, Shell and O’Kane](https://jokane.net/pubs/RahSheOKa21.pdf) already model regular itineraries on world multigraphs, test deviations and optimize sensor choice with distinct sensor event sets. [Cassez, Tripakis and Altisen](https://lsv.ens-paris-saclay.fr/Projects/anr-dots/PUBLIS/CTA-acsd07.pdf) study static masks and dynamic observers for fault diagnosis. [Saberifar and colleagues](https://cse-robotics.engr.tamu.edu/dshell/papers/rss2016set.pdf) study which observation maps preserve filter behavior. The focus here is a fixed shared marking on repeated sites, an explicit stop verdict and minimum marked material. No historical priority is assumed.

For a tabletop trial have a keeper read from the circled legend behind a screen. Log the actual directed route separately and compare verdicts, including deliberate reversals and the triangle substitution. Printed notches alone do not implement directional sensing. A referee who sees a station or hears travel time has another channel. The proofs assume accurate crossings and trusted reports. They do not certify tolerances, secrecy or play quality. [Memory and alphabet bounds](sensor_bounds.md) and [movable contacts](../travel/adaptive_reader.md) change separate parts of the observation contract.
