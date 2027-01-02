> The [index](../../index/theorems.md) gives the current status of each statement.

**Status: PROVED UNDER HYPOTHESES.** The hypotheses are ideal translation guides and the no-jam rule (NJ) in section 2. The abstract puzzle that the mechanism matches is not the usual command puzzle but a corrected one, P\*, which charges for and reports partial strokes. The usual contract is refuted in general (Theorem 3). Hiding the followers of `lane_plate.md` fails (Theorem 4).

# Winning strategies that survive inside an opaque box

## 1. The right abstract puzzle

**Data.** A finite set Q of n hidden states; a reading r: Q→O; commands a=1..k, each a partial injection f_a of Q with its inverse also available; a rational price w_a>0; an initial set I⊆Q; a goal set Γ⊆Q. For each a choose rational *stop depths* t_a(q)∈[0,w_a] for q outside dom f_a, and t'_a(q)∈[0,w_a] for q outside im f_a. These say how far a blocked stroke goes before it is felt.

Inverses cannot be dropped: any handle path can be retraced.

**The puzzle P\*.** For each a let E_a be the disjoint union of dom f_a ("through" strands), Q∖dom f_a ("left dead ends") and Q∖im f_a ("right dead ends"). A through strand q has left end q and right end f_a(q). A left dead end q has only the left end q. A right dead end q has only the right end q. So each q is the left end of exactly one strand that has a left end, and the right end of exactly one strand that has a right end.

Let 0=τ_0<...<τ_m=w_a list 0, w_a, all t_a(q) and all w_a−t'_a(q). The visible handle moves on a graph. It has one vertex σ, and for each a a chain

    σ — g_0^- | g_0^+ === g_1^- | g_1^+ === ... === g_m^- | g_m^+ — σ .

An edge === from g_{j-1}^+ to g_j^- costs τ_j−τ_{j-1}. All other edges cost 0. The hidden label is a q∈Q at σ and a strand of E_a on chain a, translated at either end by the left-end and right-end rules. An attempt to cross a bar "|" in gap j is blocked exactly when

* it goes rightwards and the strand is a left dead end q with t_a(q)=τ_j, or
* it goes leftwards and the strand is a right dead end q with w_a−t'_a(q)=τ_j.

A blocked attempt changes nothing, costs 0 and is reported. The player always sees the handle vertex and sees r(q) whenever the handle is at σ. The keeper picks q∈I. The player may stop at σ and declare. The declaration wins when q∈Γ. A strategy *guarantees C* if for every q∈I it stops after finitely many moves, wins, and has paid at most C.

**What P\* says in command language.** Pushing ±a costs w if it succeeds. If q is not allowed, the push blocks at depth t(q), and returning makes 2t(q) in all. The player may also withdraw from any depth τ for 2τ, having learned whether t(q)≤τ, with the state unchanged.

## 2. Physical rules

The player holds one exposed handle, whose displacement is c. The other moving bodies are inside an opaque housing. Some have marks visible through a window but none can be touched. All bodies are rigid, and only interior overlap is forbidden.

*Play.* In each round the player requests a polygonal handle path from the current c, with any stopping rule depending on what has been visible so far. Nature supplies a legal joint motion whose handle component follows the request, pausing if necessary. Nature also chooses everything the hidden bodies do. The strategy must win against every choice of nature, in finitely many rounds.

**(NJ)** The handle stops short of the request only if no legal joint motion from the current pose carries it further along the request.

NJ excludes friction wedging. It is a real hypothesis. In the mechanism below the hidden correction it relies on is at most 4ε per slider, with ε as small as desired, because every slider is positively driven (section 4, fact 4).

*Cost* is the variation of a clipped handle coordinate, as in `lane_plate.md`. Travel in specified dead zones is free.

**Theorem 1.** For all data above there is a polyhedral mechanism with one connected housing and at most 6n+|O|+1 moving connected bodies (independent of k), each on ideal translation guides, such that for every real C the following are equivalent:

1. some strategy guarantees C in P\*;
2. some strategy seeing only the handle and the |O| display marks guarantees metered travel C in the mechanism, under NJ and against every behaviour of the hidden bodies.

**Corollary 2.**

* **(a) Feeling is free.** If all stop depths are 0, both are equivalent to guaranteeing C in the ordinary command puzzle in which the reading r(q) is replaced by r(q) *together with the full list of signed commands allowed at q*.
* **(b) Feeling is as dear as it can be.** If all stop depths equal w_a, both are equivalent to guaranteeing C in the ordinary puzzle in which a success costs w_a and a blocked attempt is reported, leaves q fixed and costs 2w_a.

## 3. The mechanism

### Handle and sliders

Fix a rational ε≤1/16 and a groove half-width ε_g≤ε/2. The **plate** is the handle. It translates in the plane, and a groove in the housing confines c to C, the ε_g-thickening (sup norm) of this graph G:

* a spine on x=0;
* for each a an *active rung* and a *return rung*, parallel to the x axis from x=0 to x=L;
* a connector on x=L joining the two rungs of a.

Rungs are 10 apart. The seat is the spine point (0,0).

The other movers are sliders with one vertical coordinate in [−2,2].

* X_i and X̄_i (i∈Q) slide **on the plate**, so they are carried by it.
* Y_e and Ȳ_e (e in a slot set of size max_a|E_a| ≤ 2n) slide on the housing. Each E_a is injected into the slots.
* D_o (o∈O) slide on the housing and carry the visible marks.

Canonical signs: for label q, X_i is + iff i=q; for label e, Y_e is + iff e is the current strand; D_o is + iff o is the current reading. Barred sliders have the opposite sign.

### Why c may appear in every contact

The relative displacement is (c, x) for X_i against the housing, (c,−y) for Y_e against the plate, (c,−d) for D_o against the plate, (c, x−y) for X_i against Y_e, and (c, x−d) for X_i against D_o. So each of these contacts can impose a condition on its scalar **that depends on the handle position c**. This is the purpose of letting X ride on the plate. It allows one pair of registers to serve all commands.

### Conditions along an active rung

Let s be the x coordinate. The *left section* is 0≤s≤12. Next comes the chain: gaps of length 2, with gap j's *stop line* in its middle, separated by metered corridors of length τ_j−τ_{j-1}. Then comes the *right section*, the mirror image of the left one with "left end" replaced by "right end". Then comes a hold pad up to L. Write [u]=min(1,max(0,u)). In the left section:

| Condition | Where |
|---|---|
| \|x\| ≤ 1−[s−9½] for all X, X̄ | everywhere |
| wall: x is not in the middle gap \|x\|<1 | s≤9 |
| \|y\| ≤ [s−6] for all Y, Ȳ | everywhere |
| wall on Y, Ȳ | s≥8, and through the whole chain |
| tie \|x_i−y_e\| ≤ ω and \|x̄_i−ȳ_e\| ≤ ω, for i the left end of e, with ω=max(1−[s−6],[s−9½]) | 5½≤s≤11 |
| drive y_e ≤ −[s−6], ȳ_e ≥ [s−6] if slot e has no left end for a | everywhere |
| \|d\| ≤ 1−[s−3] | everywhere |
| wall on D | s≤2 |
| one-sided ties x_i−d_o ≤ [s−3] if r(i)=o, and d_o−x̄_i ≤ [s−3] if r(i)≠o | 1≤s≤5 |

In the chain |y|≤1 with the wall on, x=0 and d=0. A left dead end e has y_e≤−1 and ȳ_e≥1 to the right of its stop line. A right dead end has the same to the left of its stop line. On the spine, return rungs, connectors and pads, X, X̄ and D are held at ±1 by walls and bounds, and Y, Ȳ are held at 0.

**Tolerance.** The shapes below enforce these conditions with upper bounds relaxed by some amount in [ε,2ε], and with walls excluding at least |v|≤1−2ε and at most |v|<1−ε. The *canonical* values are ±1 times the bound function in the table. For example y=±[s−6] while Y fills.

### Solids

**Field.** Let Q' be a convex polytope of relative displacements and e≠0 a vector. Let B exceed every displacement in play. Give the second body the convex solid Q'/2+[0,10B]e and the first body its negative. They overlap exactly at displacements in Q'+[0,20B]e, up to boundary, as in the last construction of `exact_rods.md`.

*Upper and lower bounds.* Over each rectangle of handle positions on which the bound α is affine, use Q'={α+ε≤v≤α+ε+1} over that rectangle widened across the groove, and e=(0,0,1). Lower bounds use e=(0,0,−1). Two such pieces meeting on a line would leave a crack of zero width, legal when touching is allowed. Add a piece over the η-strip around the line with constant floor equal to the largest adjacent bound plus ε, with η<ε/4. Slopes are at most 1, so what remains exceeds the larger bound by at most ε. At a stop line the cliff face stays exactly on the line.

*Walls on a rung.* Take the prism over the hold interval and the groove width with −1+ε≤v≤1−ε+(y−y_a−ε_g), and e=(0,1,1). Inside this groove a swept point has v≤1−ε+(y−y_a−ε_g)≤1−ε. At other rungs it has v≥−1+10−2ε_g>5, beyond every slider value and difference. So it blocks only what is intended, and it excludes |v|≤1−2ε since 2ε_g≤ε.

*Walls on the spine and connectors.* Use {|v|≤1−ε} over the spine together with the first unit of each rung, swept by e=(−1,0,0). On the right use the mirror image with e=(1,0,0). The swept sets meet C only in the hold zone. Rung walls start at s=½, so walls overlap and leave no seam.

*Groove.* The complement of C in a large rectangle is covered by overlapping rectangles. Each bounded hole is itself a rectangle. Use one field each.

**Wiring.** Each body must join its rods in different fields. Draw disjoint trees in R^3, one per body (housing included), except that the two trees sharing a field approach its point from opposite sides. This exists by general position. Magnify it until distinct wires are farther apart than all translations plus thickness, put the fields at their points and thicken the wires. Each pair then meets only in its own fields. Add guide sleeves the same way, a post on the plate through a slot covered by a skirt, and posts carrying the D marks to a window.

## 4. Proof of Theorem 1

Fix c∈C. For a label λ write F(c,λ) for the slider positions that are legal at c and have the canonical signs of λ at every walled slider.

**Fact 1. Canonical positions are legal, unless c is strictly beyond the stop line of the dead end λ.** Single bounds and walls are immediate. For ties while Y fills, x=±1 and y=±[s−6] with the same sign, so |x−y|=1−[s−6]. While X empties, |x−y|=[s−9½]. For displays write d=±(1−ω). If r(i)=o and x_i=1 then x_i−d_o=ω, and if x_i=−1 the left side is ≤0. If r(i)≠o and x̄_i=−1 then i=q, so d_o=−(1−ω) and d_o−x̄_i=ω, while x̄_i=1 gives ≤0. No canonical value depends on the transverse position in the groove.

**Fact 2. F(c,λ) is convex.** Once the side of each wall is fixed, every condition at fixed c is an interval for one slider or for one difference. So every pose in F(c,λ) moves straight to the canonical pose **with the handle still**.

**Fact 3. Labels are determined.** Along any legal motion from a seat with label q the signs at walled sliders are always those of the label carried by the strand rules. A walled slider cannot change side. X is walled up to s=9, Y from s=8, and at s∈[8,9] the tie has ω=0, so |x_i−y_e|≤2ε. Since |x_i|≥1−2ε, y_e has the sign of x_i. Slots with no left end are driven to −. Hence entering the Y wall gives exactly the strand with left end q. In the reverse direction X enters its wall at s=9 with ω=0 and the Y wall on. Every i∈Q is the left end of exactly one strand, so all signs of X are determined. They are canonical, because the + strand has a left end: a right dead end is blocked at its stop line, which lies in the chain. D enters its wall at s=2 with ω=0. If r(q)=o then d_o≥x_q−2ε>0. If r(q)≠o then d_o≤x̄_q+2ε<0. The right section is the mirror image. Elsewhere walls are constant.

**Fact 4. Everything is driven.** In every reachable pose each slider is within 4ε of its canonical value. While filling, |y|≤[s−6]+2ε and |x−y|≤1−[s−6]+2ε with |x|≥1−2ε give this. Emptying and displays are the same calculation. In the other zones the error is at most 2ε.

**Lifting lemma.** From any reachable pose with label λ, a requested handle path in C is carried out in full unless it crosses the stop line of a dead end λ. In that case the handle stops exactly on the line. *Proof.* If the line is not crossed, move the sliders to canonical position with the handle still (fact 2), then follow canonical values (fact 1). So a legal continuation always exists and NJ forbids stopping. Beyond the line the conditions y_λ≤−1+2ε and the wall sign + conflict, so no legal pose exists there. On the line itself the canonical pose is legal. The line is the same for every dead end with that depth, so nothing else is revealed. ∎

*Meter.* For each corridor take s clipped to the corridor, and add the variations over all corridors of all active rungs.

**From P\* to the mechanism.** Translate each P\* move to the obvious path. Crossing a corridor costs its length. All other moves, including every blocked one, lie in dead zones and cost 0. By facts 3 and 4 the sign of D at the seat shows r(q), and by the lifting lemma blocks occur exactly when P\* says, whatever nature does. The same strategy therefore wins at the same cost.

**From the mechanism to P\*.** Let Φ guarantee C physically. It does so in particular against *canonical nature*, which starts at canonical poses and keeps every slider canonical. Against it the visible record is a function of the handle path, of the blocks, and of r(label) while the handle is outside the chains. Run Φ inside P\*. Keep the P\* handle at the last vertex region met by c. The regions are the two halves of each gap, and everything outside the chains for σ. Cross a bar when c first moves strictly past a stop line, and cross a corridor when c reaches its other end. Requests are polygonal and rounds finite, so there are finitely many such events. When Φ requests passage over a stop line, attempt the bar; the answer is the same. At σ the P\* player sees at least as much as Φ does, and ignores the excess. Thus each choice uses only P\* observations. Every charged corridor corresponds to a separate time interval in which the clipped coordinate varied by at least its length, so the P\* cost is at most the metered travel, hence at most C. Φ declares at the seat, where labels agree. ∎

**Proof of Corollary 2.** (a) From σ the player can enter either end of every chain, try the first bar and come back, all for 0. This reveals the whole signed menu and no more. After a passed bar the only charged edge is the single corridor, and no later bar blocks that strand. So crossing it is executing the command. Turning back from its far side is executing and undoing with the intermediate reading ignored.
(b) The only bar that can block a stroke is after the full corridor. A blocked stroke must return, for 2w. An unblocked stroke can go on free to σ. Withdrawing instead costs 2w and is matched by executing and undoing, which gives at least as much information. ∎

## 5. What no such device can do

Call a mechanism *label-deterministic* if, under NJ, the seat label, the handle path and nothing else determine where the handle stops and which label results. Our mechanism is. The cost is any handle length that is additive and equal under reversal.

**Theorem 3.** In any label-deterministic mechanism:

1. **Ordered clues.** What one push along a fixed path reveals by feel alone is an *ordered* partition of the labels, by stopping time. Conversely every finite ordered partition, with arbitrary rational depths, chosen independently for each signed command, is realized by Theorem 1. At zero metered cost an arbitrary unordered partition is realized by the display r.
2. **Withdrawal law.** If a push stops label q after travel u while label q' goes further, the player can tell q from q' and have either one back at the seat, unchanged, for at most 2u+δ for every δ>0. For q the cost is at most 2u.
3. **Silent failure.** Suppose one closed handle path works without blocking from every label in Q and returns to labels in Q. Then it permutes Q. So "do f if allowed, otherwise silently do nothing" is realizable only if f extended by the identity is a permutation. In that case Theorem 1 realizes it.

*Proof.* (1) Stopping times are numbers. (2) Push just past the stopping point and retrace. Retracing is legal by reversing the motion, and its final label is the original one by determinism. (3) Let g be the induced map. If g(q)=g(q') then reversing the path from that common label can end at q and at q', so q=q'. Q is finite. ∎

**Consequence: the usual contract is not realizable in general.** Consider the contract "success costs w, a blocked attempt is reported and costs β, no other option" with β<2w. A mechanism necessarily adds the option of learning that a command *is* allowed for about β without doing it. This can change the value.

*Example.* States 0..4, constant reading, start set {0,1}, goal {3,4}, commands a: 0→2, b: 0→3, c: 1→4, unit prices. Blocking costs ½ on a and 2 on b and c. Under the bounce-only contract the value is 3. Trying b costs 1, or 2+1 if it bounces. Trying a costs ½+1 if it bounces, but 3 if it succeeds, since it must then be undone. In P\*, hence in the mechanism, the value is 3/2: push a to depth ¼ and come back, then play b or c. The commands act on different states, yet no realization restores the value 3 without changing the prices. By Corollary 2(b), β=2w is realized exactly.

**Theorem 4 (hiding the followers of the lane plate fails).** In `lane_plate.md` let the player hold only the plate and hide one follower with n≥2 readings. Let command a be a permutation.

1. NJ would need corrections of size 2, not O(δ). With the plate at (0,2aS), the hidden offset p=2 is legal on the spine. If the follower does not move of its own accord, the plate cannot enter the lane at that y, although a legal joint motion exists.
2. Even granting NJ, the mechanism leaks the hidden reading without any display. For 1≤m<n push along y=2aS+u with u=4(n−m)−1. On the strand of reading i the follower is at p=u+4i(x−2)/(4n) up to 2δ on the first ramp, and its guide ends at 4n+1. So the push survives the first ramp exactly when 4i+u≤4n+1, that is, when i≤m (the margins are 2 on both sides). A blocked push leaves the reading unchanged on return. Hence ⌈log₂ n⌉ such probes, each with at most 2(4n+2) of horizontal travel, identify i.

*Proof.* The track requires y−p to be within δ of 2aS−4i(x−2)/(4n) near x, and that profile has slope at most 1. The rest is arithmetic: 4i+u≤4n+1 iff 4i≤4m+2. For i>m the excess is at least 2, and for i≤m the room is at least 2, both above 2δ. Probes that survive also return by the same path to the same reading. ∎

So `free_plate.md` and `lane_plate.md` are correct for visible followers the player can manipulate, which is what they state, but they do not carry over to hidden ones. The repairs used here are a narrow groove for the handle, a constant transverse response, and no free slider on the spine.

## 6. Machine checks

* `python3 B3_check_rung.py 10` tests the inequality model of section 3 in exact rational arithmetic with ε=1/16 and the largest slack. It covers all partial injections on n≤2 states with constant or injective readings, w=2, and uniform stop depths 0, 1, 2 on each side (162 designs), then 10 random designs with n=3 and 8 with n=4 with mixed depths. From every seat label at both ends, and after every possible turn back, exactly one sign pattern continues, the far label is right, and dead ends stop at their lines.
* `python3 B3_check_mutants.py` confirms that the checker rejects three broken designs (no X–Y tie, no display tie, no stop cliffs) and checks the thresholds of Theorem 4 for n≤6.
* `python3 B3_check_games.py 400` solves P\* by exact belief iteration. On 400 random puzzles (n≤5, at most 3 commands) the value with t=0 equals the directly coded menu puzzle, and with t=w the directly coded puzzle with blocked cost 2w. The example gives 3/2 against 3. None of the 400 random puzzles showed a strict gap at t=w/2, so the gap is real but not common in that sample.

Not machine checked: solids, seams, wiring, the lifting lemma, the strategy translation. No Lean. No prototype.

## 7. Weak points and what remains

* **Weakest step: NJ.** It is a hypothesis about force transmission. Fact 4 makes the needed hidden correction at most 4ε, but friction, wedging and the blunt edge where a wall begins are not analysed. Chamfers would help; this is not proved.
* **Guides are ideal.** X sliders ride on the plate through an exact sleeve. Replacing guides by loose parts that may rotate, as `free_plate.md` does for its own design, is open here. Stop positions would then vary with hidden slack, and the exact "same stop line for all labels" would need a new argument.
* The cost is clipped travel. Raw travel is not handled, since return rungs and dead zones have length.
* Solids are described, not generated. Field counts and sizes are not optimized.
* Loops of handle motion, rotation as a clue, sound, force level and timing are outside the observation model.

## 8. Sources

* `exact_rods.md`: the formula for the overlap set of two opposite convex rods. Its exact track theorem is not used, because some conditions here are filled regions.
* `lane_plate.md`: rung layout, clipped meter, and the object of Theorem 4. `free_plate.md`: the remark that followers are manipulated independently.
* `hidden_state.md`: belief recursion. `hidden_control.md` excludes contact feedback, which is the subject here. `attempt_transfer.md` and `branch_back.md` motivated reporting partial attempts and return options, but no step relies on them.
* `families.csv` was searched for hidden, strategy, belief, observation; no entry states this result.
* Registers that copy a sign and then erase the source against the copy are in the spirit of known reversible mechanical logic, e.g. [Merkle et al.](https://arxiv.org/abs/1801.03534) (sections 2 to 4 read: clocked logic that relies on a prescribed input order, with no statement about hidden state or exact position spaces). A brief web search found no theorem preserving guaranteed strategies with hidden state in rigid mechanisms. That is not a priority claim.
