> A second written check of the proof, not in Lean. The [index](../../index/theorems.md) gives the current status.

# Referee report R8 on [hidden_parts](hidden_parts.md)

**Verdict: SOUND AFTER REPAIR.** Theorem 1 is correct as a statement about guaranteed cost, given ideal guides and the no-jam rule (NJ). I tried to break it on small cases, found no counterexample, and re-proved both directions. But one solid is wrong as drawn, NJ is a much stronger assumption than section 2 says, and one claim in section 5 is false for a range of prices. Full repairs are in section 4. Two of them together allow NJ to be replaced by a weaker, frictionless rule.

The three findings that matter:

1. **The walls are missing along one edge of the groove.** With the handle touching the lower groove edge, every hidden slider on a rung may legally change sign. Fact 3 and "our mechanism is label-deterministic" fail there. Repair R1 is one line.
2. **The drawn shapes jam without any friction.** NJ is described as excluding friction wedging. In fact the handle can meet vertical faces that no contact force clears, at about ten places per stroke. One of them is a *false "blocked" report at a genuine stop line*. Section 7 of the note admits that blunt edges are not analysed. Repair R2 changes the shapes and proves that NJ is then not needed.
3. **The usual contract is realizable more often than claimed.** The note says it fails whenever the bounce price β is below 2w. It is realizable exactly when w ≤ β ≤ 2w. The case β = w, one unit per attempt whether or not it succeeds, is realizable. Repair R3.

## 1. The theorem in my words, and how I attacked it

P\* is a game on a graph with one hub and one chain per command. A hidden label sits in the chain and stops the handle at known places. The machine is a plate moved by the player. It carries 2n hidden sliders, with up to 4n more and |O| display sliders on the housing. The claim is that the least cost a player can be *sure* of is the same in both games.

I attacked the statement before reading the proof closely.

* **Closed form.** For one command 0→1, start {0,1}, goal {1} and a constant reading, the value must be min(max(w,2t), w+2t′). P\* gives this on 25 depth pairs, and the physical model gives it at the pair I tried.
* **My own model of the machine, with no labels assumed.** A hidden state is any feasible sign pattern of whatever sliders are walled at that place, and every pattern is tried. On 752 rungs (n ≤ 3, including spare slots, shared stop lines, loosest tolerances) the reachable patterns follow the strand rules and the stops are where P\* puts them.
* **The game on a fine handle grid** (pitch 1/4, refined to 1/16), with turn-backs inside corridors allowed. The value equals P\* in 896 games on the drawn shapes and 896 on the repaired ones. In each set 262 values are finite and positive. I used two views of the displays, the sharpest and the vaguest the tolerance allows. Both give P\*.
* **Flood fill of joint poses**, handle and sliders together, with no convexity argument. It reached up to 2.3 million poses per start. Each label is one component, each fixed-handle slice is connected, and the stops are exact.

## 2. Answers to the questions put to me

| Question | Answer |
|---|---|
| Timing | Covered. The direction machine ⇒ P\* is proved against one opponent who keeps every slider canonical and never pauses. Elapsed time is then a function of the request, so a clock adds nothing. |
| Partial strokes | Covered. Nothing happens inside a corridor. Blocks occur only at stop lines, which lie in free gaps. |
| Two-dimensional handle motion | Covered. Canonical positions do not depend on the transverse coordinate. |
| Direction of the blocking force, which side blocks | All dead ends at one line are stopped by faces with the same normal, along the rung. Which slot or rail touches is not visible. The torque on the plate would differ, and an ideal guide absorbs it. The excluded clues should name torque. |
| Slack and inertia | Outside the model. With zero slack the exclusion is harmless: a slider's speed is the same for every label and only its sign differs, so the handle feels the same inertia. It feels the same weight too if paired rails weigh the same and all display sliders weigh the same. With slack, rattle or the exact offset of a mark could say more. |
| Can a hidden slider in the wrong position block a legal push? | Yes, in the drawn shapes, without friction. See R2. |
| Can the player exploit that? | Not with a guarantee. Machine ⇒ P\* needs neither NJ nor its replacement, only that canonical behaviour is allowed. |
| Can the player be harmed? | Yes. Without NJ the drawn machine guarantees nothing: in all 28 test games with a finite positive P\* value, no finite cost is guaranteed. |
| Body count | 6n+\|O\|+1 is right for the listed bodies with guides assumed. See R4. |

**Scope.** The theorem concerns guarantees, not secrecy. It says that no strategy is *sure* to beat P\*. It does not say that a player of one particular physical copy, whose slack behaves in one particular way, never learns more.

## 3. Step table

| Step | Status | Reason |
|---|---|---|
| P\* is well defined, command-language summary | OK | Each q is the left end of one strand with a left end, and likewise on the right. |
| Relative displacement (c, scalar) for each pair | OK | All guides are horizontal for the plate and vertical for sliders. |
| Overlap formula for a field | OK | The first solid is the negative of the second, so the blocked set is Q′+[0,20B]e. Its interior is int Q′+[0,20B]e. |
| Condition table, Facts 1 and 2 | OK | Re-derived. At fixed c and fixed signs every condition is an interval on a slider or a difference. |
| Fact 3 | OK with R1 | X carries the label for s ≤ 9, Y for s ≥ 8, and the tie is tight on [7, 9½]. It fails at the lower groove edge as drawn. |
| Fact 4 | OK | Sharp: the deviation 4ε is attained at the loosest tolerance. |
| Bounds and seam fillers | OK under NJ | A slider may still stand in a seam slit while the handle is exactly on the line. R2 removes seams. |
| Rung walls | **FALSE at one edge** | R1. |
| Sweep (0,1,1) clears other rungs | OK | There v > 8, and no scalar exceeds 4. |
| Groove holes | OK | The bounded holes are rectangles, and the unbounded part overlaps. |
| Wiring | OK, not instantiated | The complement of a finite polygonal graph in space is path connected, so the trees can be drawn one edge at a time. Compactness and scaling give the clearance. |
| NJ as "no friction wedging" | **GAP** | R2. |
| Lifting lemma | OK with R1 | |
| P\* ⇒ machine | OK | The player keeps to centre lines. The winning rule at the seat must be stated (R0). |
| Machine ⇒ P\* | OK | Charged corridors use disjoint time intervals. A bar is attempted only when the request goes strictly past the line, which is known before the answer arrives. |
| Corollary 2 | OK | Re-derived, and checked on 1500 random puzzles per part. |
| Theorem 3(1), ordered partitions | GAP, small | R5. |
| Theorem 3(2), withdrawal | OK | The cost must be continuous along the path. A toll charged at a point would break the δ. |
| Theorem 3(3), silent failure | OK | The reversed path and determinism give q = q′. |
| "A mechanism necessarily adds the option …" for β < 2w | **FALSE for w ≤ β < 2w** | R3. |
| Example, 3/2 against 3 | OK | By hand, by two solvers, and on the handle grid of the full 29-slider rungs. |
| "No realization restores the value 3" there | OK | Here β = ½ < w, so every realization has value at most 2β+1 = 2, up to δ. |
| Theorem 4(1) | GAP, small | R6. |
| Theorem 4(2) | OK | The thresholds are exact for n ≤ 12, and the arithmetic is as stated. |
| Author's scripts | Reproduce | They test whether a legal pose exists, so they cannot see a jam, and they do not model solids. |
| Sources | OK | The lane plate, exact rod and hidden control notes say what is used. The external paper exists and is used in no proof. |

The note found no strict gap at t = w/2 among 400 random puzzles. An explicit one: the same five states with prices 1, 3, 3 give 4 in P\* against 5 in the contract with β = w.

## 4. Repairs in full

### R0. The winning rule

Add to section 2: the player ends with the handle at the seat and declares, and wins when the label shown by the X signs is in Γ.

### R1. Walls that cover the groove

*The error.* The rung wall is a prism "over the hold interval and the groove width", swept by (0,1,1). At handle position y = y_a−ε_g the displacement (s,y,v) lies on the side face of that prism for every v. Touching is legal and C is closed, so nothing separates + from −. A flood fill through this slit reaches all 8 sign patterns of a three-register model from one seat label.

*The repair.* Take the prism over y_a−ε_g−½ ≤ y ≤ y_a+ε_g, and extend the spine and connector prisms by one unit beyond both ends of the spine. The top face contains the sweep direction, so nothing else changes inside the groove.

*Effect on Theorem 1.* The equivalence survives even without R1, because the player can stay on the centre line and the canonical opponent never changes a sign. Fact 3, the lifting lemma for arbitrary paths, and label determinism do not survive.

### R2. Shapes that do not jam, and a weaker rule than NJ

*The problem.* Let the slack be exactly ε and ε_g = ε/2, with the handle on the centre line. Going right, the handle can meet a vertical face at s = 1 (display tie), 5½ (X–Y tie) and 8 (Y wall), and at the stop line of every *other* left dead end. In the right half it can meet one at distance 12 (spare slots), 11, 9, 5, 2 and 1 from the right end. Going left is the mirror image. The normal of such a face has no vertical component, so the push cannot move the slider away.

* *False report.* Take a: 0→1 with label 1 blocked at s = 15½, and let the hidden label be 0. The unused rail of the slot of label 1 may sit in the wall's slack and meet the cliff. The handle stops exactly where "blocked" is reported, although the command is allowed.
* *It is not exotic.* Let the sliders start exactly seated and move only when pushed, without friction and with equal mobility. The drawn machine then jams at s = 8 on its first stroke, for both labels tested.

*New shapes.* The slack is exactly ε everywhere. Put h = ¼. Distances are from the left end, with the mirror image on the right.

| Item | New shape |
|---|---|
| Rung walls | Block −(1−ε)τ(s) < v < (1−ε)τ(s)+(y−y_a−ε_g), over the R1 width. τ is piecewise linear. X: 0 at ½, 1 on [1,9], 0 at 9½. D: 0 at ½, 1 on [1,2], 0 at 2½. Y: 0 at 7½, 1 from 8 on. On return rungs X and D have τ = 1 except for the same rise at both ends. |
| Spine and connector walls | Block \|v\| < 1−3ε for x < 3/2 and for x > L−3/2. |
| X–Y tie | Bound 3 at s = 5, 1 at 5½, then ω as in the note, 1 at 11, 3 at 11½. |
| X–D tie | Bound 3 at s = ½, 0 at 1, then [s−3], 1 at 5, 3 at 5½. |
| Stop cliffs | y_e ≤ 0 and ȳ_e ≥ 0 beyond the stop line, continued one unit into the next section. The note has −1 and 1. |
| Drives (slots with no left end) | Upper bound on y_e: h at 5¾, −1 at 7, −1 at 8, h at 9¼, and nothing elsewhere. Mirrored in sign for ȳ_e. |
| Covering | One convex piece per maximal interval on which the bound is convex, continued by h past each concave kink. Pieces then overlap and there are no seams. Where a piece ends inside C, its floor rises above every value in use there. |

Each rung wall is a convex prism because τ is concave. The covering gives exactly the intended blocked sets. I checked this on 30,000 exact displacements over the whole handle region of a two-command machine, and the check detects the removal of any piece of the two families tested.

*Facts 1 to 4 persist.* The canonical values are unchanged. In every taper the slider is canonically ±1. In every funnel the tied difference is at most 1. Spare and passed slots are at −1 ≤ 0. Every canonical value is at least ε inside every condition. X is fully walled up to 9, Y from 8, and the tie is tight on [7, 9½], so Fact 3 is unchanged.

**Rule FR.** *The handle stops short of a request only at a pose where contact forces without friction have zero resultant on every hidden slider and still oppose the requested direction.* The hidden bodies may otherwise move in any legal way.

**Lemma J.** In the repaired machine, let contact forces without friction at a reachable pose with label λ have zero resultant on every hidden slider. Then they all vanish, unless the handle is on the stop line of λ. There only the cliff force remains, and it points back along the rung.

*Proof.* Let O be the open convex set blocked by one field, and let the present displacement (c,w) be on its boundary. The force is a nonnegative multiple of some n ≠ 0 with n·(p−(c,w)) ≤ 0 on O, strictly because O is open. No vertical face is within reach except the cliff of λ on its line. So the line {c}×ℝ meets O in an open interval ending at w. Choosing p there shows that the component n_w is nonzero and points away from that interval. The canonical value w° at the same c is strictly on the free side, so n_w(w°−w) > 0 for every contact that carries force. Each w is ± a slider or a difference of two sliders. Summing over contacts gives Σ n_w(w°−w) = R·(v°−v), where R is the resultant on the hidden sliders. R = 0, so no contact carries force. On the stop line of λ the same argument removes every force except that of the cliff, whose normal is −s. ∎

*Consequence.* On centre-line requests the handle stops only on the stop line of λ, by Lemma J, and it can always back off from there. A legal continuation always exists, by Facts 1 and 2. So the lifting lemma holds with FR in place of NJ. An opponent who obeys NJ also obeys FR in this machine. Bounded extra loads, such as weight, change nothing if the player may push as hard as needed: scaling down a sequence of ever larger balanced pushes gives nonzero forces that contradict Lemma J.

*Checks.* On 120 random repaired rungs the only vertical faces met are genuine stops. Under FR the repaired shapes give the P\* value in 48 of 48 games.

### R3. Exactly which bounce prices are realizable

**Proposition.** Let a command succeed at price w > 0 and bounce at price β, be reported either way, and offer nothing else. Label-deterministic mechanisms with continuous, additive, reversal-invariant cost can keep the guaranteed value of every finite puzzle with such commands exactly when w ≤ β ≤ 2w.

*Realization for w ≤ β ≤ 2w.* Let f be the command, with forward and backward bounce prices β⁺ and β⁻. Besides the old states q add left states L_q, L′_q and right states R_q, R′_q, per command. The display shows r(q) on old states and only "left" or "right" of that command elsewhere. Use five commands.

* A: q→L_q and B: R_q→q, both free.
* M, price w: L_q→R_{f(q)} if q∈dom f, L_q→R′_q if not, and L′_q→R_q if q∉im f. The label L′_q with q∈im f is stopped only after the full stroke. So is R′_q with q∈dom f, coming from the right.
* U: R′_q→q for all q, price β⁺−w. V: L′_q→q for all q, price β⁻−w.

All other blocked pushes stop at depth 0. A free command is a rung with one gap and no metered corridor, which the construction allows.

*Playing the contract.* A, M, B performs f for w. If B blocks, U leads home for β⁺−w more, in total β⁺. The backward command is the mirror image.

*Nothing cheaper exists.* Follow one excursion from the old states. Its first move is A, B⁻¹, U⁻¹ or V⁻¹, because everything else blocks every old label at depth 0.
* After A every label is at some L_q and only M leads on. Every label survives M, so nothing is learned before w is paid. Then dom f separates from its complement. An allowed label is at f(q) for nothing more, or back at q for w more, which is success followed by undoing. A blocked one gets home for min(β⁺−w, w) = β⁺−w.
* After U⁻¹ every label is at some R′_q and only M⁻¹ leads on. Again nobody stops before w is paid. The blocked labels then arrive at L_q and go home free, total β⁺. An allowed one has paid β⁺ and needs β⁺ more, and 2β⁺ ≥ 2w.
* B⁻¹ and V⁻¹ are the mirror images.

So every excursion gives the result and the information of one contract attempt, perhaps undone, at no lower price. ∎

*Necessity of β ≥ w.* Run the mechanism's way of attempting f until the record rules out one of a blocked label q and an allowed label q′. While q is possible, at most β has been spent. So q′ is recognised and, by retracing, restored for at most 2β+δ. Scale the note's example: a costs w and bounces at β < w, and b and c cost w and bounce at 2w. The contract value is 3w, and the mechanism guarantees at most 2β+w+δ < 3w.

*Necessity of β ≤ 2w.* While q′ is possible at most w has been spent, so a blocked label gets home for at most 2w+δ. In the puzzle with only b and c the contract value is w+β > 3w, and the mechanism guarantees at most 3w+δ. ∎

*What to change in the note.* "For about β" should read "for at most 2β+δ", and that bound is attained: with β = ¼, ½, ¾ and w = 1 there are realizations of the example with value exactly 2β+1. The original sentence is right if a blocked push must return along its own path, because then the stop is at β/2. The status line should say that the contract is refuted for β < w. The gadget enlarges the state set to n(4k+1), so the body bound is then no longer independent of k.

*Checks.* The gadget equals the contract on 300 random puzzles, 174 of them finite and positive, and the author's solver agrees on the 30 I spot-checked. It also gives min(3k−1, k+2) for the tactile Night Crossing of `hidden_state.md` (k = 3 to 6), a contract with β = w.

### R4. What the body count includes

*Direct guides are impossible for the plate.* Suppose plate and housing have disjoint interiors at all positions within ρ of c. Turn the plate about a vertical axis by an angle θ with θR < ρ, where R bounds the distance of its points from the axis. Every point moves horizontally by less than ρ, so the turned plate lies in the union of the translated ones and is legal. C has interior points because ε_g > 0. So plate and housing alone never force pure translation.

*One more body suffices.* Let a carriage slide along x in the housing and carry the plate along y. A square bar in an exactly fitting sleeve can only slide: its section across the sleeve has at least the area of the hole and must lie inside it, so it is the hole. If guides are to be solids rather than assumptions, the bound is 6n+|O|+2 moving bodies.

### R5. Ordered clues

"Chosen independently for each signed command" holds for the stop depths of blocked labels. The labels that pass +a and those that pass −a are matched one to one by the stroke, in any label-deterministic mechanism. So those two classes must have equal size. With no passing labels the two partitions are fully independent.

### R6. Theorem 4(1) for the seat lane

For a = 0, the only lane when k = 1, the offset p = 2 at plate position (0,0) is off the spine and illegal. Use the plate at (0, 2aS+2) and the follower at p = 0 instead. That is legal for every a, and entering the lane there needs a correction of 2.

## 5. The statement I certify

**Theorem 1, certified form.** Given Q with n elements, r, partial injections f_a, rational prices w_a ≥ 0 and rational stop depths, there is a nominal polyhedral machine (section 3 of the note with R1 and R2). It has one connected housing and at most 6n+|O|+1 moving bodies on *assumed* ideal translation guides. For every start set I, goal set Γ and real C these are equivalent:

1. some strategy guarantees C in P\*;
2. a player who sees the handle position, the |O| marks and a clock, and who must finish at the seat and declare, can guarantee metered travel C against every legal hidden motion under rule FR;
3. the same under NJ.

With the note's own shapes and R1, statements 1 and 3 are equivalent, and statement 2 can fail.

I also certify Corollary 2, Theorem 3 with R3 and R5 for continuous cost, and Theorem 4 with R6.

**Not certified:** friction at any positive coefficient, loose guides, clues from force, torque, sound or rotation, raw travel, secrecy of one particular device, and a generated solid model.

## 6. What remains most doubtful

* *Physically:* that real hidden sliders obey FR. Exact-fit guides can wedge under friction, and Lemma J says nothing about that.
* *Mathematically:* the wiring. The argument is standard, but neither the author nor I have built an instance.

## 7. What I ran

All scripts are in `lab/unified/`, run with `python3 -B`. They use exact arithmetic except `B3_r8_passive.py`. Only the contract, Night Crossing and misc checks load an author file, and only to cross-check.

| Script | Range | Result |
|---|---|---|
| author's `B3_check_rung.py 10`, `B3_check_mutants.py`, `B3_check_games.py 400` | as in the note | reproduced |
| `B3_r8_wallcrack.py` | one rung wall, groove edges, other rungs | slit at the lower edge only, closed by R1 |
| `B3_r8_kinematics.py 2` | 458 drawn and 294 repaired rungs, n ≤ 3 | strand rules and stops hold |
| `B3_r8_game.py 25 8` | 896 games per shape set; k ≤ 2 | grid value equals P\* in all |
| `B3_r8_jam.py 4` | face table, 120 repaired rungs, 48 games under FR | as in R2 |
| `B3_r8_brute.py` (compile `B3_r8_brute.cpp` to `/tmp/r8_brute` first) | n ≤ 3, 5 to 7 sliders | one component per label; slit scrambles all signs |
| `B3_r8_solids.py 1500`, `B3_r8_solids_mutants.py` | 30,000 displacements, 20 families | exact agreement; removed pieces detected |
| `B3_r8_passive.py` | pushed sliders only | drawn shapes jam at s = 8, repaired shapes run |
| `B3_r8_contract.py 300`, `B3_r8_night.py` | 300 puzzles, k = 3 to 6 | as in R3 |
| `B3_r8_misc.py` | 1500 puzzles per claim | solvers agree, Corollary 2, Theorem 4, price-0 rungs |

The kinematic, game and flood-fill checks treat one active rung at a time and take the rest of the handle region as constant. `B3_r8_solids.py` covers the whole region.
