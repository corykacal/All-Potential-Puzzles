# Movement, forces and player control

A ball can fit through a gate, roll past the exit, and come to rest in the wrong pocket. Those are three separate tests. For discovery, start with the cheapest model that can **disprove** the proposed route. Add dynamics when the question depends on which motion actually occurs, what the player can command, or where a part settles.

The worked examples here are analytical test cases for the [model contract](model_contract.md). Their numbers describe ideal rules. They are unbuilt and have no measured material constants. The cited experiments and methods give precedents for the modeling choices.

## Which description is enough?

| Question | Keep at least | Test that can invalidate the simplification |
|---|---|---|
| Does a route exist if every free pose can be commanded? | Relative poses, geometry and permitted contacts | An inaccessible grip, missing control direction or frictional jam |
| Which moves can be made slowly? | Support points, force and torque balance, friction, allowed pushes and stable branches | A part tips, sticks, buckles or snaps as load increases |
| What happens after a tilt or pulse? | Initial velocities, forcing over time, contact transitions, dissipated energy and exit conditions | Two arrivals at the same point lead to different exits |
| What can be guaranteed from a clue? | All states and persistent parameters consistent with the clue, actuator errors and observation delay | A command safe in one possible world fails in another |
| What can a player repeat? | Defined task, time budget, visible cues, practice, observed attempts and reset | A low-cost mathematical route admits almost no execution error |

An abstract state can omit a variable when all values it merges agree on the behavior relevant to the claim. A weaker shortcut is to include every possible transition of the merged states. That can prove some impossibilities, but a path through the enlarged graph may splice together incompatible states. For example, a fixed rough patch cannot be smooth on the way out and rough on the return solely because the planner prefers that.

The [Breakwater escape argument](../puzzles/breakwater.md) allows prescribed motion along a route. Replacing the player's hand with gravity changes the available commands. The [two-axis balance](embodiments.md) needs a different test again. A player can exert a compensating torque while a mass moves even if its positions at both ends are balanced.

## From continuous motion to one graph edge

For each mode, describe how the state evolves while a command is held. Give the condition for changing mode and the state immediately after the change. A freely rolling ball can hit a wall, rebound, slide, resume rolling and settle during one tilt. Record the entire relevant event sequence, including a momentary trip of a latch.

For a proposed transition from region A to region B, write down four items.

1. **Entry.** What starting poses, speeds, latch states and calibration errors does the claim cover?
2. **Control.** What may the player do and observe, with what delay, precision, force limit and stopping rule?
3. **Travel.** Which obstacles, releases and failure regions must all permitted trajectories avoid or visit, in what order?
4. **Exit.** Does the move end within a bounded time, and does every terminal state meet the next move's entry conditions? Include stalls and nonsettling outcomes.

For a guaranteed sequence, the entire possible exit set must fit the next entry set. An intersection suffices only to identify a candidate handoff to investigate. With observations, different reports may select different next actions, but each must cover everything still possible under that report. See [Night Crossing](hidden_state.md) for a finite proof.

[Majumdar and Tedrake](https://arxiv.org/abs/1601.04037) enclose motion under a feedback controller and bounded disturbances in a time-varying region called a funnel. [Chen, Ábrahám and Sankaranarayanan](https://home.cs.colorado.edu/~srirams/papers/cav2013-flowstar.pdf) describe guaranteed enclosures for classes of hybrid differential equations. Such tools require explicit equations, error bounds and a covered time horizon. Repeated impacts, uncertain friction or discontinuous switches may demand another model.

An outer enclosure disjoint from failure proves avoidance within its assumptions. If it intersects failure, the result may be inconclusive. To prove a shortcut exists, exhibit one consistent trajectory with admissible inputs. To exclude all shortcuts, bound **all** permitted inputs, including reversals and simultaneous operations. Running an optimized controller only tests the controls it uses.

## Dry contact, tipping and jamming

For an ideal unilateral contact, gap g and compressive normal force N obey \(g\geq0,\ N\geq0,\ gN=0\). During sticking, tangential force magnitude can range up to \(\mu_s N\). During sliding, the simple Coulomb model applies \(\mu_k N\) opposite relative tangential motion. Check all force and torque balances together. Use a separate impact law when velocity jumps.

For a rigid block at rest on a slowly tilted plane, let h be the height of its center of mass above the base and b its projected distance to the downhill edge, measured along the plane at zero tilt. Assume a rectangular support, a centered transverse load and gravity as the only external load besides contact.

- Static friction can support the block while \(\tan\theta\leq\mu_s\).
- The gravity line stays inside the support while \(h\tan\theta\leq b\).
- The smaller limit is encountered first. At equality allow uncertainty about onset. A tie needs a model for the competing modes.

Thus a block with \(b/h=0.25\) and \(\mu_s=0.40\) can lose support before reaching the predicted sliding threshold. A lid that prevents tipping introduces additional contacts and can create a jam. Recheck the [Split Incline release test](hidden_state.md#split-incline) after adding a lid. See the [statics derivation of slip versus tip](https://engineeringstatics.org/Chapter_09-slipping-vs--tipping.html).

[Lynch and Mason](https://publications.ri.cmu.edu/stable-pushing-mechanics-controllability-and-planning) study which pushes remain predictable with uncertain support friction. [Stewart and Trinkle](https://www.cse.lehigh.edu/~trink/Papers/STijnme96.pdf) give an impulse-based time-stepping method for friction and inelastic collisions. Rigid frictional models can even admit incompatible or multiple continuations, as [Hogan and Kristiansen](https://pmc.ncbi.nlm.nih.gov/articles/PMC5493941/) analyze using compliant contact. If different contact solvers choose different exits, retain the disagreement as a test case. Check force application point, compliance and friction before assigning a unique successor.

## Gravity and simultaneous movement

In a discrete full tilt, one direction acts on every mobile piece until the specified stopping condition. [Full Tilt](https://arxiv.org/abs/1907.06741) studies assembly with uniform external forces. A useful exact special case has identical unit squares moving along rows of a rectangular grid with fixed obstacles, no rotation, no bonding and no passing. A right tilt packs each unobstructed row segment against its right boundary. The occupied cells are uniquely determined by the count in that segment. If pieces carry marks, their left-to-right order persists.

This gives a direct check independent of update order. Two tiles initially in columns 1 and 2 of a four-cell row must finish in 3 and 4. Moving the rear tile once before the front tile and never revisiting it can give a false resting state. Larger shapes spanning rows, simultaneous adhesion and timed partial tilts need their own rules.

Treat a real tilt as a full tilt only if every allowed command reliably reaches the predicted stop before the next input. Test shallow slopes, rapid reversals, rebound, temporary bridges between pieces and the ability to balance a piece halfway. A stop reached when tilting from rest may be bypassed by a piece already moving. In a spinning device the forcing also depends on radius and rotation history. [Kita and Saito](https://www.sciencedirect.com/science/article/abs/pii/S009784932030056X) account for how the shape and support affect a centrifugal puzzle's motion.

## Four Corners, a rolling puzzle with a twelve-step solution

**Rules.** A sphere of radius R rolls on a horizontal plane along the four edges of a square of side \(\pi R/2\). It starts at the southwest corner with a mark pointing straight up. Each command rolls exactly one full edge in either legal direction, starting and ending at rest. The ball cannot slip, twist about the surface normal, cut a corner or turn in place. An independent two-state latch flips on every traversal of the south edge, in either direction. It starts off. Finish at the start with the mark up and the latch on.

The edge length gives a quarter turn. Use east, north and up as positive x, y and z. For a mark vector in world coordinates the four commands give

| Roll | New vector from (x,y,z) |
|---|---|
| East | (z,y,−x) |
| North | (x,z,−y) |
| West | (−z,y,x) |
| South | (x,−z,y) |

Rolling east then north leaves the mark pointing east. North then east reaches the same corner with the mark pointing north. A search storing only the center position would merge these states. For a single visible mark the six signed coordinate directions suffice. Two distinguishable marks may require the full orientation.

**Proof.** An east, north, west, south lap maps \((x,y,z)\) to \((y,-z,-x)\). The initially upward mark points south after one lap, west after two and up after three. A reverse lap applies the inverse. An immediate retracing of an edge restores both the orientation and the latch, so delete such pairs from any winning walk. A reduced closed walk on a simple square consists of whole laps in one direction. The signed number of laps must be divisible by three for the mark and odd for the latch. The least absolute value is three. Three forward laps attain the lower bound of twelve commands.

**Discovery rule.** On any simple cycle of length L with reversible edges, suppose a visible mark has return period p under one lap and a separate counter advances by one modulo m per forward lap, reversing on backward laps. For a required counter residue r and the original mark, solve \(n=0\bmod p\) and \(n=r\bmod m\). Feasibility requires and suffices that \(\gcd(p,m)\) divides r. The optimum is \(L\min |n|\) over the solutions. This uses an independent, reversible counter. A ratchet that advances on both crossings for m greater than two allows backtracking to change the answer. See [rotary mechanisms](rotations.md) for related phase constraints.

**Physical challenge.** [Sachkov](https://www.mathnet.ru/eng/sm7617) studies rolling without slip or twist. No-slip contact at a single point by itself permits rotation about the normal. A shallow track alone therefore does not enforce this puzzle. A candidate guide must constrain spin, allow the necessary change of rolling axis at each corner and keep the latch from imparting unwanted torque. Measure forward and inverse edge pairs and both directions around a lap. With a bounded rotational error of at most δ per edge, angular error along the twelve-step witness is at most 12δ by the rotation distance triangle inequality. This covers the witness only. Also test shorter walks against the accepted angular window and confirm the latch cannot be operated separately. [Trajectoids](https://www.nature.com/articles/s41586-023-06306-y) show a complementary design direction in which the rolling body itself encodes a path.

## Springs and mechanical memory

The same handle position can hold several stable configurations. Record which branch the mechanism occupies and whether a command prescribes force or displacement. To use a finite two-state approximation, establish that crossing an upper threshold switches a part on, crossing a lower threshold switches it off and unloading between them preserves its state. [Research on coupled switching elements](https://doi.org/10.1103/PhysRevE.104.054608) and [experiments with corrugated sheets](https://pmc.ncbi.nlm.nih.gov/articles/PMC8685682/) show how interactions change transition sequences.

**A one-change test.** Start two independent switches A and B off with the common handle at zero. Its permitted range is −3 to +3 in arbitrary units. Move continuously, slowly and past each threshold to trigger it. A and B switch on at +1 and +2 respectively. First let A switch off at −2 and B at −1. The goal is A off and B on with the handle back at zero.

Whenever B turns on, A is already on. To turn A off the handle must pass B's off threshold first. The implication “B on implies A on” is invariant, so the goal is impossible. Exchange the two off thresholds. Now a sweep from zero to +2.5, then −1.5, then zero attains the goal. The assembled parts and the externally visible final handle position can be identical across the two versions.

An interval guarantee needs separated thresholds in the required order, a command reaching the correct side of each interval, and a margin for actuator error. Calibrate each switch with its neighbor in **both** states. Test slow and fast sweeps, dwell near the thresholds, repeated cycles and unloading. A snap can cause a second switch to trip or skip a catch. [Delayed bifurcation in elastic snap-through](https://www.sciencedirect.com/science/article/pii/S0022509621000727) treats rate-dependent switching. If timing changes outcomes, make it part of the control model.

## Magnetic fit and false resting positions

An allowed match between two faces is a useful first filter. Check forces and torques during approach, misalignment, seating and separation. [Selective self-assembly with programmable magnetic patterns](https://hcie.csail.mit.edu/research/selective/selective.html) studies intended and unintended mating configurations. A match score alone cannot establish that an assembly reaches its best match from every starting pose.

Consider an ideal fixed-gap rotor with angular energy \(U(\theta)=-J\cos(2\theta)-M\cos\theta\), where J and M are positive energy coefficients. This is an illustrative potential, with no claim of a particular magnet layout. The desired angle zero uniquely minimizes energy modulo a full turn. Yet \(U''(\pi)=4J-M\). For \(0<M<4J\) the opposite pose is also a strict local minimum. A dissipative rotor can settle there. Increasing M past 4J removes that well. Even then a perfectly stationary rotor at the exact opposing angle has zero torque. Static friction can enlarge the set of stuck poses.

To test a design, map restoring torque around the circle at several gaps and lateral offsets, including the reverse approach. Check partial assemblies and unintended partner faces. Record the largest perturbation that preserves each latch, along with the effort required to undo it. Separate attractive alignment, reliable capture and reversibility.

## A vent can change the puzzle without changing the liquid path

Consider two upright reservoirs, each with constant section 1,000 mm², joined below both liquid surfaces by a filled channel with a valve. The source surface initially stands 100 mm higher. The source is vented and the receiver starts with 100 mL of trapped air at ambient pressure. Take ambient pressure as equivalent to 10,000 mm of this liquid. Keep the connection submerged. Assume a rigid vessel, fixed temperature, negligible capillary effects, no leaks or gas exchange and slow flow whose direction follows the pressure difference without overshoot.

Let x be the numerical amount transferred in mL. Each mL raises the receiver surface by 1 mm and lowers the source by 1 mm. The receiver gas volume becomes \(100-x\) mL. Isothermal compression gives a pressure above ambient equivalent to \(10{,}000x/(100-x)\) mm. The net driving head in mm is

    H(x) = 100 − 2x − 10,000x / (100 − x).

It decreases strictly, is positive at zero and negative at one. The sealed receiver therefore takes less than 1 mL at equilibrium. Vent it to ambient and the last term vanishes. Equilibrium is now at 50 mL. A float requiring 10 mL can be reached only in the vented version under those rules.

[Trapped-air pressure measurements](https://www.mdpi.com/2072-666X/11/10/914) use the same gas-compression principle. [Bottle-emptying experiments](https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/abs/on-the-glug-glug-of-ideal-bottles/5A464C2AAC3343B091CF2B27D76E0E4C) illustrate why a single outlet can admit alternating liquid and gas flow. A connected liquid graph alone misses vent access, trapped gas and priming. For a moving vessel also retain orientation, wetted ports, spill limits and, when needed, sloshing velocity. Test a dry start against a prefilled channel, blocked and open vents, and a reversed tilt. An equilibrium bound cannot exclude a transient float trip unless overshoot is separately bounded.

## Dexterity and uncertainty in a stop command

**A test for an unreachable catch.** A carriage travels in one direction at 40 mm/s. The player selects a brake trigger position c. The actual trigger can be early or late by 0.5 mm. Braking begins after a further delay between 0.05 and 0.15 seconds, during which speed stays constant. Deceleration then stays constant between 200 and 400 mm/s² until rest. Permit every combination of errors. No earlier speed changes, second command, wall or rebound are available.

For speed v, delay t and positive deceleration magnitude a, distance after the actual trigger is \(vt+v^2/(2a)\). Here it ranges from 4 to 10 mm. Final position lies in \([c+3.5,c+10.5]\) mm and both endpoints are possible. A closed catch from 30 to 38 mm admits exactly \(26.5\leq c\leq27.5\) mm. Any catch narrower than 7 mm is impossible to guarantee with this control, although individual trials may succeed. If two carriages share a trigger, intersect the allowed trigger intervals. Solving them separately can propose incompatible commands.

This is a bound on a particular actuator and information pattern. Earlier feedback, a controllable entry speed or a physical stop changes the test. [CyberRunner](https://www.cyberrunner.ai/) demonstrates learned control of a physical tilting labyrinth. A successful learned maneuver is a candidate to replay and perturb. It does not quantify every possible disturbance. For player studies, record practice separately from scored attempts and count failures, time, control effort and recovery. A tolerance interval or shortest solution does not directly predict enjoyment.

## What to retain after a discovery run

- **Proposed rule and competing rule.** For example, a full tilt versus a partial tilt, a reversible switch versus a ratchet, or a sealed receiver versus a receiver that admits bubbles.
- **Witness and obstruction.** Save the shortest explanatory input, its expected sequence of contacts or observations, and the lower bound or counterexample. Keep units and endpoints explicit.
- **Validity range.** Distinguish fixed unknowns such as a part dimension from per-command errors such as braking delay. Preserve known correlations. Sweeping independent worst cases may reject a viable mechanism when the extreme values cannot coexist.
- **Failure and reset.** Identify early release, slipping past a stop, trapping a tool, permanent deformation and ambiguous feedback. Give the player or operator a way to restore the declared start, then test that reset against the same uncertainties.
- **Unresolved physical claim.** Name the experiment that would change the verdict. An inconclusive simulation is a reason to refine the model or measure a parameter. See [search design](search_design.md) for how to retain informative differences between candidates.
