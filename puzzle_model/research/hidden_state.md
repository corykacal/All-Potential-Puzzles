# Hidden mechanisms and guaranteed solutions

**A path answers what can happen from a known state. A policy tells a player what to do after every possible clue.** Concealing a shuttle, changing what a blocked push feels like or requiring a part to settle can change the answer without changing which parts fit.

The two examples below are proposed research puzzles. Their results follow from the stated rules. Neither has been built, and the numerical thresholds in the second example are illustrative.

## What the player knows

Use the [model contract](model_contract.md) with a world state that retains the positions, contact modes, tool inventory, hidden latches and any persistent uncertainty. Carry velocity if it affects the next motion. Include a fixed but unknown part dimension as a single hidden parameter across the whole playthrough. Allowing it to change adversarially after each move describes a different device.

For a sequential discovery puzzle, obtaining a part can both expose a new control and remove a physical obstruction. Record those changes separately. A player who can see a slot may still lack the tool for it. Conversely, a push against an unseen stop can reveal a clue even when no piece moves. A contact, sound, sighting or time delay belongs in the observation if the rules let the player distinguish it.

### A finite test for guaranteed completion

Assume unit-cost commands, a finite world, bounded or explicitly modeled uncertainty, and a final declaration that must be correct. A **belief** B is the nonempty set of states still possible after the observed history. Split the initial states by the initial clue. For a command a and clue o, form the successor belief from all outcomes of a from states in B that could have produced o. Ignore impossible clues. Include unsuccessful attempts with their real observations and costs. A command with an unmodeled outcome cannot certify success.

1. Let W₀ contain every belief wholly inside the goal. The player can safely stop there.
2. Obtain Wₖ₊₁ by retaining Wₖ and adding each belief with a command allowed throughout that belief, with no possible failing outcome, whose every possible successor belief lies in Wₖ.
3. Stop at a fixed point. The first layer containing a belief is its optimal worst-case command count. Store a winning command and its successor beliefs at each newly admitted belief.

Induction gives both directions. The stored command leaves at most k further commands on every branch. Any guarantee within k+1 commands must either stop correctly now or have a first command meeting that same condition. To certify impossibility, exhibit a family of nonterminal beliefs containing the start where every command is unavailable, risks failure or has a possible successor in the family. With an initial clue the overall cost is the maximum over initial clue classes.

This criterion requires a bounded guarantee against all allowed outcomes. Success with high probability, eventual success under a fairness assumption and merely passing through the goal unnoticed require different missions. For automatic goal detection, include an absorbing success mode and specify what the player learns. Verify reset as a separate policy from every permitted mistake.

The distinction follows the experimental [sensorless manipulation work of Erdmann and Mason](https://publications.ri.cmu.edu/an-exploration-of-sensorless-manipulation) and [Taylor, Mason and Goldberg's planning against uncertain outcomes](https://publications.ri.cmu.edu/sensor-based-manipulation-planning-as-a-game-with-nature). The latter includes a tray with sensors. Neither source describes the puzzles below.

## Night Crossing

A shuttle occupies one of nine stops numbered 0 through 8. Someone else secretly places it at 1 or 7. A left or right command moves it one stop, clamping at the ends. An attempted move against a stop costs one command and gives no special feedback. The player must declare once that the settled shuttle is at 4. Declaration is free, and a wrong declaration ends the attempt. Passing through 4 gives no signal or automatic win.

Use interchangeable covers. With a single aperture the player sees a light exactly when the shuttle occupies stop 2, checked initially and after each command. There is no other evidence from the drive. All numbers below are worst-case optima.

| Rules | Commands | Winning idea or obstruction |
|---|---:|---|
| Transparent | 3 | Move directly to the center from the known start. |
| Aperture at 2 | 5 | Step right. If lit, move right twice. If dark, move left four times. |
| Same aperture, at most one missed sighting | 6 | Test the aperture twice, as described below. |
| Opaque | 11 | Move left seven times, then right four. |
| Full gravity slides in place of one-stop moves | Impossible | After the first tilt the shuttle rests at 0 or 8. Neither starting stop is the goal. |

The transparent case is limited by distance. With the perfect aperture, either first move sends one possible start four steps from the goal, proving the lower bound of five. Blindly, the same command sequence must serve both starts. The first time distinct positions merge under a clamped step must be at an endpoint. Getting both there takes at least seven steps and the return takes four. On stops 0 through 2k with starts 1 and 2k−1, target k and k≥3, the transparent, perfect-aperture and opaque costs are k−1, k+1 and 3k−1 by the same arguments.

The full-slide variant assumes a clear lane, a tilt strong enough to move the shuttle, and waiting until rest before any new command or declaration. The [full-tilt model for slidable polyominoes](https://faculty.utrgv.edu/robert.schweller/papers/soda2020.pdf) provides a precedent for global motion to obstruction. Stopping halfway would add a control.

### A missed sighting changes the optimal strategy

Allow one false negative anywhere in the attempt and no false positives. A lit observation still proves position 2. Include the remaining miss allowance in each possible world state.

Command **right, right, left** unless a light appears. On any light, finish with two right steps. If all three readings are dark, the start at 1 is excluded because it would have visited 2 on both steps 1 and 3. The start at 7 gives positions 8, 8, 7. Finish with three left steps. This uses at most six commands.

For the lower bound, suppose five commands suffice. From 7, the all-dark branch is always possible for five commands because the earliest visit to 2 is step 5. That branch must finish at 4. It must force **two** visits to 2 from start 1, otherwise the same dark readings could occur there and the positions cannot yet have merged.

- Starting right sends 7 to 8. Four left steps are then mandatory. From 1 this sequence visits 2 only once.
- Starting left sends 1 to 0. Two visits to 2 by step 5 require right, right, then a two-step return to 2. Starting from 7, those commands leave the shuttle at 7 or 8.

Both fail. If every sighting may be missed, the always-dark outcome restores the blind lower bound and the eleven-command blind policy remains valid.

### What could invalidate a physical version

Try both starts under the same cover. Check travel, resistance, noise, elapsed time and visible linkage at an end stop. If a blocked step is detectable, recompute the beliefs. A slipping drive adds possible outcomes. If it can slip indefinitely, repeated commands alone cannot prove a finite guarantee. A gravity version that catches at the center would refute the endpoint-only transition rule. These checks matter before attributing a performance difference to player skill.

## Split Incline

Two independent sliding blocks sit on the same rigid tilting tray. The mission is to release A into its catch while B stays seated. There is one slow tilt from horizontal to a commanded peak, held until settling. Releasing B fails the attempt. No correction, shaking, intermediate sensing or second command is allowed. Use sliding blocks without rolling or tipping, unobstructed travel for A, and kinetic friction lower than static friction. The model ignores vibration, adhesion and changing surface condition.

Measure the tilt by its dimensionless slope s = tan θ. In the ideal dry-friction model the downslope force is mg sin θ and the maximum static friction is μmg cos θ. Treat equality as uncertain. A guaranteed release requires s > μ and guaranteed retention requires s < μ. See [OpenStax on inclined planes](https://openstax.org/books/physics/pages/5-4-inclined-planes).

Suppose A's static coefficient lies in [0.26, 0.28], B's in [0.30, 0.32], and the actual peak slope differs from command c by at most ε. All combinations inside those bounds are allowed. Guaranteed success requires both

    c − ε > 0.28
    c + ε < 0.30

The inequalities are sufficient under the stated settling assumptions and necessary by testing the two worst extremes. A command exists exactly when ε < 0.01. At ε = 0.009, c = 0.29 works. At ε = 0.01, even that command can leave A at threshold or bring B to threshold. A successful trial at nominal settings would miss this failure of the guarantee. The error bound is in slope units, not degrees.

To challenge the model, measure breakaway and final travel separately across repeated tilts. A block that starts moving but hangs up before the catch invalidates the assumption that release implies capture. A practical design should retain both blocks even on a failed attempt and permit a documented reset.

## Additional mechanisms to investigate

| Mechanism | State and evidence needed |
|---|---|
| Magnetic joins | Keep relative pose, orientation, separation and engagement. Test attractive wrong poses, detachment and accidental torque along the approach. [Mixels](https://hcie.csail.mit.edu/research/mixels/mixels.html) demonstrates programmable magnetic interfaces. A discrete matching rule needs its own force and tolerance evidence. |
| Spin-actuated puzzles | Include spin axis, support, speed history and moving latch positions. Check whether all required latches remain clear together. [Kita and Saito's centrifugal puzzle study](https://www.sciencedirect.com/science/article/abs/pii/S009784932030056X) treats the relation between internal mechanism, outer shape and spin support. |
| Dexterity and settling | Specify command precision, observation delay and the permitted range of initial velocities. Keep unstable states distinct from settled ones. Check missed targets, rebound and stops that can be bypassed by momentum. |

For discovery, hold the parts fixed and vary one clue, stop, failure mode or control bound at a time. Retain cases where the optimal policy changes, apparent solvability disappears, or a reset becomes necessary. These differences quantify dependence on information and control. Measuring how difficult the puzzle feels still requires players.
