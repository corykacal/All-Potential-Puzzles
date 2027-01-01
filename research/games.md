# Who controls the puzzle?

A cam opens either of two shutters. If the solver selects the open shutter, one good setting proves the route works. If a rival selects it after seeing the solver's choice, the same mechanism may be unwinnable. If both select in secret, randomization can help. **Keep the physical constraints fixed while changing who chooses, what they know and when they commit.** The differences are useful discovery experiments.

These are research models and paper tests. The proposed mechanisms have no physical validation here.

## What a solution means

Start with the [model contract](model_contract.md). For each decision, specify the owner, admissible controls, observations before commitment, order of actions, joint motion, feedback, cost and consequences of failure. Specify whether a player can wait. Distinguish an opponent, an uncontrolled outcome with no probability model, and a random process with a known distribution.

| Question | Evidence to seek |
|---|---|
| Can one player solve a known deterministic instance? | A legal sequence to a goal. A shortest sequence also needs a lower bound. |
| Can one player handle every allowed disturbance? | A policy choosing one available command after each observable history and succeeding against every permitted response. |
| Can a team coordinate? | A policy per participant, each using only their own information and the agreed communication channel. |
| Can a rival prevent success? | A counterstrategy or a set the rival can keep the play inside forever, excluding success. |
| What is the probability of success? | A specified random process, player strategies, horizon and probability bound. Distinguish expected cost from worst-case cost. |
| Will self-interested players cooperate? | Specify separate payoffs and an equilibrium concept. An equilibrium can leave everyone worse off than coordinated play. |

For example, two operators may each choose to hold or release a spring. Suppose both holding gives each 1, both releasing gives each 3, and a lone releaser gets 0 while the holder gets 2. Both matching choices are [Nash equilibria](https://doi.org/10.1073/pnas.36.1.48). Neither operator benefits by switching alone. Finding a joint route to the higher payoff does not select it in play. [Shapley's stochastic games](https://pmc.ncbi.nlm.nih.gov/articles/PMC1063912/) give a separate model for sequential competition with random transitions.

## A checkable guarantee against an adversary

Take a finite, fully observed graph with alternating control, one edge per turn and a reachability goal. Mark whose turn it is in the state. Treat a non-goal jam as an absorbing failure, so a position with no moves never wins by an empty universal condition.

Begin with the goal states. In each round add every player position with **some** successor already included and every opponent position with **all** successors already included. Use the previous round for both tests. Stop when the set stops growing.

The first round containing a state gives its minimum worst-case turns to the goal, with goals at round zero. The player can force a lower round at each step. Conversely the opponent can avoid a faster win by choosing a successor of maximum rank. Outside the final set, all player moves stay outside and the opponent always has a way to stay outside. This proves both answers. For a command with several uncontrolled outcomes, require **one command whose every outcome** goes to the preceding set. Count the command and response once if that is the cost model. A graph of possible moves with no ownership loses this distinction.

### A retractable link changes pursuit

Put a catcher and a runner on four marked stops. Each sees the other. The catcher moves first. A move crosses one link or waits. Sharing a stop ends play immediately. Start at opposite stops 0 and 2 on the ring 0–1–2–3–0.

* On the ring, the runner can always restore the opposite position by mirroring the catcher's move. One move from distance two cannot capture.
* Retract link 3–0 before play. The catcher advances from 0 toward 3. The runner cannot pass through it, so capture takes at most three catcher moves. Moving to 3 then waiting forces all three.

This is a small case of [vertex pursuit](https://www.sciencedirect.com/science/article/pii/0012365X83901607). A physical design must specify whether crossing between stops counts as capture. Hiding the runner or limiting the viewing angle changes the information available. [LaValle and Hinrichsen](https://msl.cs.illinois.edu/~lavalle/papers/LavHin01.pdf) study a continuous visibility variant.

## When independent mechanisms add like games

For a finite acyclic game where both players have the same moves from each position and whoever cannot move loses, assign a terminal position value zero. At every other position take the smallest nonnegative integer missing among the successor values. If a turn changes **exactly one independent component**, the combined value is the bitwise exclusive-or of the individual values. Zero means the player to move loses against optimal play. This is the [Sprague–Grundy theorem](https://www.math.kth.se/matstat/gru/sf2972/2011/lecture3.pdf#page=3).

Consider two independent clips. Each can be released once, so each has value 1. Together they give zero. Now add a lever that can release both at once. The starting options have values 0 and 1, giving value 2. The first player can win immediately. A single shared control invalidated the independent sum. The solo mission of opening both clips instead has shortest lengths two and one. These are different measurements.

Changing who may use the lever, allowing clips to relatch or declaring the last mover the loser also changes the hypotheses. A cycle can support a draw. Assign an explicit objective to endless play before solving it.

## Private clues and the cost of coordination

Consider a proposed two-handle lock with three positions on each side. One operator sees only setting *x*, the other only *y*. They independently choose trits *a* and *b*. The catch releases if **a + b = xy modulo 3**. All nine setting pairs are equally likely. No probing, timing signals or intermediate feedback are allowed. This is a mechanical interpretation of the [finite-field coordination game studied by Bavarian and Shor](https://arxiv.org/abs/1311.5186).

A joint observer can always choose a correct pair. Without communication, classical operators can win on **at most six of nine settings**, even with shared randomness.

1. Fix all random choices. The outputs become functions of the local settings. Draw the nine cases as a grid with rows *x* and columns *y*.
2. Any two columns can both succeed together in at most one row. Subtracting their equations fixes *x* uniquely because the column difference is invertible modulo 3.
3. Seven successes would require at least five pairs of successful columns counted within rows. Even a distribution of 3, 2 and 2 uses 3 + 1 + 1 pairs. Only three column pairs exist. Randomization just averages such tables.
4. The choices *a = x²* and *b = y² − 1* succeed precisely when *(x + y)² = 1* modulo 3, attaining six successes.

A single message with three possible values suffices for certainty. Send *x* and let the second operator return the product while the first outputs zero. Two possible values cannot suffice for a one-way message. If two distinct first settings send the same message, subtracting their required equations makes the first operator's output difference depend on the unseen *y*. This exact threshold suggests a physical experiment with exchangeable two-position and three-position signal sliders.

For repeated decisions, retain each participant's local history. Pooling private observations into one state can grant a strategy no participant can execute. [Decentralized planning](https://arxiv.org/abs/1301.3836) and [hierarchical information](https://arxiv.org/abs/1506.03883) explain why communication assumptions matter. See also [hidden state](hidden_state.md).

## Simultaneous moves and play without a deadline

Return to the shutters. In each round a runner chooses a side and a rival blocks one side. A mismatch means escape. A match resets the round. If choices are simultaneous and private, a fresh independent fair choice gives the runner probability one half of escape each round, conditional on every history. A fair blocker also limits any runner to one half in one round. After *n* rounds the optimal failure probability is **2⁻ⁿ**.

With unlimited retries this gives almost-sure escape and an expected two rounds. No finite deadline is certain. An endless matching sequence remains possible even though it has probability zero. If the blocker sees the current choice first, escape can be prevented forever. If the runner sees the block first, one round suffices. [Concurrent reachability games](https://luca.dealfaro.com/papers/07/crg-tcs07.pdf) distinguish sure winning, almost-sure winning, and the weaker ability to get arbitrarily close to probability one.

For a reusable machine, success may instead depend on a whole infinite run.

| Objective | Example |
|---|---|
| Safety | Never let a bearing enter the drain. |
| Reachability | Deliver the bearing once. |
| Büchi | Return a bearing to the feed station infinitely often. |
| Co-Büchi | Eventually stop visiting jammed states. |
| Parity | Assign priorities to states. Under the minimum convention, the least priority recurring infinitely often must be even. |

One successful delivery proves little about continued operation. For fixed control choices in a finite adversarial graph with infinite play, a reachable cycle avoiding the feed station disproves guaranteed recurrence. Conversely, if there is no such cycle, an infinite suffix avoiding the station would repeat a vertex and create one. Include controller memory in that graph. For stochastic transitions, following a particular cycle forever may have probability zero. See [Büchi games](https://www.labri.fr/perso/anca/Games/Bib/chatterjee-henzinger.pdf) and [finite parity games](https://www.sciencedirect.com/science/article/pii/S0020019017302065).

## Discovery tests

Hold the geometry fixed and vary one permission, sensor, signal, turn order or reset rule. Keep cases where the answer changes and save a witness for each side. For physical transfer, check that the mechanism preserves who can choose, what they can learn and which simultaneous motions are possible. A shared moving part might disclose a supposedly private choice. A player able to wait halfway through a turn might turn simultaneous play into sequential play. The [component replacement test](replacement.md) helps locate such changes.
