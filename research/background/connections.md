# Finding the right puzzle model

Use [families.csv](../families.csv) for one claim at a time. Look up **what the player can observe** and **what a solution must preserve** before borrowing an algorithm from a puzzle with similar parts. The [atlas](atlas.md) introduces the problem types. The [contract](model_contract.md) gives the records needed for a new claim. The [unified model](universal.md) specifies when two models answer the same question. For finite comparisons with concrete witnesses see [the comparison tool](compare.md).

## Read one result

From the project root in PowerShell, this shows every family that points to Last Light and then opens the main claim for the route experiment.

    $rows = Import-Csv -LiteralPath research/families.csv
    $rows | Where-Object { ($_.related -split ' ') -contains 'last' } |
        Select-Object id, family, result, limit
    $r = $rows | Where-Object id -EQ audit
    Select-String -LiteralPath (Join-Path research $r.note) -Pattern $r.find -SimpleMatch -Context 0,6

Each row has a unique **id**. **related** lists neighboring IDs separated by spaces. The links are suggestions for comparison. **note** is relative to this directory and **find** is a literal search phrase. The five examples in [systems.py](../../systems.py) also have saved results in [experiments.json](../../experiments.json).

**model** selects a starting point for analysis. **state** and **move** summarize the world, **view** summarizes the interface, **goal** and **cost** summarize the mission. **result** and **limit** describe one scoped claim. Read the source for assumptions, symbol definitions, and who controls each choice.

| Evidence | What to verify |
|---|---|
| proof | The written argument and its hypotheses. A finite check may support a step. |
| census | The enumerated population, equivalences and search or certificate. |
| lean | The precise theorem checked in Lean and the correspondence with the intended problem. |
| proposal | A design requiring a separate physical or mathematical test. |
| open | A question with partial evidence. |

These labels do not certify prints, novelty or player difficulty. The Workshop and Research Kit rows link names on screen to source rules. A proposal label there describes the physical transfer, even when the generator already runs. See [the generator contract](../../maker/CONTRACT.md) for its implementation boundary. For new work, add one row per materially different rule or claim. Keep stable IDs when renaming. Check every related ID, source and search phrase.

For a new family, first compare the proposed [search descriptors](search_design.md) to an existing [population](../tracks/track_census.md). Choose a [planning method](planning.md) and a [verification method](verification.md) appropriate to the [size parameter](complexity.md). Before a historical claim, consult the [precedents](precedents.md). Before physical release, check [slot construction](slot_construction.md), [transfer to real gaps](../tracks/dial_transfer.md) and [export checks](export_contract.md) separately.

## Which arguments travel between families?

| Borrow this argument | Established crossover | Small change that breaks or limits it |
|---|---|---|
| A cut every solution must cross | [Relay](../puzzles/wire_projection.md) uses intersection parity. [Breakwater](../puzzles/breakwater.md) uses barriers around a center. [Ferry](human.md) has a single outgoing slide from 25 positions. | A barrier for one moving tip must include its whole swept footprint. An allowed group motion can bypass a cut proved only for single slides. |
| Separate a door from a station | [Guarded zigzags](../tilt/barrier_models.md) turn rows of doors into conditional connectors. A short example takes 13 beats. The proposed wall maze preserves the least feasible odd budget under a width bound. | Forbidding occupation of the station instead of passage through the connector can make the same example impossible. |
| Lifting a geometric path | [Hinged Breakwater](../puzzles/breakwater.md#a-hinged-version-of-the-same-escape-test) lifts an escaping tip to joint angles. [Lifting](lifting.md) separates a witness from the projection excluding cheaper paths. | A folded arm needs room to choose its initial angle. Verify connectors between poses separately. |
| Realize an event graph | [Two-deck channels](../universal/realization.md) preserve complete directed row records for finite reversible graphs, including parallel edges. A separate layered construction uses a bounded horizon and price filter for directed puzzles. | A visible row can expose a hidden choice. A price filter alone will not physically stop a forbidden reversal. |
| Preserve an observable even when positions change | [Continuous Ferry](../puzzles/continuous_ferry.md) keeps the 3-to-5 increase in occupied target area while skipping the two exact grid poses. [Last Light](../puzzles/sacrifice.md) forces a loss of n−1 lit indicators. | Neither loss proves human hesitation. The [proposed trial](human.md#a-first-controlled-playtest) isolates one display change. |
| Reprice the same route set | In the [four-piece tray](../puzzles/ferry_family.md), horizontal and vertical travel counts give a lower envelope over pitch ratios. In [channels](stretch.md), subdivision allows a short probe and return. | Stretching every original step would price a 36-beat discriminator at 36k instead of 34k+2. [Tagged probes](../boards/probes_lean.md) preserve relations under specified width changes. |
| Check budgets independently | [Soundings](universal.md#soundings) preserves every minimizing forward choice at every nonzero nonnegative linear price. With N = 5 and d = 1 the full stage alone fits (7,7). Two stages erase this distinction for aggregate limits. | Compare [both resource bounds](../travel/budgets_lean.md). In [Passing Bay](../boards/partial_actions.md) 42 exchanges finish in 24 beats at n = 13. All 26-exchange solutions take 26 beats. |
| Compare word sets before removing a part | Across [138,415 triples at height six](behavior.md), two have a hidden restriction despite unchanged fastest records. | Equal word sets can still hide a [567-fold change](synthesis.md) in shortest-route probability under one particular policy. |
| Add a record to a visible pose | [Two Cells](../puzzles/two_cells.md) needs face bits. [Three badges](algebra.md) also needs a permutation. [Reprise](../words/tangles.md) needs the order of letters. | Equal totals can leave a nonempty commutator. In [Spindle](../words/braid_family.md), reorienting cycles preserves undirected edge multiplicities. A price depending on direction or visit order loses that guarantee. |
| Compress a proof | [Combined Crescent](../observation/history_proof.md) uses parity plus signed price changes to certify 135 beats. | Replacing the actual mission by parity alone allows a 91-beat false solution. A lower-bound certificate and a player-visible detector have different requirements. |
| Distinguish possible from guaranteed | [Control at turns](control.md) changes plain escape from 57 beats to impossible to guarantee. [Night Crossing](hidden_state.md) changes the available policy by changing the cover. | [Early and Late Coin](universal_limits.md) can agree on complete public outcomes without stepwise matching. Possible outcomes alone also omit their probabilities. |
| Identify what a probe learns | [Missing track](../observation/diagnosis.md) queries an unknown device. [Crosscheck](../puzzles/tactile.md) moves the objects it queries. The experiment below queries a fixed past route. | Choose the right uncertainty set. Repeating a probe can alter the world in Crosscheck. Resetting the hidden choice between probes invalidates a fixed-secret proof. |

## Route audit

**What would it cost to reconstruct a solution when the visible ruler never distinguishes the alternatives?** This combines the [Last Light](../puzzles/sacrifice.md#many-choices-inside-a-compulsory-passage) construction with the error model of [Crosscheck](../puzzles/tactile.md). It is a new deduction under the following protocol.

A keeper privately chooses one shortest ordinary index walk of Last Light and records the buttons' positions at every completed beat. The investigator knows the tracks and the full height word. A probe asks whether one named button was at one named local index at a specified beat. Repeat probes are allowed. The keeper may invert at most one answer in the entire session. Identify the chosen walk with certainty. Charge one per probe. The archive is an explicit rule of this game.

Let E = (n−1)·3^(n−2) for n ≥ 2. The **exact worst-case costs are 4E+1 adaptive and 6E preset**. With reliable replies both cost 2E.

### Why these prices are exact

The ordinary shortest walks all have one height word and the same block boundaries. Each of E independent choices occurs when a length-three follower spends five beats in its block. Measure its offset from the side where it enters, even for a downward transit.

| Backward step | Six offsets including entry | At 0 after beat 2 | At 3 after beat 3 |
|---|---|---|---|
| Second | 0 1 0 1 2 3 | Yes | No |
| Third | 0 1 2 1 2 3 | No | No |
| Fourth | 0 1 2 3 2 3 | No | Yes |

Every nonconstant probe is one of these 2E binary tests or its complement. Only beats two and three vary and each probe reads one follower. The all-middle walk has normalized answers all zero. Changing just one ternary choice can flip any one of the 2E bits alone. Thus reliable identification needs every test in the worst case.

For a preset plan every test must occur at least three times. Otherwise the all-middle walk and its corresponding single-bit neighbor differ in at most two answers, so one inversion per possible world can give a common transcript. Triple repetition attains the bound.

For adaptive play, ask every test twice. On disagreement ask that test once more. There can be at most one disagreement, so 4E+1 suffices. For necessity, follow the all-zero truthful branch. Each bit must be tested twice or a single-bit neighbor could mimic that branch. At the last of these second tests, no earlier than probe 4E, return a one instead. Both the all-middle walk lying now and its neighbor lying on the first test of this bit remain possible. At least one further question is necessary.

### More than one wrong reply

With at most t inversions and m = 2E elementary tests, the exact costs are **m(t+1)+t adaptive** and **m(2t+1) preset**. The preset argument uses distance 2t+1. Adaptively repeat each test until one answer has appeared t+1 times. Every other reply used up an inversion, adding at most t probes in total.

For the matching lower bound, follow the all-zero branch until just before the last test type receives its (t+1)th query. Such a query is necessary to rule out that single-bit neighbor. At least m(t+1)−1 answers have already been given. For the next t probes answer according to the neighbor. It could have lied t times earlier, while the all-middle walk could have lied at most t times now. Both remain possible throughout. At least one more query is needed.

### Reproduction and physical trial

Enumerate all shortest predecessors in the equal-height graph. For each beat, button and index form the set of matching walks. Discard constant sets and identify each remaining set with its complement. For each route run the two plans with no inversion and then one inversion at every eligible probe. An adaptive third copy can only be reached after the inversion has been spent. Check that transcripts for different routes are disjoint.

| Tracks | Shortest walks | Height words | Binary tests up to complement | Adaptive transcripts | Preset transcripts |
|---:|---:|---:|---:|---:|---:|
| 2 | 3 | 1 | 2 | 15 | 21 |
| 3 | 729 | 1 | 12 | 18,225 | 26,973 |

These are in-memory enumeration results. For a two-player paper trial use the 51-beat two-track route. The keeper secretly selects one of the three B walks in the block beginning after beat 23. Ask whether **B was at index 9 at beat 25** and whether **B was at index 6 at beat 26**. Four replies plus a possible tiebreak suffice. To challenge the claim, allow a single probe to read several followers together, or admit longer routes. Either change invalidates the reduction to the table.
