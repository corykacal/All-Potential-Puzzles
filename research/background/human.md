# What makes a puzzle hard, satisfying or worth learning?

**In Ferry, the only forward slide at one point fills the entire space the player is trying to clear.** A solver sees progress. A person watching the empty cells disappear might undo the slide. We can prove the first statement, locate the exact decision and test the second statement with a controlled change to the tray.

This note separates deductions from the [model contract](model_contract.md), evidence from other puzzles and proposed playtests. No players have been tested on these designs. The aim is to discover mechanisms that invite different kinds of reasoning and to find out which survive physical handling.

## A forced reversal in Ferry

Use the viable [Ferry](../puzzles/ferry.md) packing after lifting P. Charge one slide per piece per cell, with fixed orientations. Let **h** count occupied cells of P's five-cell arrival berth, shown as stars below. Let **d** be the exact remaining slide distance. Coordinates start at the upper left, with x increasing rightward and y downward.

    Berth     Start     After 5   After 6
    .....     OO..A     LLOOA     LLOOA
    .....     OO..A     L.OOA     L.OOA
    *....     LLT.A     L.T.A     LT..A
    **...     LDTTB     D.TTB     DTT.B
    **...     LDTBB     D.TBB     DT.BB
              h = 5     h = 3     h = 5
              d = 16    d = 11    d = 10

**Every successful solution must cross from the third diagram to the fourth, even with unlimited detours.** Every shortest solution begins O→ O→ L↑ L↑ D← T←. After five slides there are just two legal moves. D→ undoes the previous slide and leaves h at 3. T← raises h to 5. Under the non-undo convention in [search design](search_design.md), that decision contributes zero bits of choice.

### A 25-position proof of the forced slide

The table describes a set containing the start with just one way out. Use the fixed shapes in the start diagram. Each two-digit entry xy is the top-left corner of a piece's bounding rectangle, even for B where that corner is empty. Take one entry from each piece column in a row and discard overlaps. The last column counts undirected unit slides staying in the same row, broken down by piece.

| Set | O | A | B | T | L | D | Fits | Internal slides |
|---|---|---|---|---|---|---|---:|---|
| U | 00 10 20 | 30 40 | 33 | 22 | 02 | 13 | 5 | O 3, A 2 |
| V | 20 | 40 | 33 | 22 | 00 01 | 03 11 12 13 | 6 | L 2, D 4 |
| W | 00 10 | 40 41 42 | 22 23 33 | 20 21 30 | 02 | 13 23 | 14 | O 1, A 6, B 5, T 5, D 1 |

To check closure, shift each piece one cell in each cardinal direction and reject collisions or overhang. The only slides leaving their own row are the following and their reverses where both ends are in the table.

- U to V by L↑ with O at 20 and A at 40.
- U to W by T↑ from the start.
- V to the outside by T← with L at 00 and D at 03, exactly the two positions shown above.

As checks, W has eight fits with T at 20, four at 21 and two at 30. The three sets together have 31 internal undirected edges and one outgoing edge, giving 63 legal directed slides from the 25 positions. L covers (0,2) throughout the set, so the arrival berth is never empty. The outgoing edge is mandatory. The shortest approach must shift O right twice before entering V, then raise L again before moving D left. This gives the unique five-slide approach. The [16-slide solution](../puzzles/ferry.md) attains it. Replacing any longer approach by this one proves the common opening for all optima.

The proof assumes the viable start and unit slides. Finding that start among 66 departure packings is a separate problem.

### Turn the observation into a search criterion

Pick a progress cue visible to a player, with smaller values looking better. For a route through states s₀,…,sₙ measure the largest loss since the best value seen so far.

    R(route) = max over i of [h(sᵢ) − min over j ≤ i of h(sⱼ)]
    R(k)     = minimum R(route) over successes costing at most d(start) + k

For Ferry, **R(k) = 2 for every k ≥ 0**. The mandatory crossing proves the lower bound. The [16-slide witness](../puzzles/ferry.md) attains it with occupancies 5, 5, 5, 4, 3, 3, 5, 5, 5, 5, 5, 4, 3, 2, 2, 1, 0.

For a finite graph, test a proposed limit r by carrying the running minimum b, initialized to h(start). Reject a successor with h above b + r. Otherwise update b to the lesser of b and the new h. The retained paths are exactly those with R at most r by induction on prefixes. Find the cheapest retained success and compare with the budget. If even unrestricted cost fails for r = 0, every solution must at some point worsen the cue. A useful search pair shares length and choice counts but differs on this test. Record the cue and its scale. Changing the display can change the interpretation while leaving the graph intact.

## Evidence for separating the measures

| Finding | Consequence for discovery |
|---|---|
| [Kotovsky, Hayes and Simon, Tower of Hanoi](https://www.sciencedirect.com/science/article/pii/001002858590009X) reported a 16-fold difference in average solution time across some isomorphic versions. [Kotovsky and Simon, Chinese Rings](https://iiif.library.cmu.edu/file/Simon_box00069_fld05305_bdl0001_doc0001/Simon_box00069_fld05305_bdl0001_doc0001.pdf) found that almost nobody solved their physical task unaided within two hours. Most solved discrete versions in much less time, despite the same linear abstract search space. | Time the discovery of how to make a move. A long forced path can still pose a serious problem of manipulation or representation. |
| In [Kaller et al.'s three-move Tower of London tasks](https://www.sciencedirect.com/science/article/pii/S092664100400103X), goal ambiguity, subgoal generation and suboptimal alternatives affected planning time. [Carder et al.](https://doi.org/10.1080/02724980343000864) found effects of alternatives and how many intervening moves delayed placement of a disc. Their participants judged demonstrated moves. | Match shortest length and vary the delay until an apparently costly action pays off. Choosing an action unaided deserves its own test. |
| [Jarušek and Pelánek, Tables 1–2](https://cdn.aaai.org/ocs/2518/2518-11200-1-PB.pdf) reported Spearman correlations between shortest path and human solving time of 0.90 for 45 Rush Hour levels, 0.41 for 35 Sokoban levels and 0.21 for 40 Replacement levels. | Keep shortest length as a baseline. Rank correlations from particular online levels give no universal conversion to minutes, abandonment or enjoyment. |
| [Olieslagers and Ma, Fig. 8](https://doi.org/10.1371/journal.pcbi.1014945) compared a model of simulated futures to human moves. Their Rush Hour criterion for a counterintuitive move includes increasing exact distance. Their Tower of London criterion counts more beads out of place. For whole puzzles the model did not reliably improve on shortest length (Fig. 9B). | Explicitly distinguish an apparent setback from an exact one. Ferry's sixth slide illustrates the difference. Predict choices on unseen boards before attributing a planning process to players. |

For a fully observed deterministic move u → v with cost c and finite distances, **c + d(v) − d(u)** is nonnegative. Summing it along a completed route gives total cost minus optimum by cancellation. Report a transition to an unwinnable state separately. A probe can be informative, and reversals can be deliberate. On [hidden mechanisms](hidden_state.md) compare the chosen command's worst successor value over the possible states with the current guaranteed value. A lucky guess on one hidden start is weak evidence for a strategy.

## Insight, learning and physical exploration

[Knoblich et al.](https://www.kognition.uni-koeln.de/literature/Knoblich_etal_1999.pdf) tested four experiments on matchstick arithmetic. Difficulty and transfer patterns supported the idea that people sometimes have to relax an assumed restriction or break apart a familiar grouping. In [False Twin](../puzzles/false_twin.md) test the converse grouping problem. Will someone try joining two subassemblies? Log first pair formation, first attempted pair-to-pair motion and first completed assembly separately. A cradle that stabilizes two pieces may also reveal the strategy. Compare a neutral support and an explicit grouping hint separately. Show the isolated ideal fit as a diagram.

In [Danek and Wiley's magic-trick study](https://www.frontiersin.org/journals/psychology/articles/10.3389/fpsyg.2016.02077/full), 417 of 1,124 incorrect explanations received insight ratings above the mean for correct explanations. Ask whether an idea arrived suddenly, what changed and how certain the player felt. Record the answer before revealing correctness when possible. Check the proposed rule against a fresh case. For [Breakwater](../puzzles/breakwater.md), ask the player to predict the effect of removing a different post. One failed attempt to escape with the large puck leaves confinement unproven.

Distinguish **replay**, **retention** after an agreed delay and **transfer** to an unseen instance. [Gick and Holyoak](https://reasoninglab.psych.ucla.edu/wp-content/uploads/sites/273/2021/04/Gick_Holyoak1983_SchemaInduction.pdf) found that comparing two analogous stories helped people extract a common principle. In a separate [randomized study of 180 participants](https://www.sciencedirect.com/science/article/pii/S0959475221000554), mechanical reasoning practice with and without physical execution produced similar gains on spatial visualization measures. These studies motivate a test of transfer across [embodiments](embodiments.md). They leave transfer on these puzzles open.

Train one group on two short sets of synchronized tracks and invite comparison. Give another equal practice without the comparison prompt. Test both on a new profile in a different medium whose solution differs from either training sequence. Include untrained players to estimate baseline performance. Record spontaneous success before an analogy hint, then assisted success. To isolate the medium effect, also test a fresh profile in the original medium with assignments reversed across groups.

## Access and aesthetics

[Bolesnikov, Kang and Girouard](https://cil.csit.carleton.ca/b/wp-content/uploads/2022/01/TEI22-TabletopGameAccessibility.pdf) interviewed 15 blind and low-vision tabletop players. Barriers included indistinguishable pieces and difficulty locating elements by touch. [Heron et al.](https://link.springer.com/article/10.1007/s40869-018-0057-8) offer a broader heuristic review across visual, motor, cognitive and other demands. Use those questions with players who rely on different cues and grips. A checklist alone cannot demonstrate accessibility.

- **Read and recover.** Try redundant shape, high contrast, texture and a fixed orientation marker. Check whether someone can inspect, pause, resume and reset without displacing pieces. Offer rules in accessible text and a separate practice object.
- **Operate.** Try a stable base, broad low-force controls, one-handed operation and a rest position between actions. Time a demonstrated legal motion separately from solving. Record regrips, slips, required simultaneous holds and discomfort. Stop at discomfort. [Yildirim et al.](https://cbmm.mit.edu/sites/default/files/publications/Physical%20problem%20solving%20Joint%20planning%20with%20symbolic%2C%20geometric%2C%20and%20dynamic%20constraints%2C%20Yildirim%20et%20al.%2C%202017.pdf) found that stability mattered to predictions of one- versus two-handed block handling.
- **Audit the clues.** In Night Crossing, a tactile signal at stop 2 could duplicate the aperture. A click on a blocked stroke gives different information. Compare feedback for every command and possible starting state, including timing and resistance. Treat a change to the observation rules as a new variant. In a [checkpoint mission](../tracks/interaction_search.md), matching a binary signal suffices only when the original view actually exposes just that bit.

Before handling, ask how inviting the object looks. After play ask about comfort and enjoyment separately. After a common explanation ask how elegant the solution seems and record who discovered it independently. [Hekkert et al.](https://research.vu.nl/en/publications/most-advanced-yet-acceptable-typicality-and-novelty-as-joint-pred/) found that perceived novelty and how typical a product seemed jointly predicted preference. [Johnson and Steinerberger](https://purehost.bath.ac.uk/ws/portalfiles/portal/191924388/Johnson_Steinerberger_in_press.pdf) found that clarity, elegance and profundity tracked judgments of mathematical beauty. How these judgments carry over to physical puzzles remains open.

[Chu, Zheng and Fan](https://cogtoolslab.github.io/pdf/chu_cogsci_2025.pdf) found opposite associations in a 250-person Sokoban study. Fewer moves accompanied greater enjoyment on successful attempts, while more moves accompanied greater enjoyment on unsuccessful ones. Ask everyone, including those who quit. Persistence alone cannot distinguish curiosity from frustration.

## A first controlled playtest

**Prediction.** Making Ferry's arrival outline more prominent increases immediate undos at the forced reversal. This is a hypothesis. A strong outline might instead help players reason about the full opening.

1. **Pilot the hardware.** Replay both legal actions from the fifth position under each display. Check friction, sightlines and unintended group motion. Change only outline prominence outside the contact surfaces. Keep a readable target reference in both conditions. Verify participants can locate the berth.
2. **Isolate the decision.** Randomly assign fresh players to one display each. Show the same five-slide prelude and stop at the diagrammed state. Give the ordinary goal with no warning about the reversal. Record first completed slide, latency, failed attempts and no move by a prespecified cutoff. Primary outcome is the fraction of all starters choosing D→ first by that cutoff. Report T← and no move alongside it.
3. **Test the whole puzzle separately.** Use a fresh group starting from the viable packing. Report how many encounter the decision and their first action there. Selecting only players who reach it can bias display comparisons. A further free-packing group tests discovery of the viable start. Set the unaided interval in advance. Offer scripted hints afterward and record earlier help requests.
4. **Protect the measurement.** Obtain consent for any recording, minimize stored data and allow stopping. Use silent timed trials and an immediate retrospective interview. [Fox, Ericsson and Best's 94-study meta-analysis](https://pubmed.ncbi.nlm.nih.gov/21090887/) found that concurrent reporting tended to lengthen trials and directed explanation could change performance. Independently code a sample of ambiguous actions and report disagreements.

Keep an anonymous attempt record with puzzle version, hardware, presentation, prior exposure, assistance, time limit and end reason. For each event retain time, before and after state when observable, intended control if known, actual motion, available clue, reset or hint. Mark unknowns. For [Ferry](../puzzles/ferry.md) retain unit slides and glides separately. For [tracks](../tracks/interaction_search.md) retain beats, dial turns and clue readings.

Report counts, proportions and uncertainty. For unaided completion by a common deadline, keep all starters in the denominator and distinguish quit, hint, timeout, access barrier and mechanical fault. Show time among finishers as a conditional result. For time-to-event comparisons, a fixed study cutoff can right-censor unresolved attempts. A quit or first hint ends the chance of unaided success in that attempt. Treat those as [competing events](https://www.ahajournals.org/doi/10.1161/circulationaha.115.017719).

Before using a descriptor to rank new designs, specify the smallest difference worth detecting and sample across players **and** layouts. [Westfall, Kenny and Judd](https://pubmed.ncbi.nlm.nih.gov/25111580/) explain the power limits when both vary. Compare a length-only prediction to one adding the cue reversal, delay and observed choices available at prediction time. Hold out whole layout families and new players. If the added features fail there, retain them as structural descriptions and report the failed prediction.
