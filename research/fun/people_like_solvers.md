# Simulated players with short memories

**Draft.** The search for sources stopped early. The specification is complete and was run on four small puzzles. Several key papers were not opened, and they are listed under [Partial work](#partial-work).

Run three simple players on every generated puzzle before anyone prints it: a wanderer, an improver and a planner. Compare them with each other instead of trusting one number. If the wanderer wins quickly, there is no puzzle. If the improver wins at once, following the obvious cue is enough. If the planner wins and the other two struggle, thinking ahead pays. [opinion] None of the three has been checked against people with a printed puzzle in hand.

Labels: [measured] a study with people or counted data, [designer] a named expert, [reviews] what buyers write, [opinion] our own inference. "Our run" means a computer run with no people in it. No designer or buyer sources were used here. Papers marked "full text, by extraction" were read through a tool that pulls out answers from the page, so check a number in the paper before quoting it.

## Specification

Inputs are `start`, `moves(s)` giving pairs (move, next state), `goal(s)`, and optionally `progress(s)`, where larger looks better. Progress must be something the player can see, not the true distance to the goal. States must be comparable and storable in a set.

### The shared loop

    attempt(P, choose, budget, patience=30, h0=0.002, h1=0.05):
      s = start; last = []; seen = {s}; best = progress(s)
      n = stale = undo = 0; prev = none; quit_at = none
      loop:
        if goal(s): end "solved"
        if moves(s) is empty: end "dead end"
        if n >= budget: end "budget"
        hazard = h0 + (h1 if stale >= patience else 0)
        if quit_at is none and random() < hazard: quit_at = n
        t = choose(s, moves(s), last)
        if t == prev: undo += 1
        append s to last; prev = s; s = t; n += 1
        gain = s not in seen, or progress(s) > best
        add s to seen; best = max(best, progress(s))
        stale = 0 if gain else stale + 1

The run goes on after `quit_at`. One run therefore answers two questions: could this player solve it, and would they have given up first? Use `budget = max(100, 20 * shortest)`. Without a progress score, `gain` means only "a new state".

### Shared memory step

    fresh(options, last, K=3, notice=0.9):
      drop each option whose result is in the last K states,
        but keep it with chance 1 - notice (the player failed to recognise it)
      return what is left, or all options if nothing is left

`last` holds the states before the current one, so K = 1 only blocks an immediate undo.

### 1. Wanderer

    wanderer(s, options, last, lapse=0.05):
      with chance lapse: return any option at random
      return a random member of fresh(options, last)

### 2. Improver

    improver(s, options, last, lapse=0.05):
      with chance lapse: return any option at random
      return the member of fresh(options, last) with the largest progress,
        ties broken at random

It always takes the best fresh move, even if that move looks worse than staying. It needs `progress`. Without one it is the wanderer, so skip it.

### 3. Limited planner

    planner(s, options, last, depth=5, stop=0.1, miss=0.2,
            noise=1.0, scale=1.0, lapse=0.05):
      with chance lapse: return any option at random
      value(x) = infinity if goal(x), else progress(x)/scale + normal(0, noise)
      known = {s} and the last K states
      leaves = one leaf (value, depth 1, state, first move) per fresh option
      add those states to known
      repeat:
        if a leaf is a goal, or no leaf has depth < depth: leave the loop
        with chance stop: leave the loop
        L = the open leaf with the largest value
        children = results of moves from L not in known,
                   each overlooked with chance miss
        add children to known
        replace L by its children, or close L if it has none
      return the first move of the leaf with the largest value

Each leaf's noisy value is drawn once. Without a progress score, use 0, and the planner then wins only by seeing the goal. Set `scale` to the change in progress that one good move usually makes, because `noise` has no meaning without it.

### Which defaults are fitted

| Setting | Default | Status |
| --- | --- | --- |
| miss | 0.2 | Borrowed from a fit to people. Drop rates were about 0.16 to 0.24 across sessions in four-in-a-row. There a *feature of the position* is dropped. Here a *move* is dropped, so the transfer is a guess. |
| depth | 5 | Borrowed. Fitted players had average planning depths of about 4 to 6. That depth was an outcome of the model and not a hard limit. |
| noise | 1.0 | A fixed unit in the same model. It matters only relative to `scale`, which is a guess. |
| stop | 0.1 | Guess. The published model has such a chance, but we did not find its fitted value. |
| lapse | 0.05 | Guess. The published model has a lapse rate, but we did not find its fitted value. |
| K, notice | 3, 0.9 | Guess. |
| patience, h0, h1 | 30, 0.002, 0.05 | Guess. Only the direction has support. |
| budget | 20 times shortest | Guess. |

### What to report

Use at least 500 runs per player with fixed random seeds.

1. Share solved within the budget, and share solved before `quit_at`. Count every run that started.
2. Median moves over all runs. If fewer than half solve, write "over budget". Do not average only the winners.
3. Shortest length and number of reachable states, with the move unit stated.
4. Share of moves that undo the previous one, and number of distinct states seen.
5. The states where runs quit, hit a dead end or circle most. These are the places to redesign.
6. The same results at K = 1, 3 and 7. If the ranking of puzzles changes, the ranking rests on a guess, so say so.

## The pseudocode was run

Our run, no people: 500 runs for each cell, budget as above. Each cell gives the share solved, then the median moves.

| Puzzle | Shortest | Random | Wanderer | Improver | Planner |
| --- | --- | --- | --- | --- | --- |
| Jugs 8, 5, 3 to 4, 4, 0 | 7 | 0.03, over 140 | 0.14, over 140 | 0.07, over 140 | 1.00, 20 |
| Tower of Hanoi, 3 discs | 7 | 0.64, 96 | 0.97, 38 | 0.99, 20 | 1.00, 14 |
| Tower of Hanoi, 4 discs | 15 | 0.26, over 300 | 0.75, 162 | 0.54, 260 | 0.96, 80 |
| One easy Rush Hour board | 8 | 0.08, over 160 | 0.08, over 160 | 0.92, 59 | 0.96, 49 |

Progress was discs on the last peg, closeness of the jug contents to the goal, and cars blocking the exit.

Memory length is the setting to worry about. In our run with a cap of 2000 moves, the wanderer's median on the jugs was 1552 at K = 1, 587 at K = 3 and 48 at K = 7. On the Rush Hour board it stayed between about 890 and 1120 for every K from 1 to 12. Memory matters most where a small puzzle keeps sending the player back to the same few states. [opinion]

An improver with no memory and no lapse gets caught forever on a false peak. That makes it a cheap detector of the [forced reversals](../background/human.md) in which the visible cue has to get worse. [opinion]

## The models behind it

### Random walk with a pull to the goal

- **Rule.** From state s with true distance d(s), score each next state d(s), plus a bonus B if it is closer to the goal. Choose in proportion to score. Far away the walk is nearly random, and near the goal it is direct. B = 0 is a pure random walk.
- **Value.** B near 25 was best on all three puzzles.
- **Match.** [measured] Over 45 Rush Hour, 35 Sokoban and 40 Replacement levels, the rank correlation with human time was 0.90, 0.61 and 0.49. Shortest length alone gave 0.90, 0.41 and 0.21. For Sokoban, a version using a visible estimate of distance reached 0.73. ([Jarušek and Pelánek](https://cdn.aaai.org/ocs/2518/2518-11200-1-PB.pdf), full text, by extraction.)
- **Limit.** The authors present it as an engineering model and not as human thought. It also knows the true distance. They mention avoiding loops as an extension but did not test it.

### Four-in-a-row, the best tested planner

- **Rule.** Score a position by weighted features plus noise. Expand the most promising line first. Cut moves that fall more than a threshold below the best. Stop after each step with a fixed chance. Overlook each feature with a fixed chance. Sometimes move at random. There are ten parameters.
- **Values.** [measured] Planning depth was about 4 to 6. In 30 people over five sessions, depth lay between about 5 and 6 and rose by 0.255 a session. The drop rate lay between about 0.16 and 0.24 and fell by 0.012 a session.
- **Match.** [measured] It predicted 40.8% of held-out moves for 40 people. Its link with response times was weaker, at 0.35. ([van Opheusden and others 2023](https://www.cns.nyu.edu/malab/static/files/publications/2023_Opheusden,Kuperwajs,Galbiati,BnayaLi,Ma.pdf), full text, by extraction.)
- A later methods paper uses noise 1, threshold 5 and drop rate 0.2 to generate test data. These are example values and not shown to be fits. ([van Opheusden, Acerbi and Ma](https://arxiv.org/pdf/2001.03985), most of the text, by extraction. The appendix with the fixed weights was not reached.) Our planner leaves out the threshold.
- **Limit.** This is a game against an opponent, on a screen, with everything visible.

### Rush Hour, working backward from what blocks you

- **Rule.** Start from "the target car must leave". List the moves that would clear it, then what blocks those moves, and so on. At each level stop with chance γ and move at random. Otherwise split the chance evenly over the branches. A move at depth d gets weight (1 − γ)^d.
- **Value.** [measured] γ averaged 0.07, with a standard deviation of 0.025, across 42 people and 70 puzzles. It is not the same quantity as our `stop`.
- **Match.** [measured] About 80% of moves far from the goal, and 90% near it, lay in this tree. It beat a simpler rival model clearly. An added lapse rate gave no sufficient improvement. ([Backward reasoning through AND/OR trees](https://pmc.ncbi.nlm.nih.gov/articles/PMC11872137/), full text, by extraction.)
- **For a designer.** People follow the chain "this is stuck because of that". It needs a list of what blocks each move, so our three players, which see only states and moves, cannot do it. A fourth player that can is the best next addition. [opinion]

[Human.md](../background/human.md) already covers a later paper by Olieslagers and Ma, in which a planning model did not reliably beat shortest length for whole puzzles.

### Water jugs and river crossings

- **Rule.** Atwood and Polson's model picks one move at a time by how much closer it looks, with limited memory for visited states, and with no planning of sequences or subgoals. Our improver is a simplified relative of it. ([summary page](https://scispace.com/papers/a-process-model-for-water-jug-problems-uk56qfdv28), one-sentence summary only. The role of memory is taken from the next source.)
- The river-crossing extension has three stages, with memory assumptions and a check for illegal moves. Its authors say it accounts for four versions of the problem. ([Jeffries and others 1977](https://researchdiscovery.drexel.edu/esploro/outputs/journalArticle/A-process-model-for-Missionaries-Cannibals-and/991021868114204721), abstract only.)
- **Disagreement.** [measured] A later test of its assumed order of noticing moves found no significant differences, and reports that the model did not carry to the larger problem without extra assumptions. ([Schmalhofer and Polson 1986](https://epub.uni-regensburg.de/13639/1/ubr06084_ocr.pdf), full text, by extraction.)
- We found no fitted values for either model.

### Planning as a cost worth paying

- **Rule.** Each look ahead costs a fixed amount. Keep looking while the expected gain is larger. The rivals were 48 mixes of search order and stopping rule, with a lapse rate of at least 0.01.
- **Match.** [measured] In four experiments with 95, 298, 291 and 93 people analysed, the cost-based model predicted clicks better than simple rules, sometimes only after adding a bias toward searching forward. Best-first search was the closest simple rival in the first experiment. ([Callaway and others 2022](https://cocosci.dreamhosters.com/papers/callawayrationaluse.pdf), full text, by extraction. Individual fitted values were not in the text we saw.)
- **Limit.** People clicked to reveal numbers on a small map. Nothing had to be discovered by hand. It supports searching best first, as our planner does. [opinion]

### Giving up

- [measured] With unsolvable water jar problems in three experiments, people worked longer when told that a solution was likelier and when the problem had more states. ([Payne and Duggan 2011](https://researchportal.bath.ac.uk/en/publications/giving-up-problem-solving/), abstract only.) Our rule resets patience at each new state, so it should also last longer in larger puzzles. That is a match in direction only. [opinion]
- [measured] In 86 Rush Hour players, errors, restarts and surrender were more likely far from the goal, with more moves available and after an error. No sizes are given. ([Li, Bnaya and Ma 2019](https://escholarship.org/content/qt2nx113qk/qt2nx113qk.pdf?t=sgis1a), a published abstract.) Our rule leaves out distance and number of moves.
- A Sokoban study of 250 people did not report quitting rates, so it sets no value here. Its finding on enjoyment is in [human.md](../background/human.md). ([Chu, Zheng and Fan 2025](https://journalpub.escholarship.org/cognitivesciencesociety/article/49291/galley/37252/download), full text, by extraction.)

### Playtesting by simulation

- **Rule.** A trained player gives a difficulty for each level. Then 2,000 simulated people, each with their own skill, persistence and boredom, play through. They leave when attempts exceed persistence, or from boredom.
- **Match.** [measured] On 168 levels of a mobile game and 95,266 players, this cut the squared error for quitting from 0.00013 to 0.00008. It did not improve predicted pass rates, 0.0232 against 0.0224. Fitted values were not reported. ([Predicting Game Difficulty and Churn Without Players](https://arxiv.org/pdf/2008.12937), full text, by extraction.)
- **For a designer.** People differ. Draw `patience` and `miss` afresh for each run instead of using one average player. [opinion]

## How far this carries to printed puzzles

All of this evidence comes from screens or abstract tasks, where every legal move is known. A printed puzzle adds finding out what can move, grip, friction, hidden parts and accidental motion. Tilting, rolling and dial puzzles were not tested at all. Use the players to reject and compare designs, and never to promise a solving time. [opinion]

## What this changes for a designer

1. Reject a design if the wanderer solves more than half its runs within five times the shortest length. The cut-off is a guess. [opinion]
2. Prefer designs where the planner's solve share is well above the improver's. [opinion]
3. Report shortest length beside every simulated result. It tied the guided walk on Rush Hour and lost to it on two other puzzles. [measured]
4. Give the players only progress that a person can see. [opinion]
5. Make the cause of each block visible, because Rush Hour players mostly work backward from what is in the way. [measured] for Rush Hour, [opinion] for prints.
6. Look at the states where runs quit or circle, and change the puzzle there. [opinion]
7. Repeat with K = 1, 3 and 7, and do not trust a ranking that changes. [opinion]

## What we still do not know

- Whether any of these players ranks printed puzzles as people do.
- How many recent states a person recognises on a physical puzzle.
- How long people persist with an object in hand, and what makes them put it down.
- Whether handling lengthens all puzzles equally or changes their order.

## Partial work

**Unfinished**

- Tower of Hanoi: no model of human play was read, so there is no rule, fitted value or match to report. Our Hanoi runs are not compared with people.
- Chess: nothing was read.
- Sokoban: there is only the guided walk and the enjoyment study. No move-by-move player model was found.
- No setting here was fitted by us, and the planner's simplifications were not tested against human moves.
- The test program was scratch work and is not saved. The pseudocode above is enough to rebuild it.

**Not opened, in order of value**

1. [Olieslagers and Ma](https://doi.org/10.1371/journal.pcbi.1014945), PLOS Computational Biology. The page could not be loaded. It should give the rule and values of a planner that works forward on Rush Hour and Tower of London.
2. Atwood and Polson 1976, [doi 10.1016/0010-0285(76)90023-2](https://doi.org/10.1016/0010-0285(76)90023-2), and the follow-up by [Atwood, Masson and Polson 1980](https://researchdiscovery.drexel.edu/esploro/outputs/journalArticle/Further-explorations-with-a-process-model/991021868114604721). These should give memory size and the chance of recognising an old state, which would replace our guesses for K and notice.
3. [van Opheusden's thesis](https://www.cns.nyu.edu/malab/static/files/publications/2019%20Van%20Opheusden%20PhD%20thesis.pdf) and the [2017 paper](https://www.cns.nyu.edu/malab/static/files/publications/2017%20Van%20Opheusden%20Galbiati%20Bnaya%20Li%20Ma.pdf), for fitted stop and lapse rates.
4. [Simon and Reed 1976](https://scispace.com/papers/modeling-strategy-shifts-in-a-problem-solving-task-48o1wuil8a), on shifts of strategy in river crossing.
5. [Anderson and Douglass, Tower of Hanoi](https://data.zhenzhi.com/details/1/864301146), on the cost of recalling goals.
6. [Predicting Game Engagement and Difficulty Using AI Players](https://arxiv.org/pdf/2107.12061) and [Human-Like Playtesting with Deep Learning](https://www.gwern.net/doc/reinforcement-learning/imitation-learning/2018-gudmundsson.pdf), for playtesting.
7. [No Plan, Yet Human](https://arxiv.org/pdf/2605.16514), which by its title argues that a reactive model predicts planning failures on a clinical task.
