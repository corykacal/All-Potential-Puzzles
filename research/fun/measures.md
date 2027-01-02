# Ten numbers to compute from a puzzle's map of positions

**Compute the shortest solution first, and keep another number only if it separates designs of equal length.** Then look for one step that every solution needs and that looks wrong, false leads that end soon, and a low chance of winning by careless play. No formula here predicts fun. The numbers choose which designs deserve a trial with people.

Labels: [measured], [designer], [reviews], [opinion]. [opinion] marks our own rule, untested on people.

## Setup for the program

- A **state** holds everything that can change later play. Merge states that differ only by swapping identical parts.
- A **move** takes one part from one resting place to another, any distance. Print this unit beside every result.
- N(v) is the set of different states one move from v, without v. Goal states T have no moves out.
- Keep the states reachable from the start s: n states, m moves between them.
- d(v) is the fewest moves from v to T, by breadth-first search backward from T. If T cannot be reached, d(v) is infinite and v is **dead**. e(v) is the fewest moves from s.
- **On-route** states are S = {v : e(v) + d(v) = d(s)}.
- **Choices** c(u,v), after arriving at v from u, are N(v) without u. If that is empty and u is in N(v), then c = {u}. If it is still empty, the player is stuck. At the start, c = N(s).
- The **cue** h(v) is a whole number a person can see, smaller when the goal looks nearer, such as blockers in front of the exit or parts not yet home. Fix it before seeing results. Without an honest cue, print "none" for 2b, 4, 7 and 8, never 0.
- [X] is 1 if X is true, else 0.

## The recommended table

| # | Number | Exact rule | Edge cases | Cost |
|---|---|---|---|---|
| 1 | Length D | d(s) | Reject 0 and infinity | n + m |
| 2 | Wandering W | From live v, go to live w in N(v) with weight d(v) + 25·[d(w) < d(v)] + C·[h(w) < h(v)], divided by the sum of weights. W(v) = 1 + sum of chance × W(w), and W(T) = 0. Report W(s) for 2a (C = 0) and 2b (C = 25) | Dead states get weight 0. Above about 200,000 states, average 1,000 simulated runs | One sparse linear system |
| 3 | Choice bits | Walk at random, evenly over c(u,v). G(k) is the chance of having reached T within k moves. Bits = −log2 G(D) | 0 means a forced corridor. A stuck walk never arrives | D·m |
| 4 | Backward steps | best(T) = 0. best(v) = least of [h(w) > h(v)] + best(w) over w in N(v) with d(w) = d(v) − 1. Report best(s) | A tie costs 0 | n + m |
| 5 | Part switches | Label each move by the part held. Fewest label changes between consecutive moves over all solutions of any length, by 0-1 search on (state, last label). 5b: relabel the parts as two groups whose sizes differ by at most one, and take the least over all such splits | First move costs 0. One moving part: "none". 5b only for 4 to 10 parts | parts × m, per split |
| 6 | Gates, stages | A **gate** is a move that every solution uses. Delete each move of one shortest solution in turn and test whether T is still reachable. Number the gates in order, gi = (ui → vi), i = 1 to k, and put v0 = s. Region i is the live states reachable from vi without using gate i + 1 and without entering an earlier region. Stages = regions with 2 or more states | No gate: one region | D·m |
| 7 | Aha share | Using 2b, share i = (W(v(i−1)) − W(vi)) / W(s). The **aha step** is the gate with the largest share among gates with h(vi) ≥ h(ui), if that share is at least 1/3 | None passes: "no single aha". Shares plus W(vk)/W(s) sum to 1 | 2b and 6 |
| 8 | False leads | For u in S but not T, take each v in N(u) outside S with h(v) ≤ h(u). Search from v through states x outside S with d(x) ≥ d(u), never raising h. It is a **false lead** if the lowest h found is below h(u). Depth = moves from u to the nearest state with that h. Let f(u) = 1 if u has one. Report the sum of f(u)·P(u)·Q(u) / Q(s), where P and Q count shortest routes from s to u and from u to T, and the greatest depth | Dead states count, with d infinite. Flag the lead as fatal if v is dead | at most n·m |
| 9 | Careless play | The walk of 3 with k = 10·D. Luck = G(k). Trap risk = chance of being stuck or dead at k | All moves reversible: trap risk 0 | k·m |
| 10 | Fresh starts | List states with finite d ≥ D/2 and no neighbour, in either direction, of larger finite d. Sort by d, largest first. Give each one fixed shortest solution. Keep a state if that solution shares less than half of its moves with each one kept before. Count those kept | Fix a move order for ties. Merge symmetric starts. Count only starts a player can set up | (number listed)²·D |

Numbers 1, 2a, 4, 5 and 5b are published, and 3 adapts a published one. The cue weight in 2b and all of 6 to 10 are [opinion]. In 3, the limit of D moves matters: on a reversible map an unlimited walk always arrives, so the bits would be 0.

**Test for the program.** Six states joined by reversible moves s–a, a–b, b–t, a–x, x–y. Part Q makes a–b and part P the rest. Cue: s 3, a 2, b 3, x 1, y 1, t 0. We get D 3, W 3.401 and 7.586, 1 bit, 1 backward step, 2 switches, 3 gates, 1 stage, shares 0.132, 0.443, 0.425, aha step a→b, 1 false lead of depth 1, luck 0.998, 1 fresh start. If a→x and x→y become one-way, luck and trap risk are both 0.5 and there is no single aha.

## Three definitions in words

- **Aha step.** The one necessary move that ends the longest stretch of wandering and shows no visible progress when made.
- **False lead.** A branch where things keep looking as good or better while the player is never closer than at the fork.
- **How long it stays interesting.** Before the first solve, use W. After it, a player replays from memory, so use the part switches plus one as the number of chunks to recall, and fresh starts as the supply of new problems. [opinion]

## How well these matched people

| Number | Evidence |
|---|---|
| 2a | [Jarušek and Pelánek 2011](https://cdn.aaai.org/ocs/2518/2518-11200-1-PB.pdf): rank correlation with solving time 0.90 on 45 Rush Hour boards, 0.61 on 35 Sokoban levels, 0.49 on 40 Replacement puzzles. Length alone gave 0.90, 0.41 and 0.21. [measured] |
| 2b | Adding a cue raised Sokoban to 0.73. The paper does not print its cue weight. [measured] |
| 4, 5 | [Their Sokoban report](https://www.fi.muni.cz/adaptivelearning/documents/sokoban.pdf), nearly 300 people, 35 levels with four boxes: backward steps 0.69, box switches 0.74, two-group switches 0.82, length 0.47. Number of states gave −0.07. [measured] |
| 4 | [Van Kreveld, Löffler and Mutser](https://ics-websites.science.uu.nl/docs/vakken/mscip/assignments/CIG2015-AutomatedPuzzleDifficultyEstimation.pdf), 57 people, 80 levels of Move: backward steps tracked ratings best. [measured] |
| 4, against | [Bockholt and Zweig](https://aalab.cs.rptu.de/gruppe/Former%20Members/bockholt/PDFs/Bockholt_WhyIsThisSoHard.pdf), 74 people, 24 Rush Hour boards: only length tracked ratings. Backward steps, branching and number of states did not. No coefficients are printed. [measured] |
| 3 | [Chen, White and Sturtevant](https://ojs.aaai.org/index.php/AIIDE/article/download/27499/27272/31550), 104 puzzles in the style of The Witness: 0.57 with votes, against 0.47 for solution length. [A later version](https://webdocs.cs.ualberta.ca/~nathanst/papers/shen24information.pdf), which 3 follows, gets 0.56. Votes show liking, not time. [measured] |
| 6 | [Correa and others](https://pmc.ncbi.nlm.nih.gov/articles/PMC10234566), 806 people on 30 maps of eight places: the subgoals people chose followed how many shortest routes pass through a place. [measured] |
| 9 | In the Sokoban report 73.8% of states were dead, yet people spent 14.5% of their time there. So count the risk of entering, not the number of dead states. [measured], conclusion [opinion] |
| 7, 8, 10 | We found no study that tested them. |
| Number of states | [Sturtevant on Fling!](https://webdocs.cs.ualberta.ca/~nathanst/papers/BFS-design.pdf), 35 levels from one play-through: the number of reachable states rose with level order for most levels, but not steadily. No player ratings or coefficient are given. [measured] on levels, not people |

The Sokoban report used the median time of successful attempts only, so people who gave up are missing. Its length figure (0.47) also differs from the 0.41 in the 2011 paper on a set of the same size.

### Fun and quitting

- Sokoban features barely explain enjoyment. [Chu, Zheng and Fan](https://journalpub.escholarship.org/cognitivesciencesociety/article/49291/galley/37252/download) report adjusted R² of 0.099 for votes on 442 online puzzles, and 0.073 in a lab study of 250 adults and 24 puzzles. Other people's ratings predict far better. [measured]
- The two halves of that paper disagree. Online, liking peaked near a 73% completion rate. In the lab, harder puzzles were simply liked less (rank correlation −0.95 between rated difficulty and enjoyment), and lab enjoyment did not match online votes (−0.03). [measured]
- In [Angry Birds Dream Blast](https://arxiv.org/pdf/2008.12937), 168 levels and 95,266 players, pass rate had a rank correlation of −0.586 with quitting before finishing the level, but only −0.144 with quitting overall. [measured]

### Burrs and packing puzzles

- For a burr, let the goal be "first piece out". D is then the burr's level. [Coffin](https://puzzleworld.org/PuzzlingWorld/chap05.htm) describes one as needing "five separate shifts" to release the first piece. [designer]
- Coffin's difficulty index is the number of combinations of pieces divided by the number of solutions. He also names a burr with 24 apparent solutions of which one can be assembled. Count such finished shapes that cannot be built as false leads. [designer], last sentence [opinion]

## How far this carries to printed puzzles

Nearly all of this evidence comes from screen puzzles where every position is visible and every legal move is easy. Printed parts add friction, hidden parts and moves that are hard to find, and none of the ten numbers sees those. Use them to compare designs of one family, not to predict minutes. [opinion]

## What this changes for a designer

1. Print D and its move unit first. Use another number only to separate designs of equal D. [measured] on Rush Hour, [opinion] elsewhere
2. At equal D, try the design with more part switches and a larger W. [measured] on 35 Sokoban levels only
3. Do not call a puzzle hard because it has many states or many dead states. [measured] on Sokoban and Rush Hour
4. Look for one aha step with a share of at least 1/3. [opinion]
5. Keep false leads short enough to recognise, about five moves, and avoid fatal ones that give no sign. [opinion]
6. Reject a design whose luck is above 0.05. [opinion]
7. Choose the final design by asking players, including those who quit. [measured] that puzzle features alone explain little

## What we still do not know

- Whether any of these numbers predicts time or fun on a printed puzzle.
- Whether the aha share, false leads, luck or fresh starts match what people feel. All their cut-offs are guesses.
- Whether backward steps help outside box-pushing puzzles, since the Sokoban and Rush Hour studies disagree.

## Partial work

**How the test values were made.** All were computed by running [measures_test.py](../../lab/test_fun_measures.py). W of 7.586 was also solved by hand. The same code lists every loop-free route on 2,060 random maps of 4 to 9 states, and rules 3, 4, 6 and 7 gave no mismatch. That test covers only the definitions, not people. Rules 5, 8, 9 and 10 have no independent check beyond the small examples. The code does not merge symmetric states and has no simulation for large maps.

**A limit the code showed.** Tower of Hanoi with three discs and the 2 by 3 sliding-tile board have no gate at all, so 6 and 7 say nothing about them. On the sliding board, a false lead by our rule can be 36 moves deep, because the cue stays level for long stretches. A tighter rule may be needed.

**How each source was read.** Every linked paper was read through an automatic summary of its full text that returned numbers and short quotes, not page by page. Check a number against the paper before printing it elsewhere. Correa and others was cut off before its last part. In Van Kreveld and others the correlation figure was unreadable, so no coefficient is given.

**Opened but refused, or found and not opened.** None of these supports a claim above.

- Kartal, Sohre and Guy, [Sokoban levels by tree search](https://motion.cs.umn.edu/r/sokoban-pcg/): the paper was refused. Its project page claims "a high correlation between increasing puzzle scores and perceived difficulty" and gives no number.
- [Ashlock and Schonfeld on Sokoban boards](https://gpbib.cs.ucl.ac.uk/gp-html/Ashlock_2010_cec.html): title only. By its title it grades boards with an evolutionary program.
- [Dubey and others on aha moments as prediction errors](https://collaborate.princeton.edu/en/publications/aha-moments-correspond-to-metacognitive-prediction-errors/): title only. It is the best place to test rule 7 against what people feel.
- [Pizlo and Li on the 15-puzzle](https://link.springer.com/article/10.3758/BF03193214), [Gudmundsson and others on automatic playtesting](https://www.Gwern.net/doc/reinforcement-learning/imitation-learning/2018-gudmundsson.pdf), and [Sturtevant and others on small changes to Snakebird levels](https://webdocs.cs.ualberta.ca/~nathanst/papers/sturtevant2020incremental.pdf): found, not read.
- Not covered: Cut the Rope, newer Tower of London and Tower of Hanoi studies, and studies of people solving packing puzzles.
