# Which solver number predicts what players find hard?

Status of this page: unfinished. The player data and the comparison with the presets stand. The plan for a player trial and most of the Lean file are missing.

**Grade by the shortest length. On 70 Rush Hour boards it ranks human effort at 0.86, and neither the number of group switches nor the guided random walk adds anything to it.** On 25 Tower of London problems it reaches 0.92 and again nothing is added. On 24 Sokoban levels of similar length every number is weak, between 0.33 and 0.40, and 24 levels are too few to separate them.

| Study | Puzzles | Players | Length | Switches | Piece changes | Guided walk |
|---|---:|---:|---:|---:|---:|---:|
| Rush Hour, Olieslagers and Ma | 70 | 28 to 39 each | 0.86 | 0.69 | 0.86 | 0.78 |
| Tower of London, same source | 25 | 477 each | 0.92 | 0.44 | 0.92 | 0.91 |
| Sokoban, Chu, Zheng and Fan | 24 | 81 to 87 each | 0.38 | 0.37 | 0.40 | 0.33 |

Entries are rank correlations with effort, which is the mean rank of the puzzle among each player's own puzzles by solving time, with unfinished ones last. Status: computed with `lab/player_data.py` from the public files.

## A larger set of Sokoban levels

The same source lists levels from a website with the number of visitors who solved each. We kept the levels with at most five boxes and thirty floor cells whose state graph has at most 60,000 states. That leaves 257. Here the human number is only the share of visitors who finished, so it is weaker evidence than a timed experiment, and levels differ in who tries them.

| Number | Rank correlation with failing | Added once the length is known |
|---|---:|---:|
| Pushes (length) | 0.52 | |
| All steps of the walker | 0.61 | 0.38 |
| Changes from one box to another | 0.54 | 0.33 |
| Guided walk | 0.56 | 0.23 |
| Unguided walk | 0.52 | 0.31 |

So on Sokoban, where different levels of the same length can look very different, piece changes and the walk do add something. This agrees in direction with the published result of Jarusek and Pelanek. Status: `computed`, one run.

## The website's own presets

For 40 to 80 puzzles of each family the program compared the four levels of one seed.

| Family | Does a harder level have a larger length? | And a larger guided walk? | And more group switches? |
|---|---|---|---|
| Sliders, Ferry, Breakwater, Tilt, Roll, Loop, Quilt, Key Bunch | always | always | often equal, sometimes fewer |
| Dials | 29 of 30 steps | 29 of 30 steps | always |
| Stopper | never smaller, but equal in 11 of 60 steps | smaller in 15 of 60 steps | equal in 59 of 60 steps |

Group switches cannot grade Tilt or Roll, where every move takes hold of the same thing. In Quilt they fall from Easy to Medium in every seed. Stopper is the one family whose levels are doubtful: in a quarter of the steps the harder level has the shorter guided walk. Status: `computed` with [difficulty.js](../../lab/difficulty.js), [difficulty.py](../../lab/difficulty.py) and [compare_presets.py](../../lab/compare_presets.py).

## Advice for a generator

Grade by shortest length. Print the guided walk beside it and look again at any pair of levels where the two disagree. Do not grade by group switches. For Stopper choose the levels so that length and walk both rise.

A player trial would tell the two numbers apart best on pairs of Stopper puzzles with equal length and very different walks. That plan still has to be written down with seeds and numbers of players.

## What Lean checks

An unfinished file `GuidedWalk.lean` proves that the equations of the guided walk have at most one solution (`unique`). Status: `Lean-accepted` for this statement only. That length, switches and walk can vary independently of each other, and the bound that the program prints for its error, are still `unchecked`.

## Limits

No data for printed sliding, tilting, rolling or dial puzzles was found. Everything about players here is from screen puzzles.
