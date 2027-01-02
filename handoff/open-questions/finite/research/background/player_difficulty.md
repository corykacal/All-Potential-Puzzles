# Which solver number predicts what players find hard?

Status of this page: first version, unfinished. The player data and the program stand. The comparison with the presets, the Lean file and the trial plan are being added.

**Grade by the shortest length. On 70 Rush Hour boards it ranks human effort at 0.86, and neither the number of group switches nor the guided random walk adds anything to it.** On 25 Tower of London problems it reaches 0.92 and again nothing is added. On 24 Sokoban levels of similar length every number is weak, between 0.33 and 0.40, and 24 levels are too few to separate them.

| Study | Puzzles | Players | Length | Switches | Piece changes | Guided walk |
|---|---:|---:|---:|---:|---:|---:|
| Rush Hour, Olieslagers and Ma | 70 | 28 to 39 each | 0.86 | 0.69 | 0.86 | 0.78 |
| Tower of London, same source | 25 | 477 each | 0.92 | 0.44 | 0.92 | 0.91 |
| Sokoban, Chu, Zheng and Fan | 24 | 81 to 87 each | 0.38 | 0.37 | 0.40 | 0.33 |

Entries are rank correlations with effort, which is the mean rank of the puzzle among each player's own puzzles by solving time, with unfinished ones last. Status: computed with `lab/player_data.py` from the public files.
