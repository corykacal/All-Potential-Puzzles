# What has Lean checked about bars that collide in pairs?

**Lean confirms the least number of hidden bars behind $k\ge3$ plain switches that forbid only "all off". It is $2k/3$, rounded up. Lean also confirms that a row of $k$ bars with at most four positions forbids the same with nothing hidden, for every $k$.** A plain switch has two positions. A third result is the number of switch changes that a token needs on a board for any graph. The puzzles are described in [two fit, three never do](two_fit.md), [arrows that cannot all be wrong](or_bars.md) and [two hidden bars for every three switches](hidden_two_thirds.md). This page says which statements the computer has checked and where the checking stops.

## Try a price on paper

Draw three houses in a row. Give each house an upper and a lower lamp. In each row at least one lamp stays on. A lit upper lamp and a lit lower lamp must always belong to the same house or to neighbors. The token stands at a house when just the two lamps of this house are on.

Move the token from house 1 to house 3 by switching one lamp at a time. Going house by house takes eight switches. Six are enough. Switch upper 2 on, upper 1 off, lower 3 on, lower 1 off, upper 3 on and upper 2 off. One row jumps over the middle house while the other row stands on it.

On every graph the least number of switches between different houses at distance $d$ is $2d+2$. This is the theorem `board_distance`. Our first guess was four switches per step. That is right for neighbors and too much for all other pairs.

## The model

A machine is a family of bars. Bar $i$ stands at one of the positions $0,1,\ldots,n_i$. For each pair of bars a rule says which two positions may occur together. A pose is legal when all these rules hold. A step moves one bar by one position from a legal pose to a legal pose. Some bars are visible, and their tracks are divided into off and on positions.

A machine is **exact** for a set of allowed settings when

1. every legal pose shows an allowed setting,
2. for each allowed setting the legal poses that show it exist and are connected by steps that keep the setting,
3. every single change between two allowed settings is possible in some pose that shows the first.

From every legal pose of an exact machine the player can make exactly the plays of the rule (`Exact.project`, `Exact.lift`). Every price list for switch changes has the same least value on the machine as on paper (`Exact.cheapest`).

## The theorems

| Statement | Lean name | File |
|---|---|---|
| For $k\ge3$ plain switches and $m$ hidden bars, exactness for "at least one is on" implies $2k\le3m$. The pair rules and the hidden tracks are arbitrary. | `two_thirds` | [HiddenThirds](../../proofs/HiddenThirds.lean) |
| The machine with two teams is exact for $2\le m\le k\le m+\lfloor m/2\rfloor$. No bar has more than six positions. Hence the least $m$ is $\lceil2k/3\rceil$ for every $k\ge3$. | `arms_exact`, `arms_short`, `least_hidden` | [HiddenTeams](../../proofs/HiddenTeams.lean) |
| The arrow chain on $k\ge1$ visible bars is exact for the same rule. For $k\ge2$ it has $4k-4$ positions, and no bar has more than four. | `arrows_exact`, `arrows_positions`, `arrows_short` | [ArrowChain](../../proofs/ArrowChain.lean) |
| Bars with 2, 3 and 3 positions suffice for three. If two of three bars have at most two positions, no pair rules suffice, however long the third track is. | `orThree_exact`, `two_short_bars` | [PairGates](../../proofs/PairGates.lean) |
| With three positions on every bar, $k\ge3$ inputs and $k-3$ hidden bars suffice. | `relay_exact` | PairGates |
| Every set of settings of finitely many plain switches has an exact machine with finitely many hidden bars. | `every_rule` | [PairSwitches](../../proofs/PairSwitches.lean) |
| The board with lamps needs $2d+2$ switches between different houses at distance $d$. | `board_distance` | [PairBoard](../../proofs/PairBoard.lean) |
| For every graph on $n\ge1$ houses this board is an exact machine of $2n$ bars with at most four positions and nothing hidden. | `arrow_board`, `arrow_board_price` | [ArrowBoard](../../proofs/ArrowBoard.lean) |

## How the two thirds count runs

The argument is the one in [the note](hidden_two_thirds.md#fewer-hidden-bars-never-work), arranged as a matching. Each hidden bar carries three tokens, one for each end of its track and a spare one. `Frame.two` shows that every switch owns two tokens. `Frame.owner` shows that no token has two owners. Hence $2k\le3m$.

A switch owns each end that it blocks beyond the reach of the other switches. If it blocks only one end, it also owns the spare token of that bar. If two such switches block the two ends of one bar, the lower one receives an end of another bar instead, and nobody else uses that end. A third switch is needed to find it.

Real machines enter through a single lemma, `exact_frame`. It lists seven facts about the poses of the hidden bars. One of them says that a bar passes through every position between two poses of a connected set. That is true on a straight track and false on a circle.

For the matching machine the main lemma is `rearrange`. While nobody in one team stands at E, the other team can be rearranged in any way. It goes to E completely and then plays the way to the wanted arrangement backward.

## Where the checking stops

* The least number of hidden bars is settled only for switches with exactly two positions and hidden bars on straight tracks. On a circular track the bound fails. A dial with three positions, each blocked by one switch while that switch is off, serves three switches.
* The general kit behind `every_rule` is not economical. For one condition on $k$ switches it uses $3k-7$ hidden bars.
* The number of studs, the limits for three positions per bar and the loops that change nothing are not formalized.
* A step moves one bar by one position. Lean does not treat simultaneous motion, real shapes, play in the joints or friction. Nothing has been printed or played.

## Reproduce

The Lean files need version 4.12 and no library.

~~~console
python -B lab/check_station.py --quiet --only PairGates HiddenThirds ArrowChain HiddenTeams PairBoard ArrowBoard PairSwitches
~~~

The command reports the number of theorems and the axioms of each file. Every theorem depends only on the axioms propext, Classical.choice and Quot.sound.

~~~console
python -B lab/pair_gates_lean.py
python -B lab/pair_gates_lean.py --switches 3 --houses 5
~~~

This program copies the definitions of both machines from the Lean files and lists all poses for up to six switches. It also finds the least number of switches on the board for every labeled graph with up to five houses. It is a check of the definitions. The proofs do not use it.
