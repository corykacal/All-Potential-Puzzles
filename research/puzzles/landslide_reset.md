# Landslide | When tipping into one corner resets the tray

The tray of [Landslide](../../lab/landslide/README.md) holds loose bars that each slide in one row (across bars) or one column (uprights). A tip to the left, right, back or front moves every bar of that direction until it stops. A reset is a fixed list of tips that brings the bars from every legal laying to the same one. This note says when a tray has a reset, how short it is, and when a start can never be lost.

**State of the work.** Proved on paper: everything marked *proof*. Checked by computer: everything marked *check*, with [the program](../../lab/landslide/quick_reset.js) and [its test](../../lab/landslide/test_quick_reset.js). Open, in this order: the run over all 152,100 fillings of the 6 by 6 tray, the invariants of any handling, a family with a long reset.

## Model

The tray has H rows and W columns, row 0 at the back and column 0 at the left. Nothing is fixed. A laying puts every bar on whole cells of its lane without overlap. L, R, B, F are the full tips. The coin covers one cell, moves in both directions and leaves at the right end of the front row. For the corner left back let S be the set of layings that neither L nor B moves, and likewise for the other three corners.

## Corner theorem

**Proof.** *Pull towards two neighbouring sides, in any order and any mix, also half-way, until nothing moves. The result lies in S. So if S has one member, every laying ends there, and (L,B) repeated is a reset. If S has two members, no list of L and B is a reset.*

Each pull lowers the sum of all places, so it ends, and it ends where neither side moves anything. A member of S is not changed by L or B, so two members never meet. The bars may also start between cells: at a stop an across bar touches the wall, an upright, whose edge lies on a whole column, or an across bar of its own row that is itself stopped. So every stopped bar lies on whole cells.

This answers the question which trays have the short rhythm left, back, left, back: exactly those with one laying at rest in that corner. The player need not even count tips. It is enough to hold the corner down and shake until nothing moves.

**Proof.** *Let R rows hold across bars and C columns hold uprights. Then min(R, C) + 1 rounds of (L,B) settle every laying, whichever of the two comes first.*

Let tip number T of L,B,L,B,... move a bar, T at least 3. Take the first bar of its lane that moves. It was stopped after tip T-2, and what stopped it was a crossing bar that moved away at tip T-1. Follow this back to tip 2. If an across bar in row r moves at tip T, the upright that had stopped it covered row r, so the first moving bar of that column stood at row r or behind, and the across bar that had stopped this one lies in a row behind r. So the rows of the moving across bars fall strictly on the way back, and by the same argument the columns of the moving uprights do too. Tips 2, 4, ... give at most C columns and tips 3, 5, ... at most R rows, so T is at most 2C+1 and at most 2R+2.

## Exact test for any reset

**Proof.** *Take any corner. A reset exists exactly when (1) the layings that tips reach from S have only one group that no tip leaves, and (2) one chosen member of S in this group can be merged by some list with each other member of S in it.*

The rounds of the corner bring every laying into S and change no member of S. Two groups can never meet, and a pair that no list merges rules out a reset. Otherwise start with the rounds. Lead every laying outside the group into it. Then repeat: lead one laying to the chosen member, do the rounds, merge a second one with it, do the rounds. The number of layings falls each time.

That pairs decide whether a reset exists is known for every automaton ([Eppstein 1990](https://doi.org/10.1137/0219033), who credits Natarajan). New here is only that the few layings at rest in one corner are enough.

## A start that is never lost

**Proof.** *Side tips can free the coin from every position they reach exactly when the exit is the only group that no tip leaves.* A position without a way out leads into a closed group without the exit. A search in depth first order completes such a group first, so a bad tray shows itself early.

**Proof.** *Side tips can free the coin from every position exactly when they can free it from every position at rest in one corner.* Every other position leads to one of these, or to the exit, by the two sides of this corner. The same holds for the positions that any handling reaches from a given start.

## Check

On random trays of 3 to 6 rows and columns the program agrees with a list of all layings, with tips taken from the rules of the game and with a search over all pairs: every single tip, the members of S in all four corners with and without the coin, the number of rounds, and whether a reset exists. Each reset list was tried on every laying.

## What is known

- David Eppstein, *Reset sequences for monotonic automata*, SIAM Journal on Computing 19 (1990) 500-510, [doi](https://doi.org/10.1137/0219033). One part on a tilted tray. Its fast method needs moves that keep the cyclic order of all states. Layings of several bars have no such order, so only the test by pairs carries over.
- Fekete and others, *Tilt Automata*, 2026, [arXiv 2603.02796](https://arxiv.org/abs/2603.02796). Single cells in a fixed maze that merge when they meet. Reset and drain are decided by pairs of cells. Our bars do not merge, block each other, and form the walls themselves, so one state is a whole laying.
- Balanza-Martinez and others, *Hierarchical shape construction and complexity for slidable polyominoes under uniform external forces*, 2020, [text](https://par.nsf.gov/servlets/purl/10179110). Tiles of any size under the same tips, with fixed walls. The part that was read is about building shapes and about how hard questions on one given start are, not about a reset from an unknown start.
