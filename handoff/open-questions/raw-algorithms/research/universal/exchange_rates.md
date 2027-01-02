# Exchange rates between kinds of puzzles

**Kinds of puzzles can be changed into each other, but not freely. Three facts set the prices.**

1. **If moves can be undone, nothing ever has to be blocked.** Every maze is a box of buttons that work in every position. The number of buttons is the greatest number of doors of a room, and the box has one position for every door.
2. **Reversible parts can imitate one-way moves as long as one can get back in several moves, and the price can be exponential.** "Climb one rung or fall to the floor" with $n$ rungs has $n+1$ positions. Two reversible buttons need exactly $2^n$.
3. **Parts, places and rules trade by one law.** If rules look at $w$ parts at a time, the parts times the places per part must be about the $w$-th root of the square of the number of positions, and that is enough.

Some directions have no price at all. Free dials cannot play a maze with two long rings, a ring on a rope cannot go around any tour, pegs cannot play anything with a way back, and a tilting tray cannot be a one-way ring.

## Words

A puzzle has positions, moves, a start and goals. $N$ is the number of positions, $\Delta$ the greatest number of moves at one position. A box *plays* a puzzle by a reading, which names a position of the puzzle for every position of the box. Start reads as start, and a position of the box is a goal exactly when its reading is.

* **Exact copy**: the reading is one to one.
* **Fair**: every move of the box reads as a move, and from every position of the box every move of the puzzle is one move away. Lengths of solutions and dead ends stay.
* **Stretched**: the box may also make steps that do not change the reading, and every move of the puzzle can be made after some such steps. Lengths are lost.

A button is **reversible** if it is possible in every position and no two positions lead to the same one. Dials, twisty puzzles and rings of discs have such buttons. A press is **idle** if it changes nothing.

## The table

What each family can be. "All" means every finite puzzle in which each move can be undone by one move. N is the number of positions to be played.

| Family | Fair | Stretched | Price | Cannot, and why |
|---|---|---|---|---|
| 1 Marker in a maze | all, exact copy | all | $N$ rooms, and no fewer | One-way moves need one-way doors. With them every finite puzzle is an exact copy |
| 2 Bars, rules on pairs | open which | all: `arrow_board`, `one_maze`, `straight_bars` | bars times places between $N$ and $24N$ (`bars_times_places`) | One-way moves (`one_way_moves`). Two places per bar: only puzzles whose rings shrink (`two_piece_iff`) |
| 3 Plates and rods, rules on three | open which. With rules on $2\Delta$ switches all (Theorem 6) | all: `plates_on_rods`, `universal_box` | $N^{2/3}$ plates up to a factor (Theorem 4). Counting the rods too, about $N^2/\log N$ | One-way moves. With one latch every finite puzzle (`OneLatch`) |
| 4 Buttons that always work and can be undone | exactly the puzzles in which every move can be taken back by further moves (Theorem 2) | the same | $\Delta$ buttons. Positions: one per move if moves are undone by one move, up to $N\Delta^{N-1}$ otherwise | A point of no return, in any number of steps |
| 5 Free dials, free switches, Lights Out | part of the next column | without rings of 3 or 4: exactly the puzzles with at most one ring (Theorem 5) | two dials of at most $2N+O(1)$ clicks for trees | Two long rings, because presses can be exchanged |
| 6 Tilting tray, round marbles | only if after each move there is one that the next move takes back (Theorem 3) | on marked pads every directed puzzle with at most two moves in and two out (research/tilt/tilt_three.md) | exactly three tilts per move, and three can be necessary | A one-way ring, fairly. A flat tray offers at most three moves after a tilt |
| 7 Pegs and jumps | exactly the puzzles in which no play returns | the same | one peg per branch of the tree of plays and one more. At least the longest play plus one | Any way back, because every jump removes a peg |
| 8 Equal counters and one hole | all, exact copy | all | $N-1$ counters | One-way moves |
| 9 Packing, pieces only must not overlap | part of the next column | only puzzles whose rings shrink (`two_piece_iff`) | shortest solution is the number of pieces that differ | A ring of five or more |
| 10 Ring on a rope that is pulled in | exactly the trees (proofs/ThickRope.lean `ring_on_rope`) | not treated | one ring | Any round tour. Cords of fixed length are bars with wedges (proofs/OneCord.lean) |

Two remarks. In `two_piece_iff` all positions of the box with one reading are joined by unseen steps. Without that demand finitely many kinds of rings may remain, by the proof of Theorem 5, and a ring of five or more is still impossible. On a tray the stops between two pads have no name, and there the player may already be committed to one of the next pads.

In the second table the row plays the column. "Exact" is an exact copy, "no" means that some puzzle of the column is impossible.

| Player | all reversible (1, 2, 3, 8) | one-way, can be taken back (4) | no play returns (7) | trees (10) | free dials (5) |
|---|---|---|---|---|---|
| 1 maze | exact | no, exact with one-way doors | no, exact with one-way doors | exact | exact |
| 2 bars, 3 plates | stretched | no, stretched with a latch | no, stretched with a latch | stretched | stretched |
| 4 buttons | fair | fair | no | fair | exact |
| 5 free dials | no | no | no | stretched | exact |
| 6 tray, two moves in and out | on pads | on pads | on pads | on pads | on pads |
| 7 pegs | no | no | fair | no | no |
| 8 counters | exact | no | no | exact | exact |
| 10 ring on a rope | no | no | no | fair | no |

So mazes, counters with a hole, and buttons play everything reversible fairly, and bars and plates play it stretched. All prices are polynomial in $N$. Measured in parts the families are not equal. A box with $n$ bars of three places can have a shortest solution of $2(2^n-1)$ moves (`rings_length`). A fair transformation keeps the distance to the goal, so every fair maze for it has at least $2^{n+1}-1$ rooms, and pegs need at least as many pegs. That gap cannot be avoided.

## What is proved

The proofs are in [Proofs of the exchange rates](exchange_rates_proofs.md). $\Delta$ is the greatest number of moves at one position and $E$ the number of pairs of joined positions.

**Theorem 1. Buttons.** *(Lean-accepted for reversible buttons: `buttons_exact`. Knobs and self-undoing buttons: written, and checked on all connected graphs with at most five positions.)* Let each move be undone by one move, and let every position have a move. The least numbers of buttons are

| Button | every position once, idle presses allowed | fair, no press idle | positions then |
|---|---|---|---|
| reversible | $\Delta$ | $\Delta$ | $2E$ |
| knob, turned either way | $\min_J\max_p\frac12(\deg p+\deg_Jp)$ | $\lceil\Delta/2\rceil$ | $2E$ |
| its own undo | $\Delta$ or $\Delta+1$ (Vizing) | $\Delta$ | $4E$ |

Here $J$ runs over the sets of pairs that meet exactly the positions of odd degree an odd number of times. For a tree this gives $\Delta$ knobs.

*The walker's buttons.* A position of the box is a room together with the door by which you came in. Button $b$ says: count $b$ doors on, going round, and go out there. It always works, it always moves you, and it can be undone. So Vizing's extra button and the extra knobs of a tree are only the price of showing every position once. *Example:* a corridor of three rooms is a dial with four clicks that read 1, 2, 3, 2. A hub with $m$ dead-end rooms needs $2m=2E$ positions with any number of such buttons.

All positions of a twisty puzzle look alike. That is no obstacle either: the box with one position for each element of the group that its buttons generate plays the same puzzle with the same buttons. Only the reading tells positions apart.

**Theorem 2. One-way moves from reversible buttons.**

* *(a) Lean-accepted, `undoable_buttons_iff`.* A finite puzzle is fairly a finite box of reversible buttons if and only if every move can be taken back by further moves.
* *(b) Written, and checked on random puzzles with up to six positions.* Let every position be reachable from every other, with between one and $k$ moves each. Then $k$ reversible buttons, every press a move, are enough on at most $Nk^{N-1}$ positions. If every position has exactly $k$ moves and all are named, the least number of positions is the weight $W$: the sum of the least positive whole numbers with $k\,w(q)=\sum_{p\to q}w(p)$.
* *(c) Lean-accepted, `reset_price`, `reset_price_idle`, `reset_exact`.* **The price of a reset.** On the ladder with $n$ rungs one may climb one rung (at the top: stay) or drop to the floor. A box of $k$ reversible buttons, every press a move, that is fairly this ladder has at least $(k/(k-1))^n$ positions. For $k=2$ the least number is exactly $2^n$. If idle presses are allowed the bound is $(k/(k-1))^{n-1}$.

*Example.* Put $n$ two-faced discs in a ring with a gate. Button 0 turns the ring by one place. Button 1 does the same and flips the disc at the gate. Read the number of white discs in a row behind the gate. One press always adds one, the other always gives zero. With every position shown once the ladder needs $n$ reversible buttons. So one has two buttons and $2^n$ positions, or $n$ buttons and $n+1$ positions.

**Theorem 3. Tilting.** *(Lean-accepted from two laws of trays: `tray_returns`, `ring_gap`. The laws are written and were tested on 3000 random trays.)* If a puzzle is fairly a tray with round marbles of one cell each, then after every move $p\to q$ there is a $q'$ with $q\to q'\to q$. So no one-way ring of three or more positions is a tray, while one reversible button is. *Example:* tilt right, left, right. The third tilt gives what the first gave.

**Theorem 4. The law of parts, places and rules.** *(Written. The machines were explored completely for random puzzles with up to seven positions, $w$ from 3 to 6 and $c=2$.)* Let $P$ parts with at most $c$ places each, rules on at most $w$ parts at a time, and one reading for all puzzles play every reversible puzzle on $N$ named positions, stretched, when only the rules are changed. Then
$$(Pc)^w\ \ge\ \tfrac12N(N-1).$$
For every $w\ge3$ and every $c$ from 2 to $2\lceil N^{2/w}\rceil$ there are such machines with $Pc\le C_wN^{2/w}$. For $w=2$ the law is `bars_times_places`, with at least three places on a bar. For $w=3$ and $c=2$ the lower bound is `puzzles_need_pieces` in proofs/SwitchCount.lean.

*Example.* For all mazes with a million rooms, rules on three plates ask for about 10 000 plates up to a constant factor, rules on four for about 1000, rules on six for about 100. If every rule counts as a part, the gain is gone: the worst case is about $N^2/\log N$ for every fixed $w$, by `puzzles_need_rules` and by Lupanov's circuits with `small_machine`.

**Theorem 5. Free dials.** *(Written. The maps were checked on random trees with up to 11 rooms and on rings with up to five further rooms.)* Let a finite box have reversible buttons whose presses can be exchanged, like free dials, free switches or Lights Out. If it plays a connected reversible puzzle without rings of three or four positions, fairly or stretched, then this puzzle has at most one ring. Conversely two free dials play every connected reversible puzzle with at most one ring, stretched. *Example:* no Lights Out board and no bank of dials plays the dodecahedron as a maze of 20 rooms, whatever is printed on it.

**Theorem 6. No unseen steps.** *(Written, and checked on all connected graphs with at most five positions.)* Every connected reversible puzzle is fairly a set of $E$ two-place switches with nothing hidden and rules on at most $2\Delta$ of them. *Example:* a flap in every doorway. A setting is legal when at most one room besides the start has an odd number of flipped flaps, and that is the room where you are.

**Pegs and counters.** *(Written, and two peg trees computed.)* On boards of holes with lines of three, pegs are fairly exactly the finite puzzles in which no play returns. One empty hole among $N-1$ equal counters on the floor plan of a maze is an exact copy of the maze.

## What was known

* Every finite connected graph with the same even number $2d$ of moves everywhere is a graph of $d$ reversible buttons and their reverses: Gross 1977, read through [Up to a double cover, every regular connected graph is isomorphic to a Schreier graph](https://arxiv.org/pdf/2010.06431), which adds that for odd numbers a perfect matching is needed (Lemma 8) and that a double cover always works (Proposition 1).
* Counting doors from the door of arrival is the rule of exploration sequences of Koucký, and that they can be run backward is known: [Faster treasure hunt and better strongly universal exploration sequences](https://arxiv.org/pdf/1204.5442), whose definition was read. That this makes every graph, also with unequal numbers of doors, a box of reversible buttons on its arcs is a short step from there.
* Splitting into tours and matchings: [Petersen](https://en.wikipedia.org/wiki/2-factor_theorem), [König and Vizing](https://en.wikipedia.org/wiki/Edge_coloring).
* The weight $W$ for two moves per position is from Friedman's work on [the road coloring problem](https://www.cs.ubc.ca/~jf/pubs/web_stuff/roadmap.pdf). He does not interpret it as the size of a box of permutations.
* Shannon's counting and Lupanov's circuits, see the header of proofs/SwitchCount.lean. Auxiliary variables of bounded clauses: [The CNF encoding complexity of Boolean functions](https://arxiv.org/pdf/2611.05614) treats numbers of clauses, not numbers of switches with connected hidden settings.

No earlier result was found for the price of a reset, the law for $w\ge3$ with unseen steps kept connected, the tray gap and the exact class of free dials. Searches covered Schreier graphs, exploration sequences, road coloring, reversible automata, resolving maps of shifts, colorings of hypercubes and the library.

## Open

1. Which trees are fairly played by free switches or free dials? Corridors and hubs are. For a hub with three dead-end corridors of two rooms four switches fail.
2. Which reversible puzzles are fairly played by bars with rules on pairs?
3. Can every connected one-way puzzle on $N$ positions be played by reversible buttons that move only polynomially many *pieces*? The ring of discs has $2^n$ positions but only $n$ discs.
4. What is the largest weight $W$ on $N$ positions with two moves each? It lies between $2^N-1$ and $N2^{N-1}$.
