# One handle and one hidden dial for each piece

**Every puzzle whose pieces do not look at each other is one flat machine: a handle that moves in a small maze, and one hidden
dial for each piece. Each dial touches only the handle and no two dials ever touch. One round of the handle is one move, the least number of
rounds is the distance in the puzzle, and two plays are the same up to harmless changes exactly when they show the same moves. The Rubik's
Cube needs a handle with 13 places and 20 dials, 8 of them with 168 places and 12 with 120. All statements about plays and loops are checked by Lean for
any number of pieces.**

Permutation puzzles are of this kind, because a turn of a face takes each corner and each edge to its next place whatever the others do. Moves that are blocked
in some states are allowed too. Then the fifteen puzzle is of this kind as well, with every tile alone on its own copy of the board.

## Something to try by hand

Three dials, each with the places 1, 2, 3, and a handle with two loops, *left* and *right*. Going around a loop moves all three dials at once by this table.
A dash means that the dial blocks the loop. Going around backwards undoes the move.

| | left: 1, 2, 3 go to | right: 1, 2, 3 go to |
|---|---|---|
| Dial 1 | 2, 1, 3 | 2, -, 1 |
| Dial 2 | -, 1, 3 | 3, 1, - |
| Dial 3 | 3, -, 2 | 3, 2, 1 |

Put all dials on 1. Bring them to **2, 2, 3**.

Each dial alone gets there in one round. Any two dials together get there in one round as well: dials 1 and 2 by *left back*, dials 1 and 3 by *left*,
dials 2 and 3 by *right back*. All three together need **ten rounds**, and there is exactly one way with ten (the solution is at the end of
this page). So practice with two dials says nothing about three. A complete search of the 17 positions that can be reached shows this. To play it on paper, write
the table on a card and move three coins. To build it, use the machine below. The handle then has 5 places and the dials have 9, 11 and 11.

## The machine

A piece `p` has a finite set `F_p` of states. For each move `s` it has passages, each from one state to another. In a permutation puzzle every
state is the start of exactly one passage of `s` and the end of exactly one. In general a move may have no passage from a state, and then the
piece blocks it.

* The **handle** has a base place and two further places `one(s)` and `two(s)` for every move, joined to a triangle: base, one, two, base.
* **Dial `p`** has a place for every state, and two places `out(e)` and `into(e)` on every passage `e` from `c` to `d`, so the track runs `c`, `out(e)`, `into(e)`, `d`.
* With the handle at the base a dial may be at a state or at a place `out(e)`. At `one(s)` it may be at `out(e)` or `into(e)` for
  passages of `s` only. At `two(s)` it may be at `into(e)` for passages of `s`, or at a state.

At the base a dial can look into the passages that leave its state but cannot pass. At `one(s)` every dial is on a passage of `s` and can slide along it. At `two(s)` it can only
walk out at the far end. The two rules of a loop share exactly the place where the dial must be when the handle moves on.

**Theorem 1** (Lean, `one_handle`, `plays_words`, `rounds_distance`, `kinds_words`). Let there be finitely many pieces. A pose with the handle at the base shows a state of the puzzle, and nothing
done at the base changes it.

1. From a pose with state `x` to a pose with state `y` there is a play with the rounds `w` exactly when the sequence `w` of moves and undone moves leads from `x` to `y`.
   So a play with `k` rounds exists exactly when `k` moves suffice.
2. If no move has a choice, two plays with the same two ends are of the same kind exactly when their sequences of rounds agree after rounds that are undone at once are cancelled.

Here a round counts when the handle passes between `one(s)` and `two(s)`, with a sign for the direction. Two plays are of the same kind when one turns into the other by exchanging neighbouring independent steps and
by putting in or deleting a step followed by its reverse.

*Proof.* Draw the graph `G` of the puzzle with every move from every state as a path of three edges: the state, the move on its way, the door, the next state. Read a pose as the point of `G` that it shows. Fix the handle and the
reading. Each dial then has one central place and some places one step away from it, so the poses are a product of stars. A product of stars has no holes: pull the dials to their centers one after the other.
When the handle moves, each dial must be at a place that is allowed before and after, and there is exactly one: `out(e)` between base and `one(s)`, `into(e)` between `one(s)` and `two(s)`, the state itself between `two(s)` and
the base. So every edge of `G` is crossed in exactly one pose. These are the local conditions of `stand_in_part`, and they give the same plays, solutions and kinds of plays as `G`. In `G` a walk is straightened step by step. ∎

**Theorem 2** (written). Fill in all squares, cubes and higher cubes of independent steps with legal corners. The space of the machine is homotopy equivalent to the graph of the puzzle.

*Proof.* Over one point of `G` the filled space is a product of stars, which is contractible. While the handle moves no dial can move, because its place is forced. So no square or cube contains a step of the handle, and the space consists of the contractible
pieces over the points of `G`, joined by one edge for every edge of `G`. Shrinking the pieces gives `G`. A door that no move uses is a dead end and does not matter. ∎

So nothing that commutes in the puzzle is filled in. Turning two opposite faces of the cube in either order gives a loop of the machine that cannot be shrunk, although it is trivial as a position. To fill it one would need two handles.

## Size

The handle has `1 + 2m` places for `m` moves, and dial `p` has `|F_p|` places and two for each passage. The first plan of this machine had five places on every loop. Two are enough.

**A state that a move leaves alone needs no passage.** Allow the state itself at `one(s)`. Then the dial simply waits. The proof is unchanged, with the state as the only place of that dial over the move. (Written, and checked by program. The Lean statement has a passage for each state.)

| Puzzle | Handle | Dials | Places on all dials |
|---|---|---|---|
| Rubik's Cube, 6 faces | 13 | 8 corners with 24 + 2·72 = 168, 12 edges with 24 + 2·48 = 120 | 2784 |
| 2x2x2, one corner held, 3 faces | 7 | 7 corners with 21 + 2·36 = 93 | 651 |
| 2x2x2, free, 6 faces | 13 | 8 corners with 168 | 1344 |
| Fifteen puzzle | 49 | 16 dials with 16 + 2·24 = 64, the blank and 15 tiles | 1024 |

The cube has more than 4·10^19 positions, and machines such as `one_maze` that give each position its own place would need at least as many places. Here the sizes of the pieces are added, not multiplied.

For the fifteen puzzle take one loop for each pair of neighbouring squares `i`, `j`: the blank goes from `i` to `j`, a tile at `j` goes to `i`, a tile at `i` blocks the loop, and all other tiles wait. Each dial is a copy of the
board with three steps between neighbouring squares. The tiles never meet, and yet they cannot be at the same square because the handle does not allow it from a proper start.

**Straight bars.** By `straight_bars` every branched dial can be replaced by straight bars with at most four places, still with rules between pairs only. A dial without triangles costs one bar for each place. The dials above have no triangles. Give each
loop of the handle one more place with the rule "every dial at a state", so that it has no triangles either. The cube becomes 2784 + 19 = 2803 bars. The bars of one dial then do touch each other. Bars of different dials still do not.

### What shape a dial can have

The dials above branch at every state. They can be much simpler if the loops of the handle may be longer. Look at all states of one piece at once as tokens on the track of its dial. At each place of the handle the allowed places of the dial fall into
pieces, one around each token, and no two are neighbours. A walk of the handle moves all tokens together. So a dial is a set of tokens that slide on a track without ever standing next to each other, and the move `s` is the way in which a loop of the handle rearranges them.

**Theorem 3** (written, the constructions for the ring and the Y also checked by program). Let a dial have `n` states, one for each token.

1. A straight bar can serve as the dial exactly when the states can be put in a line so that no move changes the order of two states. For a permutation puzzle this happens only for a piece that never moves.
2. A ring can serve exactly when the states can be put in a circle so that every move keeps the circular order. In a permutation puzzle every move then turns the circle, so the piece is a counter. The dial needs at least `2n + 1` places and `2n + 1` are enough.
3. A track with one branch, a Y with `4n + 1` places, serves every dial with `n` states, whatever the moves are and however many there are. The loops of the handle get at most about `4n^2` further places.

*Proof.* Let `C1` and `C2` be two pieces of a line at one place of the handle, `C1` on the left, and let them pass to `D1` and `D2` at the next place. A point common to `C1` and `D1` is left of a point common to `C2` and `D2`, so `D1` is on the left. The order is kept. On a ring
the same argument works for three pieces and their circular order. A permutation of a finite line that keeps the order is the identity, and a permutation of a circle that keeps the circular order is a turn.

For the other direction put the states at every second place. On a line, when a move keeps the order, let the tokens that go to the right move one after the other, beginning with the rightmost, and then those that go to the left, beginning with the leftmost. Nobody is in the way. While one token
slides, the allowed places are its way and the places of the others. Between two slides the handle has a place where all tokens stand still, and one such place at the beginning and at the end of the loop, so that a way over the place of a blocked state is never mixed up with that state.
On a ring with `2n + 1` places there is one gap of three steps. The token behind the gap moves up by one, and after `2n + 1` such steps each token is where the next one was. If a move is blocked in some states, fewer tokens move and there is more room. With only `2n` places the tokens must stand at every second place at all times, and since neighbouring places
of the handle share a place for each token, no token ever moves.

On the Y take arms of `2n`, `2n - 2` and `2` places and a centre. The tokens rest at the even places of the long arm. To bring a given token to the far end, send all tokens in front of it into the second arm, the token itself into the short arm, the tokens that were behind it into the second arm, and then the token to its
goal. The others come back. Repeat for the next place. Each token is at distance two from the centre or more while another one passes. In each case the poses over one place of the handle are again products of contractible pieces, and every crossing is made in one pose, so Theorems 1 and 2 hold. ∎

So Rubik's Clock, combination locks and lamps with two states need only rings. The dials of the cube cannot be rings, because different turns of a corner do not commute. On a Y each has 97 places in place of 168 or 120, at the price of longer loops of the handle.

**Two loops are always enough.** Let the puzzle have `m` moves. Give dial `p` the states `(c, i)` with `i = 1..m`. The first loop takes `(c, i)` to `(c, i+1)` and is blocked at `i = m`. The second loop takes `(c, i)` to `(s_i(c), i)`. The number `i` starts equal on all
dials and stays equal. So the first loop chooses a move and the second one makes it. The number of rounds on the second loop is the number of moves, and the first loop adds only dead straight paths, so the shape is kept.

## The converse

**Theorem 4** (Lean, `each_alone`). Take any machine with one handle on any track and finitely many dials on any tracks, where every rule is about the handle, one dial, or the handle and one dial. Let `h` be a walk of the handle. There is a play that leads from the pose `q` to the pose `r` while the handle
walks along `h` exactly when for each dial `p` alone there is a play of the handle and dial `p` from `(q_0, q_p)` to `(r_0, r_p)` along `h`.

So the states at a place of the handle are tuples, one entry for each dial, namely the piece of its allowed places in which the dial is. Every walk of the handle acts on each entry by itself. In the language of automata the puzzles of this kind are exactly the synchronized products of finite automata in which every step can be undone.
If the allowed places of a dial before and after a step of the handle always meet piece by piece, each walk acts on each entry as a partial permutation. These are the inverse automata of the literature. Otherwise a dial can choose, and Theorem 1, part 1, covers that case as well.

**Which puzzles are of this kind is a question of price.** Any finite puzzle whose moves can be undone is of this kind for any way to write its positions as tuples: take one loop for each single move from a position `x` to a position `y`, which each dial blocks unless it is at its entry of `x`. What counts is the number of loops. It is the least number of partial permutations of
tuples acting entry by entry that together make all moves. Six loops serve the cube and 24 the fifteen puzzle.

## How hard is it to solve?

The input is the table of the dials, a start and a goal, and the question is whether the goal can be reached. The problem is always in PSPACE.

**Theorem 5** (written, with the cited theorems).

| Restriction | Reaching a goal |
|---|---|
| Moves may be blocked, two loops, any number of dials of any size | PSPACE-complete |
| Moves may be blocked, two states on each dial, any number of loops and dials | PSPACE-complete |
| At most `N` dials, `N` fixed | logarithmic space |
| At most `L` loops and at most `k` states on each dial, both fixed | finitely many cases |
| One loop | polynomial time |
| No move is ever blocked (permutation puzzles) | polynomial time. A shortest solution is PSPACE-complete to find |
| No move is ever blocked, two or more goals on each dial | NP-complete |

*Proof.* The first line is the intersection problem for inverse automata, which is PSPACE-complete [1], also with two letters [2]. A word accepted by all automata is a walk of the handle, and undone moves do no harm in inverse automata. It also follows from the general case by the two loops above.

For the second line replace each piece by one dial with two states for each of its states, on for the true state and off for the others. A move of the puzzle becomes `N + 1` rounds. First a dial *rest* goes off and the first piece moves, then the other pieces one by one, then *rest* comes on again. Dials with two states remember which move is being made and how many pieces have made it. Each of these rounds belongs to one state
of one piece. It asks for that state to be on, turns it off, and turns the next state on. From every stage there is at most one way forward and one way back, so the graph of the puzzle is only subdivided, with dead ends at blocked moves. Distances are multiplied by exactly `N + 1`.

With `N` dials there are polynomially many states, and reaching a goal in a graph without directions takes logarithmic space by Reingold's theorem. If `L` and `k` are fixed there are finitely many different dials with start and goal. Equal dials stay equal for ever, so one of each kind is enough. With one loop a play that does not turn back is a number `t` of rounds. Each dial runs along
a path or around a cycle, so it fixes `t`, or fixes `t` up to multiples of the length of its cycle, or forbids `t` beyond an end of its path. This is a system of congruences. Without blocked moves the puzzle is a question about a permutation group on all states of all dials together, where one asks for an element with given values on given points, and this is in polynomial time by Sims' method [3].
Jerrum [4] proved that a shortest sequence is PSPACE-complete to find. For the last line see [5]. ∎

So blocked moves are what makes such a machine hard. Neither a fixed number of dials nor a fixed size of both dials and handle is enough for hardness, and everything just beyond is.

## Reproduce

```
python3 -B lab/one_handle.py
python3 -B -m unittest lab.test_one_handle
```

The test floods machines with up to three random dials, with and without blocked moves, and compares states, distances and the number of independent loops with the puzzle. It does the same for dials on rings and on the Y, for all partial permutations of up to three states on the Y, and checks the two constructions with two loops and with two states.

The Lean file is `proofs/OneHandle.lean`. It uses `StandIn`, `StraightBars`, `BranchedTracks` and `Unwind`.

## Limits

* Moves are single steps of one part. No shapes, gaps, friction or assembly are treated. In the plane each dial needs a place where it meets the handle, and no layout is given. Two dials never touch by rule. A real design has to keep them apart.
* The numbers of places are upper bounds. Only the ring is shown to be as small as possible. A Y with fewer places may exist.
* Theorem 2 and Theorem 3 are not in Lean. Neither is the version in which resting states have no passage.
* Steps of the dials are not counted. With `N` dials a round takes up to `3N + 3` steps.
* A player who sees only the handle can read nothing from it but blocked loops. What can be found out that way is not treated here.

## Earlier work

* [1] Birget, Margolis, Meakin and Weil, [PSPACE-complete problems for subgroups of free groups and inverse finite automata](https://cris.biu.ac.il/en/publications/pspace-complete-problems-for-subgroups-of-free-groups-and-inverse-3/), Theoretical Computer Science 242 (2000). Questions about finite automata that are PSPACE-complete in general stay so when every letter acts as a partial permutation with one accepting state, and are easy for permutation automata. Read in the abstract.
* [2] Birget and Margolis, [Two-letter group codes that preserve aperiodicity of inverse finite automata](https://arxiv.org/abs/math/0701264). Intersection-emptiness for inverse automata stays PSPACE-complete with two letters. Read in the abstract.
* [3] Furst, Hopcroft and Luks, Polynomial-time algorithms for permutation groups, FOCS 1980, with the method of Sims. Cited from [5].
* [4] Jerrum, The complexity of finding minimum-length generator sequences, Theoretical Computer Science 36 (1985). This is `shortest_words` in the [list of known results](../../index/known.md).
* [5] Blondin, Krebs and McKenzie, [The complexity of intersecting finite automata having few final states](https://www7.in.tum.de/%7Eblondin/backup/papers/BKM16.pdf). For group automata the intersection problem is easy with one final state and NP-complete with two or more.
* Products of automata that read the same letters are standard. The nearest results in this library are [the machine with a stand-in for each part](branched_tracks.md) and [the decision procedure for plays](unwind.md). What is added here is the machine itself with its exact count, the loops, and the shapes of the dials. No earlier description of a mechanism with one handle and separate dials for a general permutation puzzle was found in a short search, which proves nothing.

**Solution of the example.** Right, left back, right back, left back, right, right, left, left, right back, left back. The dials go 111, 233, 132, 311, 321 ... and end at 223.
