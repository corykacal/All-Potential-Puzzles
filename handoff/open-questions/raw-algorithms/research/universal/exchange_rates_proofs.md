# Proofs of the exchange rates

**These are the written proofs for [Exchange rates between kinds of puzzles](exchange_rates.md). The words "fair", "stretched", "reversible" and "idle" are defined there. Lean has Theorems 1 (reversible buttons), 2(a), 2(c) and 3 in proofs/ExchangeRates.lean. The program lab/exchange_rates.py builds the boxes and machines and lab/test_exchange_rates.py checks them.**

## Theorem 1. Buttons for reversible puzzles

Let $G$ be finite, each move undone by one move, and no position without a move. Then the least numbers of buttons are

| Button | every position once, idle presses allowed | fair, no press ever idle | positions then |
|---|---|---|---|
| reversible | $\Delta$ | $\Delta$ | $2E$ |
| knob, turned either way | between $\lceil\Delta/2\rceil$ and $\Delta$, see below | $\lceil\Delta/2\rceil$ | $2E$ |
| its own undo | $\Delta$ or $\Delta+1$ (Vizing) | $\Delta$ | $4E$ |

$E$ counts pairs of joined positions. Fair lower bounds are for puzzles whose positions are all named. *Status: first row, fair column, Lean-accepted (`buttons_exact`). The rest written, and checked on all connected graphs with at most five positions.*

*The walker's buttons.* A position of the box is a room together with the door by which you came in. Button $b$ says: count $b$ doors on, going round, and go out there. Every press works and moves you. It can be undone, because the door by which you came in tells the room you were in, and counting back $b$ doors there tells how you had come in. As $b$ runs through $0,\dots,\Delta-1$ all doors occur. Fewer buttons cannot offer $\Delta$ different moves. ∎

*Example.* A corridor of three rooms is a dial with four clicks that read 1, 2, 3, 2. A hub with $m$ dead-end rooms needs $2m$ positions with any number of reversible buttons that are never idle, since each button carries the hub positions onto the room positions and every hub position sees all $m$ rooms. So $2E$ cannot be improved there.

*Other rows.* Take $c$ copies of every pair, and $\deg(p)$ copies of every position $p$. Give copy $i$ of $p$ the end at door $j$ of pair copy $t$ when $j+t\equiv i$ modulo $\deg(p)$. Each copy of a position then has $c$ ends, and sees every neighbor if $c\ge\Delta$. For knobs take $c=2\lceil\Delta/2\rceil$ and split the edges into $c/2$ sets of closed tours (Petersen). Each set is one knob. For self-undoing buttons take $c=\Delta$, double the positions into a left and a right copy, and split into $c$ perfect matchings (König). In the column "once", reversible buttons come from König after adding a loop for every missing move, and self-undoing buttons are an edge coloring. Knobs need $\min_J\max_p\frac12(\deg p+\deg_Jp)$, where $J$ runs over the sets of pairs that meet exactly the positions of odd degree an odd number of times: a knob without duplicates passes every closed tour once or swaps a pair, which counts twice, and Petersen gives the converse. In a tree $J$ must be everything, so a tree needs $\Delta$ knobs. ∎

So Vizing's extra button and the odd knobs of trees are the price of showing every position only once. The buttons of a box generate a finite group, and the box with one position for each group element plays the same puzzle with the same buttons. There all positions look alike except for the reading. So "all positions look alike" is no obstacle under fair transformations.

## Theorem 2. One-way moves from reversible buttons

*(a)* A finite puzzle is fairly a finite box of reversible buttons if and only if every move can be taken back by further moves. Idle presses allowed, one button for each move is enough, with the same positions. *Lean-accepted (`undoable_buttons_iff`).* Only if: press the same button again and again until the box is back. If: turn a shortest way back into a wheel.

*(b)* Let every position be reachable from every other, with at least one and at most $k$ moves each. Then $k$ reversible buttons, every press a move, are enough, on at most $Nk^{N-1}$ positions. If every position has exactly $k$ moves (a move may stay) and all are named, the least number of positions is exactly the weight $W$, the sum of the least positive whole numbers with $k\,w(q)=\sum_{p\to q}w(p)$. *Written.*

*Proof of (b).* A position $p$ with fewer moves repeats one. Let $w$ solve the equation. Take $w(p)$ copies of $p$, send each press to a copy of its target so that every copy is entered $k$ times, and split into $k$ permutations (König). By the Markov chain tree theorem the numbers of spanning trees directed toward $p$ solve the equation, and there are at most $k^{N-1}$ for each $p$. For the lower bound let $\mu(p)$ count the box positions that read $p$. Every one of them uses each move of $p$ once, and reversible buttons enter the positions that read $q$ exactly $k\mu(q)$ times. So $\mu$ solves the equation. The solution is unique up to a factor, since every position is reachable from every other. ∎

*(c) The price of a reset.* On the ladder with $n$ rungs one may climb one rung (at the top: stay) or drop to the floor. A box of $k$ reversible buttons, every press a move, that is fairly the ladder has at least $(k/(k-1))^n$ positions. For $k=2$ the least number is exactly $2^n$. With idle presses allowed the bound is $(k/(k-1))^{n-1}$. *Lean-accepted (`reset_price`, `reset_price_idle`, `reset_exact`).*

*Proof.* Let $S_i$ count the box positions that read rung $i$ or higher. Reversible buttons enter this set $kS_{i+1}$ times. These presses start at rung $i$ or higher, and there at least one of the $k$ presses drops. So $kS_{i+1}\le(k-1)S_i$, and $S_n\ge1$. ∎

*The box that attains it.* Put $n$ discs, white on one face and black on the other, in a ring with a gate. Button 0 turns the ring by one place. Button 1 does the same and flips the disc that passes the gate. Read the number of white discs in a row behind the gate. One of the two presses always adds one and the other always gives zero. Any twisty puzzle that should feel like "climb or fall" pays this price. The same ladder shown with every position once needs $n$ reversible buttons, since each button can leave the floor only once and so can drop only from one rung, and $n$ are enough. In short: two buttons and $2^n$ positions, or $n$ buttons and $n+1$ positions.

With $N=n+1$ this shows that (b) is sharp for $k=2$ up to the factor $2N$. The largest weights for two buttons are 3, 9 and 23 for $N=2,3,4$ *(computed, all puzzles)*.

## Theorem 3. Tilting

Let a tray hold any number of round marbles of one cell each. A tilt slides everything as far as it goes. If a puzzle is fairly such a tray, then after every move $p\to q$ there is a position $q'$ with $q\to q'\to q$. So no one-way ring of three or more positions is a tray, while one reversible button is. *Lean-accepted from two laws (`tray_returns`, `ring_gap`). The laws are written and were tested on 3000 random trays.*

*The laws.* In every open run along the tilt the marbles keep their order and get packed against one end. So tilting there, back and there again is the same as tilting there. If a tilt moved a marble, its run has a free cell, so the opposite tilt moves something. ∎ Longer pieces that catch on each other can break the first law.

## Theorem 4. The law of parts, places and rules

Fix $w\ge2$. Suppose that $P$ parts with at most $c$ places each, rules on at most $w$ parts at a time, and one reading for all puzzles play every reversible puzzle on $N$ named positions, stretched, when only the rules are changed. Then
$$(Pc)^w\ \ge\ \tfrac12N(N-1).$$
For every $w\ge3$ and every $c$ from 2 to $2\lceil N^{2/w}\rceil$ there are such machines with $Pc\le C_wN^{2/w}$. *Written. The machines were explored completely for random puzzles with up to 7 positions, $w$ from 3 to 6 and $c=2$.* For $w=2$ this is `bars_times_places`, with at least three places on a bar. For $w=3$, $c=2$ the lower bound is `puzzles_need_pieces`.

*Lower bound.* The reading is fixed, so different puzzles need different rules. If $P\ge w$ there are at most $\binom Pwc^w\le(Pc)^w$ combinations that a rule may forbid, and each list of rules is a set of them. If $P<w$ there are $c^P\le(Pc)^w$. There are $2^{N(N-1)/2}$ puzzles. ∎

*Machine.* Let $q=\lceil N^{2/w}\rceil$. Write a position $p$ with $\lfloor w/2\rfloor$ digits below $q$ and, if $w$ is odd, one more digit $p_0$ below $\lceil\sqrt q\,\rceil$. The machine holds two positions $u$ and $v$. Every digit has one switch for each value, and at most one of them is on. If $w$ is odd there is one more switch for every pair $(u_0,v_0)$, at most one of them on, and it needs the switches of $u_0$ and $v_0$ on. So a full pair $(u,v)$ is seen on exactly $w$ switches. One rule on $w$ parts for each pair that is neither equal nor joined forbids it. Two more switches, never both on, say "u is free" and "v is free". If u is not free, all digits of $u$ are set. The same holds for $v$. If neither is free, the switch of the pair is set too. Read $u$, except when u is free, then read $v$.

While u is not free, exactly one switch is on for each digit of $u$, so no switch of $u$ can change. So the reading changes only when "u is free" flips. Then both positions are set and pass the test, so the reading changes along a move or not at all. Conversely take any legal setting that reads $p$. Clear the free side, set it to $p$ or to any neighbor $r$, set the pair switch, lock both sides, and release the other side. So all settings that read $p$ are joined by unseen steps, and every move is possible from each.

"At least one of these is on" is a rule on up to $q+O(\sqrt q)$ parts. Cut it into rules on three with a chain of new switches (`clause_splitting`). For one setting of the parts, the chain rules say at most that the first link is on, that the last one is off, and for some neighbors that link $j$ is on if link $j-1$ is. So good chain positions are closed under "and" and "or", and between two comparable ones the links can be changed one at a time. Hence they are joined by single flips. When one part flips, some other part is on before and after, and the chain position for that part is good both times. In all there are $O(wN^{2/w})$ switches. For larger $c$ let one part with $c$ places stand for $\lfloor c/2\rfloor$ switches of one digit. It has an empty place beside every value, so it still changes through "nothing set". ∎

*Example.* To turn mazes with a million rooms into boxes of two-place plates, rules on three plates allow about 10 000 plates times a constant, rules on four about 1000, rules on six about 100. Counting rules as parts removes this gain. Then the worst case is about $N^2/\log N$ for every fixed $w$: `puzzles_need_rules` below, and Lupanov's circuits with `small_machine` above.

## Theorem 5. Free dials

Let a finite box have buttons that always work, can be undone, and can be exchanged: $ab=ba$ for any two. Free dials, free switches and Lights Out are such boxes. If it plays a connected reversible puzzle $G$, fairly or stretched, and $G$ has no rings of three or four positions, then $G$ has at most one ring. Conversely two free dials play every connected reversible puzzle with at most one ring, stretched. *Written. The maps were checked on random trees with up to 11 rooms and rings with up to 5 further rooms.*

*Proof.* Fill every closed walk of length at most four, in the box and in $G$. Exchanging two presses is a closed walk of length four, and reads as a closed walk of length at most four. So the reading gives a map of fundamental groups $\pi(\text{box})\to\pi(G)$. Lift a closed walk of $G$ from a fixed position of the box. It ends at a position with the same reading. Two closed walks that end at the same position differ by the reading of a closed walk of the box. So the image has finite index, at most the number of positions with that reading. In the box closed walks with the same total count of each button are equal, so $\pi(\text{box})$ is abelian. In $G$ only walks there and back were filled, so $\pi(G)$ is free with one generator for each independent ring. A free group on two or more generators has no abelian subgroup of finite index. ∎

*Conversely* draw the tree as a map: every room is a rectangle and its child rooms are islands inside. The two dials are the coordinates of a pointer. For one ring, divide the map into strips around the first dial, one for each room of the ring, and draw the trees as islands in the strips. ∎

*Example.* The dodecahedron as a maze of 20 rooms cannot be played by any Lights Out board or bank of dials, whatever is printed on it. The argument in the other direction is general: a finite box whose closed walks all shrink plays only puzzles in which, after filling closed walks of length four, finitely many kinds of closed walks remain. For fair play the triangle counts as a ring too: no number of free switches is fairly a ring of three *(written, and computed for up to four switches)*, while one dial with three clicks is.

## Theorem 6. No unseen steps

Every connected reversible puzzle with $E$ moves is fairly a set of $E$ two-place switches, one for each pair of joined positions, with rules on at most $2\Delta$ switches and nothing hidden. *Written, checked on all connected graphs with at most five positions.* A setting is legal when at most one room besides the start has an odd number of flipped doors. That room is where you are, or the start if there is none. Flipping a door keeps the setting legal exactly when it is a door of the room where you are, and it takes you through. ∎ In a fair transformation no part can move unseen. So a fair box needs at least $\Delta/2$ bars that step by single places.

## Pegs and counters

*Pegs.* Every jump removes a peg, so no arrangement returns, with or without unseen jumps. Conversely unfold a puzzle without returns into the tree of its plays. Put a hole at each node and at each branch, one line of three holes along each branch, a peg on every branch and one walker at the root. Exactly the jumps of the walker to the children are possible. ∎ *Written, and two trees computed.* *Counters.* Put $N-1$ equal counters on the floor plan of the maze. The hole is the marker. ∎

