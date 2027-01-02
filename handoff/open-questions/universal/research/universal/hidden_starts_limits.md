> The [index](../../index/theorems.md) gives the current status of each statement.

# Few commands, long ways home, and the same state at every return

**Status: written** (complete proofs, no second reading, small cases checked by program). Three questions that [hidden starts in finite machines](hidden_start_games.md) leaves open have answers:

* **How many commands make a hidden start hard?** Two if no command joins two states, and three if one command always leads home. With one command less the question is easy (Theorem 1).
* **Does the time have to grow like a power whose exponent follows the length of the way home?** Yes, and this needs no unproved assumption (Theorem 2).
* **What if every reading, and not just home, has to find each concealed state where it was?** Then the question is NP-complete, already with three states for each reading (Theorem 3).

## Terms

The contract is that of the note. A player sees a reading, and the state behind it is hidden. The keeper requests one of the moves listed at the present reading, and here each move names exactly one next reading. The player answers with one command. A blocked command or a wrong reading loses, and play has no end. Play starts at the home reading `h` in an unknown state. The **fiber** of a reading is the set of its states. Commands have at most one result for each state. The player **wins** if one strategy never loses, whatever the start is. Everything is listed explicitly, so a command is a table over all states.

A **program** has registers with finitely many values. A transition needs certain values in some registers and writes new values into the same registers. In each round the keeper names one of two branches and the player has to answer with a transition that applies and is offered on this branch. The program **goes on** if the player can answer forever. Deciding whether a program with two-valued registers goes on is EXPTIME-complete, since alternating machines with polynomial space are such programs and decide exactly the problems in EXPTIME (Chandra, Kozen and Stockmeyer, 1981). A clock in the registers makes every rejecting run end, and accepting positions repeat.

A program becomes a puzzle as follows. A hidden state names one register and its value, and the fiber of a working reading has all these **cards**. At home only the start values are present. A transition moves the cards of the registers it writes, keeps the other cards, and is blocked at a card with a wrong value. So the possible states are always exactly the cards of the present values, and the player wins exactly when the program goes on. The theorem `token_game` of [HiddenStarts.lean](../../proofs/HiddenStarts.lean) proves this for the version with a reset.

## 1. Two commands, or three

**Theorem 1.** (a) Let home be reachable from every reading, and let no command take two states to one state. Deciding whether the player wins is in P with one command and EXPTIME-complete with two. (b) Let the keeper be allowed to request `h` at every reading. Commands may take several states to one state. The question is in P with two commands and EXPTIME-complete with three.

*Proof of (a).* With one command the player has no choice, and she wins exactly when every start wins on its own. Follow each start until it repeats. If a reading that comes up has requests for two different readings, the keeper wins.

For two commands 0 and 1 take a program with two-valued registers and transitions `t_1,...,t_r`. Add a **flag**, a register with start value 0. Readings and requests:

| Reading | Next readings that can be requested | Commands |
|---|---|---|
| home | `work` | 1 copies the cards |
| `work` | `a_1`, `other` | 0 and 1 copy the cards |
| `other` | `b_1`, `erase_1` | 0 and 1 copy the cards |
| `x_i`, for `x` = `a`, `b` and `i ≤ r` | `x_{i+1}` | 0 copies the cards. 1 does `t_i` and turns the flag from 0 to 1. It is blocked at the card "flag 1", and everywhere if `t_i` is not offered on branch `x` |
| `a_{r+1}`, `b_{r+1}` | `join` | 0 at `a`, 1 at `b`: turn the flag from 1 to 0, blocked at "flag 0" |
| `join` | `work` | 0 copies the cards |
| `erase_i` | `erase_{i+1}`, and home after the last register | command `v` needs the value `v` in register `i` and writes the start value |

On the way from `a_1` to `a_{r+1}` the player makes exactly one transition. A second one is blocked by the flag, and none at all is punished at the end. So each round is one round of the program, and a win means that the program goes on. Erasing never fails, because the player knows all values. Every command is one-to-one on all states: two readings that lead to the same reading do so by different commands, and on one reading each rule is one-to-one. The size is polynomial. The upper bound is in the note. ∎

*Proof of (b).* For three commands use the same table without the erasing readings. Command 2 takes every card to the card of the same register at home with its start value, and it is the only command that leads home. The keeper may request home everywhere, and command 2 is always safe then.

For two commands let `B` be the set of possible states at a reading `o` other than home. If some request at `o` leads to another reading than home, one command must take all of `B` home and the other must take all of `B` to this reading. There can be only one such reading. Which command does which is settled by any single state of `B`, because a command takes a state to one place. So the player has no choice until she is home again. There she holds a subset of the home fiber, and if the whole fiber wins, so does the subset. If home is the only request at `o`, any command that is safe on `B` will do.

Say that a set **survives** if this forced play never fails before it is home. A set survives exactly when all its subsets with at most two members do. Indeed, if each pair agrees on the roles of the commands, all members agree, and the pairs of the next set come from pairs of `B`. If home is the only request and each pair has a common safe command, then all members have one: a state where only command 0 works forces command 0 on all others. There are at most `|Q|²` pairs, and the surviving ones are found by removing the failing ones step by step. The player wins exactly when for every request at home one of the two commands takes the home fiber to a set that survives or is home already. ∎

## 2. The way home

Row d of the note gives a method for commands that never join two states. If home can be requested within `k` moves from every reading, it takes time `|C|^k` times a polynomial.

**Theorem 2.** For odd `k ≥ 11` and every `δ > 0`, no Turing machine decides row d for ways home of at most `k` moves in time `O(S^((k−1)/8−δ))`, where `S` is the length of the input. The same holds for the exact hidden reset of Theorem 4 of the note with `(k−3)/8`.

*Proof.* Let `c ≥ 5` and let `L` be decided by a deterministic machine `T` with one tape that stretches to the right, in time `n^c − 1` for words of length `n`. We may assume that `T` accepts at cell 0 and then waits. This at most doubles the time, which `δ` absorbs. Cells hold a letter or a pair of state and letter. The content of a cell after one step depends on three cells before.

Build a program with one **control** register and `2c` **digits** with values `0,...,n−1`. They hold a time and a cell number to base `n`. The control holds a claim, "this cell has content `s` at this time". The start claims the accepting state at cell 0 and time `n^c − 1`.

* At a time other than 0 the player names three contents that lead to `s`. The program lowers the time by one, digit by digit. Then the keeper chooses one of the three cells, in two rounds with two branches each. The program corrects the cell number digit by digit and goes on with the claim about this cell. At a step to the left of cell 0 the claim is right only for the border sign, and at a step beyond the last cell number only for the blank.
* At time 0 the player checks digit by digit that the time is 0 and compares `s` with the input word. A right claim leads to a transition that repeats forever. A wrong one leaves no transition.

A true claim follows from three true ones, and a false one has a false claim among any three contents that the player can name. The time falls in every round, so the program goes on exactly when `T` accepts. Each transition reads and writes the control and at most one digit. For fixed `T` and `c` there are therefore `O(n)` transitions and `O(n)` cards, and the puzzle of row c of the note has tables of total length `S = O(n² log n)`. They can be written down in about this time. The way home erases the control and then each digit, in `k = 2c + 1` moves.

Suppose that the puzzles could be decided in time `S^e`. Then `L` could be decided in about `n^(2e)` steps with several tapes, and in about `n^(4e)` steps with one tape, up to powers of `log n` and with `n^4` in place of `n^(4e)` if `e < 1`. By the time hierarchy theorem for machines with one tape there is an `L` for which this is impossible when `4e < c`. Hence `e ≥ c/4 = (k−1)/8`.

For the exact reset use `exact_return` of the Lean file with the same program. Its ways home have at most `2c + 3` moves. ∎

The method in row d uses an exponent near `k/2` on these inputs, so the exponent is right up to a constant factor. The pattern is that of the game of Kasai, Adachi and Iwata with `k` pebbles, which needs time about `n^((k−1)/4)` (Adachi, Iwata and Kasai, 1984, quoted as Theorem 10 in [Berkholz, 2012](https://arxiv.org/abs/1204.0775)). The paper of 1984 was not read.

## 3. The same state at every return

Now demand more: **whenever a reading comes back, each concealed start must be in the state in which it was at the first visit to this reading.** Let every reading be reachable from every other.

**Theorem 3.** (a) The player wins exactly when there is one map `π_o : F_h → F_o` for every reading `o`, with `π_h` the identity, such that for each request `m` at `o` some command carries `π_o` to `π_{o.m}`. Then a rule that looks only at the reading and the request wins. (b) The question is NP-complete. It stays so with three states for each reading and twelve commands that only turn the three states. (c) With at most two states for each reading it is in P.

*Proof.* (a) With such maps the rule is clear. Conversely let a strategy win, and let the keeper first visit all readings. From then on the map at each reading is fixed by its first visit. The keeper can go to any reading `o` and request any `m` there. The answer must carry the map of `o` to the map of `o.m`.

(b) The maps are short and easy to check, so the question is in NP. For hardness let `G` be a graph in which no vertex has more than four neighbours. Deciding whether its vertices can be given three colours so that neighbours differ is NP-complete (Garey, Johnson and Stockmeyer, 1976). Join the connected parts of `G` in a row by one new edge between each two. This does not change the answer, because the colours of a part can be exchanged, and now no vertex has more than six neighbours. Take the vertices as readings, each with a copy of the integers modulo 3 as its fiber, and any vertex as home. At `v` the keeper can request each neighbour. Number the neighbours of each vertex from 1 to at most 6. Command `(j,d)` with `d = 1, 2` goes to the neighbour number `j` and adds `d`. If the player wins, home and the maps give each vertex a shift `s_v`, since all commands are shifts, and shifts of neighbours differ by 1 or 2. So they are a colouring. A colouring with the colour 0 at home gives maps in the same way.

(c) If home has one state, each map chooses one of at most two states. If home has two states, the way back to home shows that each map is one-to-one, so there are at most two for each reading. Each request gives a condition on two such choices. This is a formula with two literals per clause, which is decided in polynomial time. ∎

So the three demands on reset have different prices. Without a reset condition, equal fibers make the question easy. With the same state at every return to home it is EXPTIME-complete even then (Theorem 4 of the note). With the same state at every return to every reading it is NP-complete, because the player has to fix her choices once and for all.

## Checks

[hidden_starts.py](../../lab/hidden_starts.py) compares each statement with an exact search on small cases. It builds the puzzles with two and with three commands for 300 random programs with up to three registers, and tests the method for two commands on 3,000 random games. It compares Theorem 3(a) with a search that remembers all first visits on 3,000 random games, and Theorem 3(b) with direct colouring on 179 graphs with at most five vertices. It runs the clock program of Theorem 2 for 24 small machines with `c = 1, 2`. All agree.

## What stays open

* Theorem 1 does not treat the exact hidden reset with few commands.
* Measured in the length of the input, the best exponent for row d lies between about `k/8` and `k`.
* Theorem 3 is for commands with at most one result.
