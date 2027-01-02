# Balls that share every tilt need a third place to play a long puzzle

Status: points 1 to 5 are accepted by Lean. Points 6 and 7 and the section on tilts are written. No maze is built here. Read a second time, see the last section.

Many small mazes sit in one block, with one ball in each. Every command moves all balls at once. If each ball has only two places, a solution never needs more commands than there are balls. Give each ball a third place, a pit, and allow as many different commands as you like. Then n balls play every puzzle with up to 2^n positions. The balls never touch each other. If all mazes are the same, two things are lost for good: balls that meet stay together, and some place ends up empty. With a separate command for each pair of places nothing else is lost. A real block has only four or six tilts, and then more is lost, see [Commands and tilts](#commands-and-tilts).

## The theorem

All of this is accepted by Lean in `proofs/SharedTilt.lean`, which uses only `proofs/Motion.lean`, unless a line says otherwise. A maze is given by a table that says where each command takes its ball from each place. A table *rolls* when a repeated command does nothing more. Balls that roll until a wall stops them have such a table.

**Different mazes**

1. **Two places** (`two_places`, `two_places_short`). Let n balls have two places each, with tables that roll. From every list of commands one can strike out all but at most n, and the rest does the same from every arrangement. So a puzzle played by this herd has no shortest solution with more than n moves, whatever the player sees and however many commands there are.
2. **Two places and a pit** (`three_places`). Take any puzzle and give every position its own word of n zeros and ones. Then n balls play the puzzle, with one more position in which the game is lost. There is one command for each pair of positions, and one more that drops all balls. A command that does not fit loses the game.
3. **Long solutions** (`long_play`). For every n from 1 on, n rolling balls with two places and a pit and 2n + 1 commands play the Chinese rings. The shortest solution has exactly 2^n - 1 moves.

**Copies of one maze, all places in view**

4. **Together** (`together`). Two balls at the same place stay together for ever.
5. **One empty place** (`one_empty_place`). Let the tables roll. If a list of commands changes anything, then some place is empty at the end. Now take the commands "all balls at a go to b, and nothing else moves". With them the herd gets from x to y exactly when y = x, or when balls that are together in x are together in y and some place is empty in y.

So the exact jump is between two and three places. In numbers: with n balls the longest shortest solution is at most n for two places, and at least 2^n - 1 for three.

**How hard it is to solve** (written)

6. With two places and rolling tables one can decide in polynomial time whether y is reached from x. Go backward from y. Choose any command that puts no open ball at a wrong place, and then close all balls that it puts somewhere. Repeat until no command closes another ball. Closing more balls never forbids a command that was allowed, so the order of choice does not matter. The answer is yes exactly when x and y agree on the balls that are still open.
7. With two places and a pit the same question is PSPACE-complete, also for rolling tables. It can be decided in polynomial space because an arrangement is short. For the hardness use constraint graphs, where each edge has two directions, one edge is turned at a time, and enough weight has to point into each vertex. Going from one legal arrangement to another is PSPACE-complete (Hearn and Demaine, 2005). Use one ball for each edge. To turn an edge needs one of a few short lists of other edges to point the right way. Each list is one command, which sets the ball of the edge and drops a ball of the list that points the wrong way. A lost ball never comes back, so wrong commands do not help.

## Commands and tilts

A command here is one line of a table. A real block has four tilts, or six if it is also tipped over. This is known about the gap:

- **The four tilts as the only commands.** Then the whole herd is one ball in one flat maze. Its places are the combinations of places (`two_balls` in [tilt tables](tilt_tables.md), in Lean for two balls).
- **Fixed lists of tilts as commands.** Every table with two letters has a maze in which each letter is a fixed list of tilts. The list has [four tilts in a flat maze](https://arxiv.org/abs/2603.02796) and [six in space](../tilt/tilt_depth.md), and it is the same list for every table. So separate mazes can share the lists. The 2n + 1 commands of point 3 then have to be written as words of two letters, and each ball needs more places to remember a word that is half read. This is not carried out. What a wrong list of tilts does to several different mazes at once is open.
- **Copies of one maze** (written). The second half of point 5 needs, for each pair of places, a command that brings just these two together. In a row with just two places the tilts left and right bring the same pair together, so four tilts serve two pairs and six serve three. With three places there are three pairs, one on each axis. This is impossible in space: going from a to c along z and from c to b along y keeps the distance to the right, but a and b lie in one row along x. So with straight tilts nothing else is lost only in a maze with two places. With three or more places some arrangements that point 5 allows can't be reached by any list of tilts, if there are as many balls as places.

## Why it works

A rolling ball with two places is either left alone by a command or put at a fixed place. So for each ball only the last command that puts it somewhere matters. Keep these commands and strike out the rest.

The pit takes the part of contact between pieces. A move that needs a 1 at some place takes a ball that stands at 0 there into the pit. So wrong moves are possible but they lose.

In copies of one maze a command that rolls and moves anything leaves the place empty from which it moved a ball. This empty place works like the hole in a sliding puzzle. Two groups of balls change places by way of it, and a third move brings the hole back.

## What was known

- J. M. Howie showed in 1966 that arcs, which take one thing to another and leave the rest, generate exactly the maps of a finite set to itself that are not one-to-one. In 1978 he showed that n(n-1)/2 arcs are enough and that no fewer are, for n at least 3. Gomes and Howie (1987) showed that no smaller generating set of any kind exists. This was read in the report of [Structural aspects of semigroups based on digraphs](https://arxiv.org/abs/1704.00937). Point 5 is the first fact, for any number of balls and any start. The second one gives the least number of commands for the full herd.
- D. Kozen (1977) showed that it is PSPACE-complete to find a word that many finite automata accept at once. This is a herd of balls whose goal is one hole for each. Blondin, Krebs and McKenzie sort such questions by the number of final states in [The complexity of intersecting finite automata having few final states](https://www7.in.tum.de/~blondin/backup/papers/BKM16.pdf). Tables and statements were read there.
- **Balls that block each other** are a different system. Becker, Demaine, Fekete and others, [Particle computation](https://arxiv.org/abs/1712.01197), show that unit balls in one maze can compute AND and OR, and with both a wire and its opposite also NOT. Unit balls can't copy a signal (Theorem 14). One domino makes it possible. Finding a shortest list of tilts is PSPACE-complete (Theorem 10). Statements were read. In the herd of separate mazes no copy is needed, because all balls hear every command.
- Going to one place with all balls is a reset word. For balls that move step by step in one connected maze it always exists, see `proofs/SlideBlind.lean`.

No earlier source was found for points 1 to 3 in this form. The index of this repository and two web searches were used.

## What is not covered

- No walls are drawn, and no block with the tables of points 2, 3 and 5 is shown. Each command is held until all balls rest.
- In point 2 a command that changes two or more letters does not roll. Point 3 has rolling tables throughout.
- Balls with two places whose tables do not roll can also swap their places. The bound n is not claimed for them.
- Balls that block each other are not treated in Lean. Their number is kept by every tilt, and a repeated tilt does nothing, which follows at once from the rules.

## For a designer

The building block is a **row of small mazes in one block, each with a pit**. It makes conditions without any contact between moving parts. On paper three places for each ball are enough: six balls with 13 different commands have a shortest solution of 63 commands. With only four or six tilts each ball needs more places, and how many is not known. Turning the block over may empty the pits and set the balls back to the start, which would make losing cheap (unchecked).

Worth trying: put the notched weight of `research/motion/one_weight.md` next to the herd. It can hold the lid of the goal until all balls are at their places, and it locks by itself again.

## Open

- **Few tilts.** How many places does each ball need when the herd of point 3 has only four rolling tilts? First step: write the 2n commands as words of two letters, take the lists of four tilts from [Tilt Automata](https://arxiv.org/abs/2603.02796), and count the places for n = 3. Then follow every wrong tilt in all three mazes at once.
- **No pit.** Three places without a place that can't be left: how long can shortest solutions be for n rolling balls? First step: search all tables for two and three balls with at most four commands.

## Second reading

| Claim | Verdict |
| --- | --- |
| 1, two places | Right. The statement covers any number of commands and any reading. Lists of rolling commands on two places roll too, so it holds for lists of tilts as well. |
| 2, two places and a pit | Right as a statement about tables. The command that drops all balls was missing in the text. |
| 3, 2^n - 1 moves | Right as a statement about tables. Not a statement about a block with four tilts. |
| 4, together | Right. |
| 5, one empty place | The first half is right for every maze. The second half is right for tables with one command for each pair of places. The introduction gave it for all mazes, which is wrong. |
| 6, the quick test | Right. Compared with a full search on 3000 random herds of up to four balls. |
| 7, PSPACE-complete | The argument was followed step by step and holds. The cited theorem was not read again. |
| "Six tilts are enough for at most four places" | Wrong. Left and right bring the same places together. The bound is two places, by the argument above. All mazes of 3 by 3 and of 2 by 2 by 2 cells agree: with three places at most 9 of the 21 maps that bring balls together come up (computed). |

Repairs: the title (a third place is needed, a pit is only the one that was tried), the introduction, the missing command in point 2, the section on commands and tilts, and the text for designers. The Lean file is unchanged. It was run again after `Motion.lean` and uses only the three usual axioms.
