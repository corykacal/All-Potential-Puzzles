# Balls that share every tilt need a pit to play a long puzzle

Many small mazes sit in one block, with one ball in each. Every tilt moves all balls at once. If each ball has only two places, a solution never needs more commands than there are balls. Give each ball a third place, a pit, and n balls play every puzzle with up to 2^n positions. The balls never touch each other. If all mazes are the same, the shared command costs exactly two things: balls that meet stay together, and some place has to end up empty.

## The theorem

All of this is accepted by Lean in `proofs/SharedTilt.lean`, which uses only `proofs/Motion.lean`, unless a line says otherwise. A maze is given by a table that says where each command takes its ball from each place. A table *rolls* when a repeated command does nothing more. Balls that roll until a wall stops them have such a table.

**Different mazes**

1. **Two places** (`two_places`, `two_places_short`). Let n balls have two places each, with tables that roll. From every list of commands one can strike out all but at most n, and the rest does the same from every arrangement. So a puzzle played by this herd has no shortest solution with more than n moves, whatever the player sees and however many commands there are.
2. **Two places and a pit** (`three_places`). Take any puzzle and give every position its own word of n zeros and ones. Then n balls play the puzzle, with one more position in which the game is lost. There is one command for each pair of positions.
3. **Long solutions** (`long_play`). For every n from 1 on, n rolling balls with two places and a pit and 2n + 1 commands play the Chinese rings. The shortest solution has exactly 2^n - 1 moves.

**Copies of one maze, all places in view**

4. **Together** (`together`). Two balls at the same place stay together for ever.
5. **One empty place** (`one_empty_place`). Let the tables roll. If a list of commands changes anything, then some place is empty at the end. Now take the commands "all balls at a go to b, and nothing else moves". With them the herd gets from x to y exactly when y = x, or when balls that are together in x are together in y and some place is empty in y.

So the exact jump is between two and three places. In numbers: with n balls the longest shortest solution is at most n for two places, and at least 2^n - 1 for three.

**How hard it is to solve** (written)

6. With two places and rolling tables one can decide in polynomial time whether y is reached from x. Go backward from y. Choose any command that puts no open ball at a wrong place, and then close all balls that it puts somewhere. Repeat until no command closes another ball. Closing more balls never forbids a command that was allowed, so the order of choice does not matter. The answer is yes exactly when x and y agree on the balls that are still open.
7. With two places and a pit the same question is PSPACE-complete, also for rolling tables. It can be decided in polynomial space because an arrangement is short. For the hardness use constraint graphs, where each edge has two directions, one edge is turned at a time, and enough weight has to point into each vertex. Going from one legal arrangement to another is PSPACE-complete (Hearn and Demaine, 2005). Use one ball for each edge. To turn an edge needs one of a few short lists of other edges to point the right way. Each list is one command, which sets the ball of the edge and drops a ball of the list that points the wrong way. A lost ball never comes back, so wrong commands do not help.

## Why it works

A rolling ball with two places is either left alone by a command or put at a fixed place. So for each ball only the last command that puts it somewhere matters. Keep these commands and strike out the rest.

The pit takes the part of contact between pieces. A move that needs a 1 at some place takes a ball that stands at 0 there into the pit. So wrong moves are possible but they lose.

In copies of one maze a command that rolls and moves anything leaves the place empty from which it moved a ball. This empty place works like the hole in a sliding puzzle. Two groups of balls change places by way of it, and a third move brings the hole back.

## What was known

- J. M. Howie showed in 1966 that arcs, which take one thing to another and leave the rest, generate exactly the maps of a finite set to itself that are not one-to-one. In 1978 he showed that n(n-1)/2 arcs are enough and that no fewer are, for n at least 3. Gomes and Howie (1987) showed that no smaller generating set of any kind exists. This was read in the report of [Structural aspects of semigroups based on digraphs](https://arxiv.org/abs/1704.00937). Point 5 is the first fact, for any number of balls and any start. The second one gives the least number of commands for the full herd. Six tilts are at most enough for four places in view.
- D. Kozen (1977) showed that it is PSPACE-complete to find a word that many finite automata accept at once. This is a herd of balls whose goal is one hole for each. Blondin, Krebs and McKenzie sort such questions by the number of final states in [The complexity of intersecting finite automata having few final states](https://www7.in.tum.de/~blondin/backup/papers/BKM16.pdf). Tables and statements were read there.
- **Balls that block each other** are a different system. Becker, Demaine, Fekete and others, [Particle computation](https://arxiv.org/abs/1712.01197), show that unit balls in one maze can compute AND and OR, and with both a wire and its opposite also NOT. Unit balls can't copy a signal (Theorem 14). One domino makes it possible. Finding a shortest list of tilts is PSPACE-complete (Theorem 10). Statements were read. In the herd of separate mazes no copy is needed, because all balls hear every command.
- Going to one place with all balls is a reset word. For balls that move step by step in one connected maze it always exists, see `proofs/SlideBlind.lean`.

No earlier source was found for points 1 to 3 in this form. The index of this repository and two web searches were used.

## What is not covered

- No walls are drawn. A block has four or six tilts, so many commands have to be short lists of tilts. Since all balls hear the same tilts, they all agree where a list starts and ends. A maze for such a table is the subject of `research/motion/one_ball.md` and `research/motion/tilt_tables.md`.
- In point 2 a command that changes two or more letters does not roll. Point 3 has rolling tables throughout.
- Balls with two places whose tables do not roll can also swap their places. The bound n is not claimed for them.
- Balls that block each other are not treated in Lean. Their number is kept by every tilt, and a repeated tilt does nothing, which follows at once from the rules.

## For a designer

The building block is a **row of small mazes in one block, each with a pit**. It makes hard conditions without any contact between moving parts, without rods and without tolerances. Three stops for each ball are enough. A tray with six balls can have a solution of 63 commands. Turning the block over can empty the pits and set the balls back to the start, which makes losing cheap.

Worth trying: put the notched weight of `research/motion/one_weight.md` next to the herd. It can hold the lid of the goal until all balls are at their places, and it locks by itself again.

## Open

- **Few tilts.** How many places does each ball need when the herd of point 3 has only four rolling tilts? First step: code the 2n commands as lists of tilts of equal length without repeats, and count the places of the smallest table for n = 3 by computer.
- **No pit.** Three places without a place that can't be left: how long can shortest solutions be for n rolling balls? First step: search all tables for two and three balls with at most four commands.
