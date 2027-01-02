# Filing for trains

## index/theorems.md

### train_puzzles
- status: lean
- where: proofs/Trains.lean `same_track` `trains_exactly`; research/motion/trains.md
- says: For every puzzle and every length there is a track on which a train of joined cars that only drives forward is this puzzle, one-way moves included. If the same train may back up, it is the puzzle with every move made reversible. So a finite puzzle is a train that may back up exactly when each move can be reversed.
- limits: Whole steps only, and tracks are lists of links without a shape. Lines may have to cross on bridges. What stops the train from backing up is a house rule.
- for: M limit
- needs: Motion

### train_memory
- status: lean
- where: proofs/Trains.lean `forward_forgets` `record` `bit_in_every_car`; research/motion/trains.md
- says: A train that only drives forward and never runs into itself plays like its engine alone. If it can always back up on a track whose links are driven in one direction, then no two different trains play alike although only the engine is seen. On two parallel rings a train of m+1 cars needs at least m+1 parts with two places in any mechanism that plays like it.
- limits: Counts parts with two places. Each car is also a part, so the train saves no parts. It saves hands, since one push moves all.
- for: M bound
- needs: Motion

### train_turns
- status: lean
- where: proofs/Trains.lean `turns_iff`; research/motion/trains.md
- says: On a track without loops a train of m+1 cars, at least two, can turn around exactly when it can bring one of its ends to a junction with three arms of at least m links each.
- limits: Every two links at a junction are joined smoothly. Tracks with loops are not covered.
- for: M example
- needs: Motion

## index/lean.csv

Trains,same_track trains_exactly forward_forgets record bit_in_every_car turns_iff,"A train of joined cars that only drives forward is every puzzle on a suitable track, also with one-way moves, and if it may back up the same track is the puzzle with every move made reversible; forward only the cars behind never matter, and when it backs up every car holds one step of its way; on a track without loops it can turn around exactly when it can bring an end to a junction with three arms as long as the train",Motion,M limit example

## index/known.md

### sliding_paths
- cite: Demaine, Eppstein, Hesterberg, Jain, Lubiw, Uehara, Uno, Reconfiguring undirected paths, 2019, https://arxiv.org/abs/1905.00518
- says: A path of fixed length slides in a graph by adding a link at one end and removing one at the other end. To decide whether it reaches a goal is PSPACE-complete on graphs of bounded bandwidth (Theorem 3), fixed-parameter tractable in the length (Theorem 1), and shortest solutions in trees take linear time (Theorem 2).
- read: definitions and theorems, through a summary
- gives: A solver for train and chain puzzles, and the reason why no simple rule for all tracks can be expected.
- use: Generate chain mazes with a short chain or without loops, where solving is quick.
- for: M example cost
- where: research/motion/trains.md

### forward_snakes
- cite: Gupta, Sa'ar, Zehavi, The parameterized complexity of motion planning for snake-like robots, 2019, https://arxiv.org/abs/1903.02445
- says: For a snake with k places that only moves forward, reaching a goal is fixed-parameter tractable in k (Theorem 3.2) and has no polynomial kernel on grid graphs unless a standard assumption fails (Theorem 4.1).
- read: definitions and theorems, through a summary
- gives: The forward-only case of a chain in a maze.
- for: example cost
- where: research/motion/trains.md

### one_way_rails
- cite: Parity conditions for one-way rail networks, 2023, https://arxiv.org/abs/2308.10044
- says: A rail network of common switches has a fixed direction exactly when no cycle has an odd number of sharp angles (Theorem 3).
- read: definitions and theorems, through a summary
- gives: A test of a railway maze for whether a train can ever turn around.
- use: Put in one odd cycle to make turning possible, or none to forbid it.
- for: M example
- where: research/motion/trains.md

## index/dead_ends.md

### train_enters_last_place
- tried: Let the engine roll into the place that the last car is just leaving, and ask when a train can turn around.
- why: Two cars then swap places on a single link, so they turn around without any junction.
- where: research/motion/trains.md
- instead: The place ahead must be free before the step, as in `turns_iff`.
- for: M

## research/open_questions.md

| [Turning a train with common switches](motion/trains.md) | On a track without loops where every two links at a junction are smooth, a train turns exactly when it can bring an end to a junction with three arms as long as the train (`train_turns`). | (M example) Join only some pairs of links. Check by program for all tracks with up to nine places whether turning needs a junction whose long arms can't be split into two groups with smooth links only between the groups. |

## index/plain_words.md

- train, chain, snake, car, engine, tape, memory: train_puzzles train_memory train_turns sliding_paths forward_snakes one_way_rails
- add to "one-way": train_puzzles
- add to "maze": train_turns sliding_paths
- add to "turn": train_turns
