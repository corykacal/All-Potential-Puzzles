# A train that only drives forward has one-way moves, and one that backs up remembers its way

Status: points 1 to 7 are accepted by Lean. Tracks are lists of pieces and links, not shapes. Read a second time, see the last section.

A train is a row of joined blocks on a track. The engine rolls on to a free piece and every car takes the place of the car ahead. Backing up is the same in reverse. Captive chains of blocks, toy trains and the snake in a maze move like this.

**Short answer.** On a finite track a train adds no new puzzles. A train that may back up gives exactly the finite puzzles whose moves can be reversed. A train that only drives forward gives every finite puzzle, with its one-way moves. Both can use the same track. What the train adds is a memory that one push drives: each car behind the engine holds one step of the way. This memory works only when the train backs up. On a track without loops, the train can turn around exactly when it can bring one of its ends to a junction with three arms that each have room for all cars but one.

## The theorem

All of this is accepted by Lean in `proofs/Trains.lean`. It needs `proofs/Motion.lean`. A train has m + 1 cars, two cars never share a place, and only whole steps count.

1. **One track, two puzzles** (`same_track`, Lean). For every puzzle Z and every length there is a track on which the train that only drives forward is Z. The station where the engine stands is the position. If the same train may also back up, it is Z with every move made reversible. The number of moves is kept.
2. **Exactly which puzzles** (`trains_exactly`, Lean). A finite puzzle is a train that may back up, on some finite track, exactly when each of its moves can be reversed. This holds for every length of the train and for every way to read it.
3. **It adds nothing** (`forward_small`, `shunt_small`, `shunt_fair`, Lean). On a finite track a train has finitely many states. If it may back up, each step can be taken back.
4. **Forward it forgets** (`forward_forgets`, Lean). If the train never runs into itself, every piece of track can carry the engine, and the train only drives forward, then it plays exactly like the engine alone.
5. **Backward it remembers** (`record`, Lean). Suppose that the train can always back up, that each link of the track is driven in one direction by a train heading forward, and that only the engine is seen. Then two trains play alike only if every car stands on the same place.
6. **A bit in every car** (`bit_in_every_car`, Lean). Take two parallel rings of m + 3 pieces, with switches from each piece to both next pieces. A mechanism of parts with two places each that plays like the train with m + 1 cars has at least m + 1 parts. Forward only, one car does the same.
7. **Turning around** (`turns_iff`, Lean). Let the track have no loops and let every two links at a junction be joined smoothly. A train of m + 1 cars, at least two, can come to stand on the same places with the engine at the other end exactly when it can bring one of its ends to a junction with three arms of at least m links each.

## Why it works

**The track for a puzzle.** Each position gets a station, a straight track a little longer than the train. Switches lead from the end of station p to the start of station q for every move from p to q. The engine shows the new position as soon as it enters q. From everywhere the train can drive to the end of its station. Then it is free to take any move. When it stands there it fills the station, so nothing remains of where it came from. The pieces of a station are numbered, and the number goes up by one with each step and starts again at the next station. So the cars of a train always have different numbers, and the train never runs into itself. Backing out of a station the last car may choose any station that leads here. This gives the reversed moves.

**Memory.** Backing up, the engine visits the places of the cars behind it one after the other. If two trains differ at the third car, the engines differ after two steps back. A play of the other train can't cheat by driving forward, since the track never leads from a place to the one before it.

**Turning.** If there is a junction with three long arms, drive in to one arm, back in to the second one and drive forward in to the third one. Without such a junction, look at a place where the train can change from one long arm to another. It has only these two long arms. The next such place along the way also has two, and one of them leads back. So these places lie on one line, and the line has a left and a right end. Each step of the train keeps the heading on this line. Without loops the line never comes back to itself, so the heading never changes.

## What was known

- [Demaine, Eppstein and others, Reconfiguring undirected paths](https://arxiv.org/abs/1905.00518) (2019) treat a train as a path that slides in a graph. To decide whether it gets from one place to another is PSPACE-complete in general. It is quick for short trains and on tracks without loops. They don't tell the two ends of the path apart, so turning around is not asked. Read: definitions and theorems through a summary of the paper.
- [Gupta, Sa'ar and Zehavi](https://arxiv.org/abs/1903.02445) (2019) treat the snake that only moves forward, where the last place may be entered while it is being left.
- [Parity conditions for one-way rail networks](https://arxiv.org/abs/2308.10044) (2023) decide for common switches whether a track has a fixed direction. A train is then never able to turn, however it is driven.
- Sorting with sidings is the theory of stacks and queues, and crossing rings of beads are covered by `cyclic_shifts` in [known.md](../../index/known.md).
- The states of a train on a directed track, with forward steps, are the iterated line digraph of the track.

No earlier statement of results 1, 5 or 7 was found in the index of this repository or in a short web search for sliding paths, snakes, railway mazes and turning trains.

## What is not covered

- A car half way between two pieces, and the length of a real car in a curve.
- Common switches, where only two of the three pairs of links are smooth, in result 7.
- Tracks with loops in result 7. There a loop can also turn the train.
- What keeps a train from backing up. In a real toy this is a ratchet, which has the role of the one latch in `proofs/OneLatch.lean`.
- A track drawn flat. The lines of the station track may cross and then need bridges.
- Trains that are uncoupled.
- Whether a real chain can be pushed without jamming in its groove.

## For a designer

**The building block: a chain in a groove as a tape.** One push moves all links. The chain writes the last steps of its way while it goes forward, and it reads them back while it goes back. On the double ring of point 6 each link does the work of one hidden part with two places. The chain saves no parts, since each link is a part too. It saves hands. The player sees one tab and no hidden parts have to be read.

**One combination to try.** Put a ratchet that can be lifted on the first link. With the ratchet down the chain moves one-way and the tab is a simple maze. Lift it and the chain backs out the way it came in, for as many steps as it has links. After that the last link may choose another way. A lock can ask for a certain way in, and test it on the way out.

**Three arms.** In a flat chain puzzle without loops, the lengths of the arms at one junction decide whether the chain can be turned around. An arm that is one link too short makes the goal impossible, and by eye it is hard to see.

## Open

- Common switches in result 7. First step: join only some pairs of links at each junction and check all tracks with up to nine places. The guess is that the train turns exactly when at some junction that it reaches the long arms can't be split into two groups so that only arms of different groups are joined.
- The fewest pieces of track for a puzzle with N positions and a train of given length. The station track uses m + 2 pieces for each position. First step: find a shorter track for a ring of three positions with three cars.

## Second reading

| Claim | Verdict |
| --- | --- |
| 1 and 2, `same_track`, `trains_exactly` | Right. They hold from every place where the train can stand, also when it lies across two stations. |
| 3, 4, `forward_small`, `forward_forgets` | Right. Point 4 needs one more condition, which Lean has and the text had left out. |
| 5, `record` | Right. The conditions can be met, for example by the double ring of point 6. |
| 6, `bit_in_every_car` | Right for this track and for parts with two places. The text for designers gave it for every track. |
| 7, `turns_iff` | Right. A program that does not use the proof agrees on all tracks without loops with up to nine places and trains of two to five cars. The short answer spoke of arms as long as the train. One link less is enough. |

The model is fair for blocks that are pulled along a groove by whole lengths, with T-shaped or Y-shaped junctions. A railway switch is different, as the note says. "Forward only" is a rule here, and a real train needs a ratchet for it. The Lean file is unchanged, was run again after `Motion.lean` and uses only the three usual axioms. The search of the repository found no other note on trains.
