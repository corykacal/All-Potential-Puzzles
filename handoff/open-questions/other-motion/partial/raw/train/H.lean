-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Trains: a row of joined blocks on a track.

Prepend `Motion.lean`.

A train of `m + 1` cars stands on a track. The engine rolls on to a free piece of track and every
car takes the place of the car ahead. Backing up is the same in reverse. No two cars share a place.
Toy trains, captive chains of blocks and the snake in a maze move like this. So a train knows the
last `m` steps of its way. This file says what that is worth.

What is proved:

* `same_track`. Every puzzle has a track on which a train of any given length is this puzzle, with
  its one-way moves, as long as it only drives forward. The engine shows the position. If the same
  train may also back up, the same track is the puzzle with every move made reversible. So
  "forward only" does the work of the one latch in `OneLatch.lean`.
* `trains_exactly`. A finite puzzle is a train that may back up, on some finite track, exactly when
  each of its moves can be reversed. The length of the train does not matter.
* `forward_small`, `shunt_small` and `shunt_fair`. On a finite track a train has finitely many
  states, whatever is shown of it. If it may back up, every step can be taken back.
* `forward_forgets`. If the train only drives forward and never runs into itself, the cars behind
  never matter. It plays like the engine alone.
* `record`. If it can always back up, and the links of the track are driven in one direction only,
  all cars matter. Two trains play alike only if they stand on the same places, although only the
  engine is seen. Backing up shows the way again in reverse, like a tape.
* `bit_in_every_car`. On two parallel rings with switches a train of `m + 1` cars plays like the
  engine alone when it drives forward only. When it may back up, every mechanism of parts with two
  places that plays alike has at least `m + 1` parts.
* `turns_iff`. On a track without loops a train can turn around exactly when it can bring one of
  its ends to a junction with three arms, each long enough for all cars but the one on the junction.

Words. `H` is the set of pieces of track, each with the heading in which a car stands on it. `spot`
forgets the heading. In the last theorem the track is a set of places with links between them, and
"without loops" means that whoever leaves a place and never turns sharply does not come back to it.

What was known. Demaine, Eppstein and others, Reconfiguring undirected paths (2019,
https://arxiv.org/abs/1905.00518), treat a train as a path that slides in a graph. To decide
whether it gets from one place to another is hard in general (PSPACE-complete), and easy on tracks
without loops. They do not distinguish the two ends of the path. Gupta, Sa'ar and Zehavi (2019,
https://arxiv.org/abs/1903.02445) treat a snake that only moves forward. A targeted search found no
earlier statement of `turns_iff` or `same_track`. That is not a proof that none exists.

What is not covered. Each step moves every car by a whole piece of track, so a car half way between
two pieces is not treated, and no piece of track has a length of its own. A train can't roll into
the place that its last car is just leaving. Switches are set by the engine and never stand
against a train that backs up. Cars can't be uncoupled. Lines may have to cross on bridges. That
the train only drives forward is a house rule here, and a ratchet has to do it in a real toy. In
`turns_iff` every two links at a junction are joined smoothly, unlike in a common switch.
-/

