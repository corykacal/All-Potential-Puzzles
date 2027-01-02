# Filing: LastLight

Accepted by Lean 4.12.0. Number of sorry: 0. Axioms: propext, Classical.choice, Quot.sound. About 40 seconds to compile. Imports: NestedTracks.

File: `proofs/LastLight.lean`. It needs `proofs/NestedTracks.lean`, which waits in `handoff/overlooked/written2/proofs/`. File that one first or in the same commit.

## Row for index/lean.csv

```csv
LastLight,last_light exact_loss all_go_dark enough finish solvable,"On the n tracks of Last Light the least possible largest loss of lights is exactly n-1 for every budget of beats that allows a play: every play has a moment with n-1 lights on and a later one with none, and some play of no greater length never loses more; for any n tracks that end in a climb no more than n-1 is ever forced",NestedTracks,cost example
```

## New entry for index/theorems.md

The note has no entry there yet, only the row `last` in research/families.csv.

```markdown
### last_light
- status: lean
- where: research/puzzles/sacrifice.md; proofs/LastLight.lean `last_light` `exact_loss` `all_go_dark` `enough` `finish` `solvable`
- says: n followers on one bar each light a lamp on their final climb. On an explicit family of tracks every play, however long, reaches a moment with n-1 lights on and a later moment with none. So at least n-1 lights must be lost at once, and for every budget of beats that allows a play some play loses no more. For any n tracks that end in a climb the forced loss is never more than n-1. The bound holds for all heights that leave room and all odd numbers of crossings.
- limits: Logic of the heights only. The least number of beats, the least number of single extinctions, the number of shortest routes and the two marks are on paper. The mechanism is not built.
- for: cost example
- needs: NestedTracks
```

## Row of research/families.csv

In row `last` replace the evidence word `proof` by `lean`. Everything the row says is now in Lean. Row `marks` stays `proof`.

## Sentences to change

The note does not say whether it has a Lean proof. In research/puzzles/sacrifice.md, after the sentence "Then **R(k) = n − 1 for every extra budget k ≥ 0**.", add

"*In Lean.* [LastLight.lean](../../proofs/LastLight.lean) proves this for every n (`last_light`), for all heights that leave room and all odd numbers of crossings (`exact_loss`), and the bound n − 1 for any n tracks that end in climbs (`enough`). The count L of extinctions, the length T, the number of routes and the two marks are not in Lean."

## Errors or gaps in the note

None. The 51-beat solution card for n = 2 was checked too, with the light of B on at beat 11 and out at beat 22.

Two remarks:

* The bound has a shorter proof than the one in the note. At height H-1 every track except the first is on its final climb, and at height 1 every track except the first is on its first climb. The first follower must pass its peak at H-1 and later its last low turn at 1. Neither the path of positions nor the map back from the zigzags is needed for the bound.
* Both bounds hold for n = 1 as well, where the forced loss is 0.
