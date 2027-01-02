# Five new puzzle ideas, drawn and solved but not built

**Unfinished.** Each idea is a familiar object that is plainly stuck or out of order. A full search of the rules gives each depth below. Nobody has judged the pictures yet, and nothing is printed. The shapes are sketches for a picture and not parts for a printer.

Every folder has `start.png`, `win.png`, `idea.md` and the small program that finds the puzzle and its shortest solution.

| Idea | Goal | What you move | Shortest solution | Random play | Theory it uses | Weak point |
| --- | --- | --- | --- | --- | --- | --- |
| [Roundup](roundup/idea.md) | Get all the ducks onto the pond | One red fence. Its walls push the ducks | 28 steps with 22 turns | 0 wins in 60 runs of 20,000 steps | `tilt_one_step`, `shared_controller`, `careful_words` | Ducks can drift on a smooth floor, so each square has a shallow dimple. Whether the dimple centres a duck is an assumption |
| [Sword in the Stone](sword/idea.md) | Pull the sword out of the stone | The sword: slide, turn by quarters, lift, push back down | 31 moves | half of all runs need more than 975 moves | `one_body_contacts`, `grid_motion`, `farthest_state` | A tilted sword may find a shorter way. Long arms may bind |
| [Crossed Bolt](bolt/idea.md) | Get the three nuts off the bolt | One nut at a time. Two pegs follow visible grooves | 23 turns | 6 % of runs win within 2,000 steps | `pair_relay`, `every_rule` | The nuts cover the grooves they stand on, so planning means turning the bolt over |
| [Roped](climbers/idea.md) | Bring both climbers to the summit | Either climber. The cord catches on trees | 28 slides, 17 without the cord | 84 % of runs win within 1,000 moves | `rope_station`, `rope_memory` | Too easy for careless play so far |
| [Airlock](airlock/idea.md) | Get the astronaut out of the rocket | Coloured cargo that slides | 22 slides | half of all runs need more than 616 moves | `false_twin` | A sliding block tray in costume |

## Next step

1. Show each pair of pictures, without words, to fresh judges, as [the guide](../../guides/finding_good_puzzles.md) says.
2. An idea with 6 or more moves to `lab/<name>/` and gets real parts. Write what the judges said into the guide.
3. Record the others in `research/open_questions.md` or `index/dead_ends.md` with the reason, and delete this folder.
