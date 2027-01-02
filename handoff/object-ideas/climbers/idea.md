# Roped

**Goal:** Bring both climbers to the summit.

**Hand:** slide either climber along the grooves. One hand suffices.

**What stops a move:** the cord pulls tight around a tree. You see it. Progress is height. To reset, slide back down; every move reverses.

**Theory:** a position is two places plus how the cord winds round the trees. Near `rope_station`, `rope_memory`, `hand_thread`. Related: [homotopic Fréchet distance](https://jeffe.cs.illinois.edu/pubs/frechet.html).

**Depth, measured by full search:** 28 slides, 17 without the cord, 220 positions. Five slides go downhill. Random play wins within 1,000 moves 84% of the time. Shallow beside the cube.

**Generator:** varies tracks, trees and cord length. Searching back from the summit guarantees a solution and the exact minimum. Remake this board: `node roped.js 35 1 2000`.

**Closest known:** [Premier de cordée](https://boardgamematcher.com/it/game/premier-de-cordée), a board game with roped climbers; [wire-and-string puzzles](https://en.wikipedia.org/wiki/Disentanglement_puzzle). Only a few searches made.

**Build, not designed or tested:** about 212 x 176 mm. Two-layer board, five trees, two climbers, flag, 85 mm cord. Print flat; trap each climber's foot under the groove lips, knot the cord into both, press in the trees. The pictures show plain open grooves.

**Jams:** at friction 0.6, half a turn round a trunk multiplies the pull 6.6 times. Slack may snag under branches.

**Weakest point:** too few positions, and the cord adds only 11 slides. Slack can be lifted over a tree, which cheats. Cord length must hold within 2 mm.
