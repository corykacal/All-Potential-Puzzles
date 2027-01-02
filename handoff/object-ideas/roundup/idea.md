# Roundup

**Get all the ducks onto the pond.**

**Hand.** Slide the red fence one square at a time. It moves as one piece.

**What moves or stops.** Ducks stand still until a fence wall reaches them. That wall takes them along, and a pushed duck pushes the next. The rim stops the fence.

**Theory.** In the fence's view this is `tilt_one_step`. Also `shared_controller`, `careful_words`; `crossbar_push` (every wall joins the fence), `two_corner_friction`.

**Depth, measured by exact search.** 28 steps, 22 turns, 2,101 positions, no dead ends. Random play won 0 of 60 runs of 20,000 steps. Without inner walls: 6 steps.

**Generator varies** inner walls, duck count, board size.

**Closest.** [Particle computation](https://arxiv.org/abs/1402.3749), [Tilt Puzzle](https://demonstrations.wolfram.com/TiltPuzzle/), [Fence the Sheep](https://www.cs.brandeis.edu/~storer/JimPuzzles/ZPAGES/zzzFenceTheSheep.html). Two short searches found no moving-fence version.

**Build.** 150 mm square. Board, blue inlay, fence, four ducks. Fence prints upside down; four pins run in floor grooves and keep it square. Lay it centred, then drop a duck in each corner.

**Jams, friction 0.6.** By hand calculation, pushing one grip needs pins 71 mm apart; they are 88. In a simple flat model, ducks drift: on a smooth floor 4 of 10 replays ended wrong. With dimples assumed to centre ducks within 3 mm, all 30 (friction 0 to 0.6) ended right (`flock.js replay`). Feet 16.8 mm, bellies 21.2 mm.

**Weakest point.** The dimples are untested: they must catch a duck yet release it. Fingers can also push ducks directly.
