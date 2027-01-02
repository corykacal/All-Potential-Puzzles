# Puzzle searches

Small programs behind the numbers in [turning ideas](../../../research/puzzles/puzzle_ideas_turning.md), [sliding ideas](../../../research/puzzles/puzzle_ideas_sliding.md) and some built puzzles. They search the rule of a puzzle, not its printed shape, unless the table says so. The code is dense. Read the first lines of a file for its model.

Run everything from this folder. Python files need Python 3, and `snug_fit.py`, `comeback*.py` and `gimbal_lock_keyhole.py` also need numpy. Compile the others like this, then run the line in the table with `./` in front:

```
g++ -O2 -std=c++17 -o dome_search dome_search.cpp
gcc -O2 -o NAME NAME.c -lm
```

Searches with a time limit can find another board on another computer. `data/` holds the example boards.

| File | What it does | Run |
|---|---|---|
| `about_face_search.cpp` | About Face. Searches boards, then prints route, loops, loose islands and a nudge test. | `about_face_search 2 6 1 1 0` (radius, search seconds, nudge seconds, seed, penalty) |
| `all_rise.py` | All Rise. Shared solver and plate generator. | imported by all_rise_search.py |
| `all_rise_check.py` | All Rise. Second solver for the three and four knob plates. | `python all_rise_check.py` |
| `all_rise_search.py` | All Rise. Searches plates of knob mazes. | `python all_rise_search.py 3 4 8 20 1` (knobs, columns, levels, seconds, seed) |
| `bearings_check.py` | Bearings. Second solver for the example maze, printed in the file. | `python bearings_check.py` |
| `bearings_search.c` | Bearings. Makes cylinder mazes and prices being lost on the map. | `bearings_search 12 5 2 50 1` (columns, rows, mazes, improvement steps, seed) |
| `clean_break_census.cpp` | Clean Break. Depth of every set of slice widths. | `clean_break_census 12 8 8 8` (units round, fewest slices, most slices, widest slice) |
| `clean_break_profile.py` | Clean Break. Joints right along the shortest solution, for chosen widths. | `python clean_break_profile.py` |
| `clover_full.cpp` | Clover. Full map of 17,153,136 arrangements. | `clover_full 1` (1 = height arches, 2 = shaped doors, 0 = none) |
| `clover_rhythm.cpp` | Clover. Lazy play: how many mixes a fixed rhythm solves. | `clover_rhythm 1 4` (rule as above, outer posts per leaf) |
| `clover_sizes.py` | Clover. Rotor radius and slack for a chosen foot. | `python clover_sizes.py` |
| `comeback.py` | Comeback. Shared positions and weights. | imported by the two programs below |
| `comeback_count.py` | Comeback. Counts weight sets that balance in one way. | `python comeback_count.py` |
| `comeback_level.py` | Comeback. Balance sums on the triangular grid. | imported by comeback.py |
| `comeback_noise.py` | Comeback. How often printing errors spoil the verdict. | `python comeback_noise.py` |
| `crown_full.cpp` | Crown. Full map and lazy play for a ring, a table of four and a low opening. | `crown_full PATTERN 1` (height of each post round the ring, tallest that passes) |
| `dome_centre.cpp` | Dome. How much depends on the centre post. | `dome_centre data/dome_easy.txt` |
| `dome_search.cpp` | Dome. Searches corners and scoops for a wanted average number of clicks. | `dome_search 14 0 6 1` (average clicks, 0 = to the dome or 1 = dome to flower, seconds, seed) |
| `egg_check.py` | Egg. Second solver for four width sets. | `python egg_check.py` |
| `egg_search.cpp` | Egg. Depth and shortest solutions for one set of slice widths. | `egg_search 6 1122 1122` (steps round, pointed widths, blunt widths) |
| `elbow_room_check.py` | Elbow Room. Second solver for both examples, with and without locks. | `python elbow_room_check.py` |
| `elbow_room_search.cpp` | Elbow Room. Searches wheel bites with few shortest solutions. | `elbow_room_search five 4 1 8 20 3` (five or six wheels, seconds, seed, fewest turns, most turns, solutions) |
| `flipside_check.py` | Flipside. Second solver for four boards, with random rolling. | `python flipside_check.py` |
| `flipside_search.cpp` | Flipside. Searches two-sided mazes with shared tipping bridges. | `flipside_search 4 3 3 4 9 1 0.5` (seconds, rows, columns, most bridges, most holes, seed, penalty) |
| `freewheel_full.cpp` | Freewheel. Full map for any two rings and doors. | `freewheel_full 12 4 12 4 0,0` (ring, second crossing, ring, second crossing, door places) |
| `gimbal_lock_fine.c` | Gimbal Lock. Searches the three-part keyholes. | `gimbal_lock_fine 4 28 4 1` (moving parts, turns, seconds, seed) |
| `gimbal_lock_keyhole.py` | Gimbal Lock. Which flag angles pass a keyhole, by ring size. | `python gimbal_lock_keyhole.py` |
| `gimbal_lock_sturdy.c` | Gimbal Lock. Searches the sturdy keyholes. | `gimbal_lock_sturdy 4 19 4 1` (moving parts, turns, seconds, seed) |
| `giveway_search.cpp` | Give Way. Solves boards, or searches for new ones. | `giveway_search eval data/giveway_small.txt data/giveway_showpiece.txt` |
| `hourglass_check.py` | Hourglass. Second solver, in millimetres, for the example board. | `python hourglass_check.py` |
| `hourglass_half.py` | Hourglass. Lets wheels rest between clicks, with the toy on its side or fast spins. | `python hourglass_half.py` |
| `hourglass_search.c` | Hourglass. Searches notches, teeth and holes, with fast hands allowed. | `hourglass_search 3 3 3 9 3 1 14` (seconds, wheels, bars, clicks, bar stops, seed, moves) |
| `keybunch_latchkey_check.py` | Key Bunch and Latchkey. Second solver for three example designs. | `python keybunch_latchkey_check.py` |
| `keybunch_search.cpp` | Key Bunch. Searches tooth heights for keys on one ring. | `keybunch_search 3 9 5 4 1 0 0.01` (keys, stops, ring heights, seconds, seed, lean, weight) |
| `latchkey_search.cpp` | Latchkey. Searches slot routes and walls on both faces. | `latchkey_search 3 4 1` (stops across, seconds, seed) |
| `lift_check.py` | Lift. Second solver, and a drawing of the grooves. | `python lift_check.py data/lift_35.txt` |
| `lift_lazy.h` | Lift. Lazy players used by lift_search.cpp. | included, not run |
| `lift_search.cpp` | Lift. Searches groove mazes on turning posts. | `lift_search 3 6 6 4 1 0.01` (posts, headings, levels, seconds, seed, weight) |
| `locksmith_check.py` | Locksmith. Solves and plays the three example locks. | `python locksmith_check.py` |
| `locksmith_players.py` | Locksmith. Two simulated players, one who reasons by lane. | imported by locksmith_check.py |
| `locksmith_return.py` | Locksmith. Which key shapes a solved key can reach. | imported by locksmith_check.py |
| `locksmith_search.c` | Locksmith. Searches rails for a wanted number of strokes. | `locksmith_search 5 3 3 4 1 12` (pegs, slots, depth, seconds, seed, strokes) |
| `locksmith_sizes.py` | Locksmith. Stroke, rail and groove sizes that survive 0.2 mm errors. | `python locksmith_sizes.py` |
| `locksmith_solve.py` | Locksmith. Second solver, written from the rules. | `python locksmith_solve.py` |
| `maze_iris_check.py` | Maze Iris. Second solver for the example ring. | `python maze_iris_check.py` |
| `maze_iris_search.c` | Maze Iris. Searches one slotted ring that drives three blades. | `maze_iris_search 3 24 4 3 1 20 2` (seconds, clicks, rows, blades, seed, moves, longest loose wall) |
| `moonlock_search.cpp` | Moonlock. Searches bite sets for a ring of six moons. | `moonlock_search search 2 1 8` (seconds, seed, turns) |
| `moonstone_census.cpp` | Moonstone. Searches all 4,096 lobe patterns on six caps. | `moonstone_census cube` |
| `moonstone_example.py` | Moonstone. Example pattern, its start and a 20-turn solution. | `python moonstone_example.py` |
| `overhand.c` | Overhand. Shapes, closures and blocked turns of one chain. Lengths in 9 mm units. | `overhand eval 0.9 0.25 -z6 +x2 -y4 +z4 +y7 -z2 -x5 -y5 +x7 +y2 +z4 -x4` (bar radius, lift, arms) |
| `overhand_knot.c` | Overhand. Knot test and clearances used by overhand.c. | included, not run |
| `peppermill_even.cpp` | Peppermill. Exact depth with equal shafts and one spare barrel. | `peppermill_even 3 3` (shafts, barrels per shaft) |
| `peppermill_uneven.cpp` | Peppermill. Exact depth with any shaft depths. | `peppermill_uneven 3 3 3 3 3 3 3 3 3 3 1` (shafts, upper depths, lower depths, barrels of each kind) |
| `pinwheels_check.py` | Pinwheels. Second solver for a four wheel, a five wheel and an older eight wheel board. | `python pinwheels_check.py` |
| `pinwheels_eight_check.py` | Pinwheels. Second solver for the eight wheel board, with each wheel left open. | `python pinwheels_eight_check.py` |
| `pinwheels_search.cpp` | Pinwheels. Searches wheels, filled streets and seats. | `pinwheels_search 2 2 black 3 1 500 2` (rows, columns, which blocks, seconds, seed, cap, restarts) |
| `progress_only.cpp` | Dome, Ribbon Cube and Word Tower. A player who only makes visible progress. | `progress_only dome data/dome_easy.txt, or progress_only tower data/word_tower_love_12.txt` |
| `ribbon_cube_search.cpp` | Ribbon Cube. Searches straps and corners, with half-turned faces checked. | `ribbon_cube_search 2 1 0 2` (designs, seed, chance of a round corner, free faces) |
| `roundblock_corner.c` | Round the Block. Every position and angle of one half-moon at a crossing. | `roundblock_corner 16 15.2 0` (street width, radius, shut arms) |
| `roundblock_search.c` | Round the Block. Exact distances from the solved board. | `roundblock_search 2 2 - 1,1 22` (blocks across, blocks down, shut streets or -, home block, table size) |
| `roundhouse.py` | Roundhouse. Solver for a turntable, three sidings and four sliders. | `python roundhouse.py` |
| `roundhouse_cords.py` | Roundhouse. Finds cord crossings where every wrong parking breaks two cords. | `python roundhouse_cords.py` |
| `roundhouse_goal.py` | Roundhouse. Positions and depth of both example boards. | `python roundhouse_goal.py` |
| `snug_fit.py` | Snug. Overlap test of all 64 positions and worst rattle. Needs numpy. | `python snug_fit.py` |
| `snug_search.cpp` | Snug. Makes three plate mazes at several difficulty targets. | `snug_search 2 1` (seconds per target, seed) |
| `somersault_check.py` | Somersault. Solves the three example boards from the pit beside the door. | `python somersault_check.py` |
| `somersault_search.cpp` | Somersault. Searches pit depths and shut lanes. | `somersault_search 3 3 1 1 2 1 10` (width, height, 1 or 2 special legs, shut lanes allowed, seconds, seed, rolls) |
| `stopper_search.cpp` | Stopper. Searches block sets with one way in and a flush last block. | `stopper_search 4 2 4 3 6 1` (blocks, empty cells, seconds, smallest hole, largest hole, seed) |
| `strongbox_search.c` | Strongbox. Searches the 12 edge tables for a wanted depth. | `strongbox_search 3 18 1 1 1 1` (seconds, moves, three weights, seed) |
| `talon_check.py` | Talon. Second solver for the example ring, written in the file. | `python talon_check.py` |
| `talon_search.py` | Talon. Searches ring teeth for a number of claws. | `python talon_search.py 5 5` (claws, seconds) |
| `three_crowd_clean.cpp` | Three's a Crowd. Searches gear kits with no dead ends. | `three_crowd_clean 3 1` (seconds, seed) |
| `three_crowd_gears.cpp` | Three's a Crowd. Moves of one gear kit with real tooth outlines. | `three_crowd_gears 000101100011001 100111111111111 100101010110101 0.3,0` (three tooth masks, backlash and extra distance) |
| `three_crowd_gears.h` | Three's a Crowd. Tooth outlines used by the other two programs. | included, not run |
| `three_crowd_random.cpp` | Three's a Crowd. Random clicking on one gear kit. | `three_crowd_random 000101100011001 100111111111111 100101010110101` |
| `turncoat_brick.c` | Turncoat. Hinge and brick geometry used by turncoat_check.c. | included, not run |
| `turncoat_check.c` | Turncoat. Counts bricks and near misses over all 177,147 hinge settings. | `turncoat_check 4 8 10 11 9 5 1 3 7 6 2 0 11110130113 02220220202` |
| `turncoat_swing.c` | Turncoat. Sweeps every swing with the two-pivot link, studs and chamfers. | `turncoat_swing "4 8 10 11 9 5 1 3 7 6 2 0" 11110130113 02220220202 1 15` (cells, hinges, goal, studs, seconds) |
| `two_step_grid.h` | Two-Step. Moves with both feet, used by two_step_search.cpp. | included, not run |
| `two_step_places.h` | Two-Step. Places and grooves used by two_step_grid.h. | included, not run |
| `two_step_search.cpp` | Two-Step. Searches grooves for a bar that walks on two feet. | `two_step_search 2 4 1 len 2` (radius, seconds, seed, goal measure, nest rule) |
| `word_tower_search.cpp` | Word Tower. Makes a tower for one or two four-letter words. | `word_tower_search LOVE - 12 4 1` (word, second word or -, average turns, seconds, seed) |

**Checked when filed.** Every program compiled or ran, and the short examples gave the numbers in the notes wherever the example is the same board. Three long runs were not repeated to the end:

- `clover_full.cpp` (17 million arrangements) did not finish in 40 seconds.
- `freewheel_full.cpp` was repeated only for small rings: `8 3 8 3 0,0` has 84,084 arrangements, at most 18 pushes, and `10 3 10 3 0,0` has 1,969,110, at most 23. The line above is the full size. Its second crossing (place 4) is assumed, so try others if the longest is not 46.
- `roundblock_search.c` was repeated with one marked block. Two marked blocks (`0,0,1,1`) need a table size above 24 and much longer.

Built puzzles carry their own solver and test in `lab/engine/<name>/`, which is the authority for their present levels.
