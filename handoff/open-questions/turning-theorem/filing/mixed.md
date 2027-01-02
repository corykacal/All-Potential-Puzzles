# Filing note: sliding and turning together

Files: research/universal/mixed_motion.md, proofs/MotionMap.lean, proofs/TurningTwin.lean, lab/mixed_motion.py, lab/test_mixed_motion.py.

Link the note from research/README.md under universal.

## For index/theorems.md

### mixed_motion
- status: written
- where: research/universal/mixed_motion.md; proofs/TurningTwin.lean `slide_or_turn`
- says: Every mechanism of finitely many rigid parts with polynomial shapes and a polynomial reading is a finite reversible puzzle. Its positions are the rooms, which are the connected pieces on which the picture stays the same. A continuous motion with exactly k changes of the picture exists exactly when the puzzle has a walk of k moves. A closed box of blocks that only slide is the same puzzle, and so is a box of shafts that only turn, both under continuous motion with many parts moving at once. With rooms named by m bits and g gates that recognize touching rooms, 14m+10g+7 moving parts are enough.
- limits: Both halves are in Lean, given a finite map (`motion_map_lean`, `turning_twin`). That solids have a finite map is published. The outline of a turned fan is written. Rooms and counts are kept, not loops or travel. Forces, cords and endless screws are not covered. The number of rooms is finite but can be exponential in the number of parts.
- for: M T
- needs: finite_motion_map motion_map_lean turning_twin

### turning_twin
- status: lean
- where: proofs/TurningTwin.lean `turning_twin` `slide_or_turn`
- says: Take any mechanism with a finite map, such as one whose parts slide, turn and tumble. There is a plan for a box of shafts with flat fans that only turn. Between any two poses of the box a continuous motion with exactly k changes of the picture exists exactly when the mechanism has a continuous motion with exactly k changes between the two arrangements that the poses stand for. Every arrangement is met up to motions that change nothing. `slide_or_turn` says this together with the same for blocks that only slide.
- limits: The finite map of solids is published and not in Lean. Lean takes four outline properties of a fan as given, and that a sector of a disc has them is written (`crossed_shafts`). Changes of the shafts are counted by an observer who may write either place near a border. Bearings are not modeled.
- for: M T
- needs: motion_map_lean crossed_shafts

### motion_map_lean
- status: lean
- where: proofs/MotionMap.lean `sliding_twin` `moves_iff_route` `moves_iff_walk` `tame` `sliding_box`
- says: Take any space of arrangements with any reading and a finite list of cells. A cell shows one picture, is joined inside, and from a limit of a cell a motion leads straight into it. Then a continuous motion with exactly k changes exists exactly when the finite reversible puzzle of rooms has a solution with k moves. There is a closed box of loose blocks that only slide such that continuous motions of the box with exactly k changes match continuous motions of the mechanism with exactly k changes, between any two arrangements. In both all parts may move at once. A motion with infinitely many changes can be replaced by one with finitely many.
- limits: That solids with polynomial shapes have such cells is published (finite_motion_map and the curve selection lemma) and not in Lean.
- for: M T
- needs: grid_motion universal_puzzle_lean plates_on_rods

### one_hidden_part
- status: written
- where: research/universal/mixed_motion.md; lab/mixed_motion.py
- says: One hidden part that touches the switches one at a time enforces "at least one of n switches is on" exactly when the complete graph on n points can be obtained from a graph drawn without crossings in the space of places of that part. So a straight slider serves at most 2 switches, a dial 3, a plate that slides in two directions 4, a key that slides and turns 4, a part that turns about two axes 7, and a part with three freedoms any number. Four switches are the smallest case in which a key beats every slider and every dial.
- limits: The switches do not touch each other. The upper bounds hold for all shapes. For the constructions the contacts are prescribed, and real parts are described only for the key. The case of a straight slider is `one_hidden_bar`.
- for: M limit bound
- needs: string_graphs

### dial_loops
- status: written
- where: research/universal/mixed_motion.md
- says: If one hidden part enforces "at least one of n switches is on" and a switch that is on is out of its way, then the space of arrangements deforms to the space of places of the hidden part. So every hole of that space is an idle loop. A dial that can make no net full turn in any closed motion can be replaced by a straight bar with the same contacts repeated, and a dial that can make one has a loop that cannot be shrunk.
- limits: The second part speaks of contacts and not of the shape of the teeth. For many parts with one freedom see research/bars/idle_loop.md.
- for: M limit

### stop_count
- status: written
- where: research/universal/mixed_motion.md; lab/mixed_motion.py
- says: One chosen arrangement in every room is a complete list of useful stops. Two turned blocks have disjoint interiors by the signs of 384 polynomials of degree at most 3. With the bound of Basu, Pollack and Roy a flat key among ten rectangles has at most 1.9e10 rooms and a burr of six pieces of five blocks at most about 1e182. If a single dial turns, at most 2ds angles matter. The count must be exponential in the number of parts: 234m-83 parts can force 2^m-1 changes.
- limits: The bounds are far from the true numbers.
- for: limit bound
- needs: mixed_motion motion_map_size

## For index/lean.csv

MotionMap,sliding_twin moves_iff_route moves_iff_walk tame sliding_box,Every mechanism with a finite map of its arrangements is a finite reversible puzzle under continuous motion and a closed box of sliding blocks has continuous motions with the same numbers of changes of the reading,GridMotion UniversalPuzzle PlatesOnRods,M T
TurningTwin,turning_twin slide_or_turn,Every mechanism with a finite map is the same puzzle under continuous motion as a closed box of sliding blocks and as a box of shafts that only turn with the same numbers of changes of the picture,GridMotion UniversalPuzzle PlatesOnRods MotionMap CrossedShafts,M T

## For index/known.md

### sign_cells
- cite: Basu, Pollack, Roy, On the Betti numbers of sign conditions, Proceedings of the AMS 133 (2005), https://www.math.purdue.edu/~sbasu/proc-ams.pdf; Barone and Basu, Refined bounds on the number of connected components of sign conditions on a variety, https://arxiv.org/abs/1104.0636
- says: s polynomials of degree at most d in k variables cut a real variety of dimension k', defined in degree at most d, into at most the sum over j up to k' of C(s,j) 4^j d (2d-1)^(k-1) connected pieces with constant signs (Theorem 1.1).
- read: theorems
- gives: An explicit bound on the number of rooms of a mechanism.
- limits: An upper bound. It is sharp up to a constant to the power k.
- use: `stop_count` in research/universal/mixed_motion.md.
- for: bound

### mechanism_places
- cite: Faltings, Qualitative kinematics in mechanisms, IJCAI 1987, https://ijcai.org/proceedings/1987/86; Sacks, Model-based kinematic simulation, 1992, https://www.qrg.northwestern.edu/papers/Files/qr-workshops/QR92/Sacks_1992_Model-Based_Kinematic_Simulation.pdf
- says: The space of arrangements of a machine is cut into regions with the same contacts, and motions are described by the regions they pass.
- read: secondary
- gives: The idea of a graph of places for real machines.
- limits: No theorem about exact counts of changes or about replacing sliding by turning.
- for: example

### linkage_universality (exists, one line to add)
- read: theorems
- limits: Bars may pass through each other. No reading, no size, no solids. King, https://arxiv.org/abs/math/9807023: with ropes one copy is enough and inequalities are allowed (Theorem 3).
- where: add research/universal/mixed_motion.md

### links_only_logic (exists, one line to add)
- where: add research/universal/mixed_motion.md. It is the nearest design in which turning replaces sliding. It has no theorem that one kind of joint can replace the other.

### chinese_rings_length
- cite: An exploration of sequence A000975, https://arxiv.org/abs/1608.08245
- says: The positions of n Chinese rings form one path. Taking all rings off takes 2^(n+1)/3 ring moves, rounded down.
- read: secondary
- gives: A real puzzle whose shortest solution is exponential in the number of parts.
- limits: Counts moves of single rings.
- for: example bound

## For research/universal/subtheorems.md, item 2

The sentence "This is a short deduction and has not been written out" can be replaced by a link to mixed_motion.md.

## Dead ends

### mixing_adds_puzzles
- tried: Find a puzzle that parts with both kinds of motion can play and parts with one kind cannot.
- why: There is none. Sliding alone and turning alone each play every finite reversible puzzle with the same counts.
- where: research/universal/mixed_motion.md
- instead: Ask for the number of parts (`one_hidden_part`) or for idle loops (`dial_loops`).
- for: M

### counting_floor_readings
- tried: Count changes under continuous motion for any machine of switches.
- why: Two switches may pass their middle at the same moment, and the reading then jumps over a position. It works for machines with one pointer, where a single switch changes the reading.
- where: research/universal/mixed_motion.md
- for: M

## For research/open_questions.md

| [One hidden part with two turning freedoms](universal/mixed_motion.md) | On paper a part that turns about two axes serves seven switches, and a key that slides and turns serves four. | (M bound) Draw a real gimbal part with seven bolts. Then ask how many switches two hidden parts can serve when each has two freedoms. |

Narrowed: "Hidden dials instead of hidden bars". One dial serves at most three switches, also under continuous motion and for dials of any shape.
