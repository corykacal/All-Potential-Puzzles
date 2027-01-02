# Universal puzzle research, theory side: what the first wave produced

Saved 2027-01-02, 01:40 UTC. Twenty research jobs started at 20:51 UTC on January 1. A restart of the cloud container stopped ten of them after 36 minutes and the usage limit stopped eight more about two hours in. Two finished. Everything they wrote is in this folder, finished or not. Scratch work (searches, drafts, logs) is in `scratch/<job>.zip`.

**How to read the labels.** *Lean* means that Lean 4.12 accepts the proof with its three standard axioms and nothing skipped. *Written proof* means a complete argument in the note, tested by a program on examples, but not checked by Lean and not yet read by anyone else. *Computed* means a complete finite search. Nothing here has been printed or built. No claim of priority is made. Sources that were found are named in each note.

## 1. Accepted by Lean

| Theorem | Exact statement | File |
| --- | --- | --- |
| One maze plays every puzzle | For every finite graph (loops and parallel edges allowed) with n vertices and m edges there is a machine of three sliding bars with rules only between pairs of bars that is exactly that graph. Two of its three flat rules are one fixed comb, used upright and upside down, and only one flat maze depends on the graph. The third bar has three positions. Every room and passage is a tree of poses and no two moves can ever be exchanged. | `lean_mazes/proofs/OneMaze.lean` `one_maze` |
| Three positions are necessary | If the third bar has only two positions, no such machine plays the three houses and three wells graph. So three is the least number that serves every graph. | `lean_mazes/proofs/TwoPositions.lean` `three_needed`, `threshold` |
| Two free mazes and one fixed gate | The first construction with three pages, also exact for every finite graph. | `lean_mazes/proofs/ThreeMazes.lean` `three_mazes` |
| Exact machines keep plays and loops | For any map of a machine onto a graph with these properties, every play projects, every walk lifts from every pose, and two plays are deformable into each other exactly when the walks are. | `lean_mazes/proofs/StepGraphs.lean` `project`, `lift`, `reach`, `exits`, `neighbours`, `homotopy` |
| At least one of k, with pairs only | A row of 2m+3 three-position bars, m of them hidden, is exactly the rule "at least one of m+3 inputs is on": every allowed setting is reachable, connected, and has every allowed exit. | `lean_gates/proofs/PairGates.lean` `relay_exact` |
| Three bars are enough for three | Bars with 2, 3 and 3 positions are exactly "at least one of three", with nothing hidden. | same file, `orThree_exact` |
| Length is needed | If two of the three bars have at most two positions, no pair rules do it, however long the third bar is. | same file, `two_short_bars` |
| One hidden bar is never enough | Three or more two-position switches and one hidden straight bar of any length never give "at least one is on". | same file, `one_hidden_bar` |
| Cost is kept | On an exact machine, every price list for switch changes has the same least value as on paper. | same file, `Exact.cheapest`, `Exact.distance` |
| Night Line, largest forced edit | For hereditary permission rules on n rows at unit prices, the largest stretch two neighboring shortest solutions must differ in is 0 for n up to 4, 2 for n = 5, 6 for n = 6 and exactly 2^(n-3) for every n from 7 on. Three washers reach it. | `o_night/proofs/NightLine.lean`, `NightGap.lean`, `NightReach.lean` |
| Fifteen older written proofs now in Lean | Prices of independent boards add. Every list of switch times occurs. The slope theorem for every finite tilt board. The Bypass board for every switch point. The eleven chambers need exactly one retreat. Exact prices exist exactly when the useful arcs have no directed cycle. Fewest stations equal the shortest common supersequence. Six rows serve any number of planes. Latest possible first ambiguity. Fewest slots for a move limit. Fewest adjustable readings. The peg table through ten passes. Two opposite scans for every rectangle rule. | `lean_audit/proofs/*.lean` (15 files; the files each one needs are listed in `lean_audit/INTEGRATE.md`) |

Checked again after the restart: PairGates (72 theorems) and the fifteen `lean_audit` files compile with standard axioms only.

## 2. Written proofs, not yet in Lean

| Theorem | Exact statement | File |
| --- | --- | --- |
| **One loose part is enough** | For every nonempty finite complex of dimension at most two there are one connected rigid polyhedral body and one connected polyhedral room such that the whole region of captive poses deformation retracts onto a copy of that complex. The record before was four loose bodies. Consequences: every finitely presented group is the group of closed motions of one loose body, and one fixed body in one fixed room has an undecidable loop question. | `o_movers/research/one_body.md` |
| **Every graph from three flat mazes in one piece** | Every finite graph is the map of moves of three joined rods in a cube whose three faces have no loose islands. With n vertices 2n+3, 4n-1 and 3n-1 positions suffice, and two faces depend only on n. | `hole_free/research/hole_free.md` |
| **Every knot** | Every knot, every link and every finite graph drawn in space is the position space of such a cube, up to dead ends and a deformation of space. | `hole_free/research/knot_cube.md` |
| Smallest cube with a loop | It has 2 by 3 by 3 positions and its faces are unique up to symmetry. With two positions in one direction at most floor((b-1)/2) floor((c-1)/2) loops are possible, and this is attained. | `hole_free/research/hole_free_small.md` |
| **The idle loop** | If parts that have one coordinate each and collide only in pairs realize exactly seven of the eight settings of three switches, there is always a closed play that changes nothing visible and cannot be shrunk. | `pair_gates/research/idle_loop.md` |
| Two thirds | For k two-position switches the rule "at least one is on" needs exactly 2k/3 hidden bars, rounded up, for every k from 3 on. | `pair_gates/research/hidden_two_thirds.md` |
| Arrow chain | Without hidden bars, k bars with at most four positions and 4k-4 positions in all do it for every k. | `pair_gates/research/or_bars.md` |
| Smallest three-bar lock | "Any two fit, never all three" needs eight positions and three studs, and no machine is smaller. | `pair_gates/research/two_fit.md` |
| Two positions are easy, three are hard | With two positions per bar every helpful move is safe. With three positions per bar, at most four contacts per bar and a planar contact plan, deciding whether a pose can be reached is PSPACE-complete. | `pair_gates/research/three_positions.md` |
| Every rule on any number of switches | Any set of allowed settings of n switches is realized exactly by hidden straight bars. | `pair_gates/research/three_positions.md` |
| Boards made of missing moves | Put a post where two states are not adjacent. States at distance d are then exactly 2d+2 bar moves apart, and the shape of the board is the clique complex or the closed neighborhood complex of the graph. | `weave_board/research/weave_board.md` |
| No hidden part, never empty | 2n bars with at most four places play every puzzle with n states while neither side is ever empty. | `weave_board/research/keep_one_in.md` |
| Law of bars and travel | To play every graph on n named states, (number of bars) times (places of the longest bar) must be at least n, and 24n is enough for every number of bars from 3 to 6n-1. | `weave_board/research/relay_bars.md` |
| Same law without named states | If no two moves can be exchanged, the product is at least 0.4n for large n and 26n is enough. | `weave_board/research/on_rails.md` |
| Two bars or two places are not enough | Two bars give only flat puzzles, and bars with two places give only contractible pieces. | `weave_board/research/relay_bars.md` |

## 3. Computed by complete search

* Three bars realize all 256 rules on three switches, and four bars realize all 65,536 rules on four switches, without hidden bars (`pair_gates/research/two_fit.md`).
* The least numbers of off positions for "at least one of k" are 2, 5, 8, 11, 14, 16 for k from 2 to 7 (`pair_gates/research/or_bars.md`).
* The smallest boxes for two loops, for K4 and for the first graph that cannot be drawn flat (`hole_free/research/hole_free_small.md`).
* An exact table for the group Q8 x Q8 on 264 slots passes its checker. Its note is not written and it is unconfirmed whether it settles the open question about that group (`o_powers/lab/two_quaternions.py`).

## 4. State of every job

| Job | State | What is missing |
| --- | --- | --- |
| lean_mazes | finished | merge into the indexes |
| o_night | finished | merge into the indexes |
| pair_gates | five notes, program and tests done | final read |
| weave_board | five notes, program and tests done | final read |
| hole_free | three notes, programs and tests done | a fourth note on hidden sliders (`hole_free_bars.md` is linked but not written), merge notes |
| o_movers | one note, program and tests done | an independent reading of the proof, then the next dimension |
| lean_audit | fifteen Lean files, checker and two notes done | merge into the indexes |
| lean_gates | Lean file complete for the theorems above | the two thirds theorem and the arrow chain in Lean |
| three_mazes | programs and tests done | note not written |
| o_powers | program and test done | note not written |
| small_cubes, cube_body, cube_prices, bar_spaces | stopped early | everything, scratch only |
| o_pegs, o_reader, o_orders, o_tilt, o_torsion, v_universal | stopped early | everything, scratch only |
