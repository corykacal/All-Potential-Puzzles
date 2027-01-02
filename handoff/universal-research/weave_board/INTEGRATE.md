# Integration notes for weave_board

Five notes, one constructor, five checkers. Everything uses the standard library only. **Merge the folders pair_gates and lean_mazes first.** Three of the notes link to them, see (g).

| Note | Checker | Time on a loaded core |
|---|---|---|
| research/weave_board.md | lab/test_weave_board.py | 2 s |
| research/keep_one_in.md | lab/test_keep_one_in.py | 6 to 9 s |
| research/relay_bars.md | lab/test_relay_bars.py | 3 to 4 s |
| research/on_rails.md | lab/test_on_rails.py | 2 to 3 s |
| research/one_plate.md | lab/test_one_plate.py | 2 to 4 s |

All import `lab/weave_board.py`. The checkers also share helpers: `test_keep_one_in`, `test_relay_bars`, `test_on_rails` and `test_one_plate` import `test_weave_board`, and the last two also import `test_relay_bars`. They run as `python -B lab/test_x.py` and also as package modules, like the existing ones.

## (a) Rows for research/families.csv

~~~csv
weave_board,A board whose posts are the missing moves,weave_board.md,"Every step costs two, and the trip costs two more",motion,sets of bars that are in on two sides,put one bar in or take one out,single bar in on both sides,walk between two states of any finite graph,bar moves,proof,states at distance d are exactly 2d+2 bar moves apart and 4d with posts within each side,the player keeps one bar in on each side and travel is not measured,weave_shape keep_board relay_bars crossbar decks
weave_shape,Which loops the adjacency board confuses,weave_board.md,Which routes does the board confuse?,motion,cube complex of all legal settings,exchange two moves,homotopy type,compare the board with its puzzle,cycle length,proof,the board is the closed neighbourhood complex or the clique complex and equals the graph exactly without cycles of length three or four or exactly without triangles,one empty side is excluded by rule,weave_board guide_rank contact_cube
weave_census,Adjacency boards of all small graphs,weave_board.md,52 graphs with at most five states,motion,pairs of sets of states,breadth-first search,distances and ranks over two elements,compare with the theorems,settings,census,distances numbers of shortest plays ranks and corridors agree for all 52 graph types with at most five states,one labelling of each graph type,weave_board weave_shape
keep_board,Adjacency board without any hidden part,keep_one_in.md,The complete board,motion,2n bars with at most four places,slide one bar by one place,single bar in on both sides,play every puzzle while no side becomes empty,bars,proof,the machine is exact for every puzzle and without triangles stations and corridors are connected and the cube complex has the homotopy type of the puzzle,a triangle adds loops that no exact machine with parts on tracks avoids,weave_board arrow_chain hidden_two_thirds idle_loop relay_bars
relay_rulers,Three bars for every simple graph,relay_bars.md,The machine is the puzzle,motion,two rulers and a latch,slide one bar by one place,ruler mark that the latch holds,realize every finite simple graph,places,proof,two bars with 3n-1 places and one with three are any puzzle with n states and the shape is exact,a pair list fixes one contact table and loops need an extra state,relay_bars relay_law decks
relay_bars,A long bar replaced by bars that take turns,relay_bars.md,Bars that take turns,motion,pieces of a track with waiting and done places,hand over between two pieces,place of the old bar,shorten every bar of a pair machine,places per bar,proof,any track can be cut with the cube complex kept up to subdivision so three places per bar always suffice,each crossing of a cut costs one more step,relay_rulers relay_law weave_board
relay_law,Bars times places for all puzzles with n states,relay_bars.md,with one reading for all,motion,pair machines with one reading,change the contacts,state named by the pose,play every graph on n named states,bars times places of the longest bar,proof,the product is at least n and 24n is enough for every number of bars from 3 to 6n-1,stations chosen anew for each puzzle are covered only on rails,rails_law relay_rulers relay_bars weave_board
relay_two,Two bars or two places are not enough,relay_bars.md,"Too few bars, too few places",motion,pair machines,slide one bar by one place,homotopy type of a connected piece,find the least travel for a cycle,places per bar,proof,two bars give planar puzzles only and two places on every bar give contractible pieces,pair contacts only,relay_bars guide_rank
rails_board,Three bars on rails for every simple graph,on_rails.md,This machine runs on rails,motion,two rulers and a latch,slide one bar by one place,ruler mark that the latch holds,realize every finite simple graph while no two moves can be exchanged,places,proof,rulers with 3n-1 and 4n-1 places and a latch with three have no legal square and every station is a tree,loops and a third parallel move need an extra state,relay_rulers one_maze_lean play_walk_lean
rails_law,The law of bars and places without a reading,on_rails.md,The law without a reading,motion,pair machines without legal squares,change the contacts and choose new stations,stations chosen anew for each puzzle,play every simple graph with n states,bars times places of the longest bar,proof,the product is at least 0.4n for large n and 26n is enough for every number of bars from 3 to 6n-1,machines in which two moves can be exchanged are not covered,relay_law rails_board relay_bars
plate_kit,Plate with a pin and a box of posts,one_plate.md,Three parts and a box of posts,motion,two slotted bars with a pin and a latch,slide a bar or lift the latch,states at the marks,play every puzzle with at most eight states,removable posts,proposal,28 posts on a 6 mm grid with 132 mm travel serve every simple graph with eight states,calculated layout that has not been printed,relay_rulers contact_cube
plate_fixed,All puzzles in one machine with nothing to set,one_plate.md,Nothing to set,motion,bars with several copies of their track,slide one bar by one place,copy of each bar at the start,contain every graph on n named states as a closed part,places of the longest bar,proof,for every N from 3 to n(n-1)/2+2 the base two logarithm is n(n-1)/(2N) up to 2 log n + 2,named states and no removable part,plate_kit relay_bars relay_law
plate_map,Ten states that contain every puzzle with five,one_plate.md,One map for all,graph,ten vertices and 21 edges,choose five vertices,induced subgraph,contain all graphs with five vertices,vertices,census,all 34 types occur and nine vertices never suffice,the player must stay inside the chosen part,plate_fixed relay_rulers
~~~

## (b) Lines for the topic table of research/README.md

Put them next to the line "Which graphs can become physical mazes?".

~~~
| Can a board show the missing moves of any puzzle as posts? | [A board that shows its own rules](weave_board.md) · [Constructor](../lab/weave_board.py) · [Checker](../lab/test_weave_board.py) |
| What does it cost to keep at least one bar in? | [Keep one bar in](keep_one_in.md) · [Checker](../lab/test_keep_one_in.py) |
| How many bars and how much travel does a universal machine need? | [Long bars or many bars](relay_bars.md) · [Checker](../lab/test_relay_bars.py) |
| Can a machine be built so that no two moves can ever be exchanged? | [Puzzles on rails](on_rails.md) · [Checker](../lab/test_on_rails.py) |
| Can one object be every small puzzle? | [One machine for every small puzzle](one_plate.md) · [Checker](../lab/test_one_plate.py) |
~~~

## (c) Rows for research/background/experiments.md, section "Try a puzzle"

~~~
| Ten paper strips and ten coins | Walk two steps around a ring of five in six strip moves. A walk from home to home takes eight. | [A board that shows its own rules](weave_board.md) · [Checks](../lab/test_weave_board.py) <!-- claims weave_board weave_shape weave_census --> |
| Two rows of three strips with six coins | Drive from town 1 to town 3 in fourteen moves. No row ever becomes empty, and town 2 cannot be skipped. | [Keep one bar in](keep_one_in.md) · [Checks](../lab/test_keep_one_in.py) <!-- claims keep_board --> |
| A pencil and one coin | Drive through a city whose marked crossings are the moves of a ring of five. | [Long bars or many bars](relay_bars.md) · [Checks](../lab/test_relay_bars.py) <!-- claims relay_rulers relay_bars relay_law relay_two --> |
| A coin and a die | Leave town 0 and come home without ever undoing the last slide. There are just two ways, with 64 slides each. | [Puzzles on rails](on_rails.md) · [Checks](../lab/test_on_rails.py) <!-- claims rails_board rails_law --> |
| A list of 21 roads | Find the only ring of five among ten cities that hide every puzzle with five states. | [One machine for every small puzzle](one_plate.md) · [Checks](../lab/test_one_plate.py) <!-- claims plate_kit plate_fixed plate_map --> |
~~~

## (d) Rows for research/open_questions.md

No existing row is settled or narrowed. New rows for the section "Extremal constructions":

~~~
| [Three bars with stations chosen for each puzzle](on_rails.md) | With one reading for all puzzles on n states, or on rails, the longest of three bars needs about n places. If moves may be exchanged and every puzzle may choose its own stations, counting poses gives only n^(2/3). A window with four holes and a free bar is a flat net and also three houses and three wells. | Look for the complete puzzle with n states on three bars that are all shorter than n, or show that exchanges do not help. |
| [The best constant for three bars](relay_bars.md) | Three bars need at least the square root of 1.5n(n − 1) places in all. With two places for each state and a latch of seven, 4n + 7 suffice. | Use both halves of the plate for different pairs of states. Can 3n places suffice? |
~~~

## (e) Lean

None. The sibling folder lean_mazes proves another one-maze machine.

## (f) Corrections to existing notes

None found. In the shared brief of this swarm two statements need care.

* "Distance exactly four times" holds only with posts within each side. For crossings alone it is 2d+2.
* The counting law $N(L+1)\gtrsim n$ needs a reading that is fixed or printed on single places, or a machine on which no two moves can be exchanged (`on_rails.md`, Theorem 2). Without either, the same contacts can be several puzzles with different stations. See "Without rails stations can cross" in `on_rails.md`.

## (g) Overlap with other folders of this swarm

**Merge pair_gates first.** `keep_one_in.md` links to its notes `two_fit.md`, `or_bars.md`, `hidden_two_thirds.md` and `idle_loop.md`, and the row `keep_board` names its claims `arrow_chain`, `hidden_two_thirds` and `idle_loop`. That folder proves that the arrow chain is exact and that ⌈2n/3⌉ hidden bars are necessary and sufficient. I removed both from my note. What remains there is new: the complete board with the shape of its puzzle, the remark on triangles, and a second and shorter proof that fewer hidden bars fail. My checker tests the two teams of hidden bars with separate code. If pair_gates is not merged, use the self-contained version `scratch/keep_one_in_full.md` and the rows in `scratch/INTEGRATE_before_merge_with_pair_gates.md`.

Optional additions to the notes of pair_gates:

* At the end of the proof section "Fewer hidden bars never work" of `hidden_two_thirds.md`: "A second proof, which counts hosts and helpers, is in [keep one bar in](keep_one_in.md#hosts-and-helpers)."
* To its open question "Hidden bars with three positions": "With exactly two thirds of k hidden bars, rounded up, three positions suffice for k = 3, four for k = 6 and five for k = 9. Are five enough for twelve switches?"
* The following puzzle for `hidden_two_thirds.md`. It is checked by `test_six_switches` in `lab/test_keep_one_in.py`.

~~~
## Try six switches

Six switches 1 to 6 are on or off. Four counters stand on four strips of four squares.

 strip A   5  E  >  1
 strip B   6  E  <  2
 strip C   5  E  >  3
 strip D   6  E  <  4

A counter may stand on a number only while that switch is on, so a switch is locked while a counter stands on its number. A and B may not both stand on arrows. C and D may not both stand on arrows. A counter of A or B and a counter of C or D may not both stand on E. Move one counter by one square or turn one switch.

Start with only switch 1 on, A on 1, C on E, and B and D on their arrows. Finish with only switch 4 on. Six moves are enough, and there is just one way to do it. Turn on 4, D to 4, C to its arrow, B to E, A to its arrow, turn off 1.
~~~

**Merge lean_mazes too.** `relay_bars.md` and `on_rails.md` link to its note `three_mazes_lean.md`, and the row `rails_board` names its claims `one_maze_lean` and `play_walk_lean`. That folder found the first machine on which no two moves can be exchanged, with one street for each move. `on_rails.md` has one street for each state, which is smaller for puzzles without loops and parallel moves, and adds the law. This narrows the new open question of that folder. Its row should then read

~~~
| [The smallest board on which two bars never move together](three_mazes_lean.md) | One flat maze and one comb used twice play every map with n rooms and m passages on a board of 4n + 1 by 4m + 1 cells with three levels. Without loops and parallel passages [one street for each room](on_rails.md) is enough, on 3n − 1 by 4n − 1 cells. Two levels are not enough. If all maps with n rooms are wanted, the longest of three such bars needs about n/6 places for large n. Boards with legal squares can be smaller. | For five mutually joined rooms the board has 14 by 19 cells. Search for a smaller board without legal squares. |
~~~

**three_mazes** has the rulers of `relay_bars.md` as `one_maze`, with slightly less travel. When its notes are merged, link them from the section "Three bars". Its planned lower bound for sparse puzzles divides by $2^{O(m)}$ choices of stations. This is right for machines without legal squares, by the first half of the proof of Theorem 2 in `on_rails.md`. With legal squares it needs an extra argument.

**lean_gates** treats the exactness conditions in general. The same notion is called faithful expressibility in arXiv cs/0609072, Definition 3.1.
