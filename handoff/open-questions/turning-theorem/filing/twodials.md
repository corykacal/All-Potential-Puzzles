# Filing note: two dials and two sliders

Files: `proofs/TwoDials.lean`, `research/universal/two_dials.md`, `lab/two_dials.py`, `lab/test_two_dials.py`.
`lean proofs/TwoDials.lean` takes about 20 seconds and needs no other file. The search in `lab/two_dials.py --search` needs the package python-sat. Everything else runs with Python alone.

## For index/theorems.md

### two_dials
- status: lean
- where: proofs/TwoDials.lean `seven_rooms_need_two_dials` `seven_rooms_on_two_dials` `eight_rooms_need_more` `no_slider_machine` `no_two_part_machine` `five_at_most` `six_at_most` `four_rooms_on_two_sliders` `six_rooms_on_two_sliders`; research/universal/two_dials.md; lab/two_dials.py
- says: Turning can do what sliding cannot when a machine has only two parts. Seven rooms joined two by two are played by two dials with four and six clicks. No machine with two sliders, or with a dial and a slider, plays them, whatever the number of places, the forbidden settings, the blocked steps and the window, even when the window shows the same name at many separate settings. The same holds for every puzzle in which each position has at least six neighbors. Eight rooms, and every puzzle with at least seven neighbors everywhere, are impossible for two dials too. With names that repeat two sliders still play six rooms, so seven is exact. A ring that slides and turns on a post counts as a dial and a slider.
- limits: Click tables with one part moving one click at a time. The step from solids and continuous motion to tables is a written proof (`two_shafts`). Only finitely many settings. With infinitely many ever smaller windows two sliders would play seven rooms.
- for: M limit example

### two_part_graphs
- status: written
- where: research/universal/two_dials.md, Theorems 1 and 2
- says: Let each name be shown on one connected place. Then two dials play exactly the connected finite graphs that can be drawn on a torus, and two sliders, a dial and a slider, or a ring on a post exactly the planar ones. The rules may be any sets, not only polygons. If names may repeat and finitely many places can be reached, the puzzles are exactly the graphs with a finite emulator on the torus, or a finite planar emulator. "Every move is available after every play" gives an emulator and not always a cover.
- limits: No list of the graphs with planar emulators is known. Graphs that fit on the projective plane or the Klein bottle are played by two dials with repeated names.
- for: M bound limit
- needs: two_dials

### six_joints
- status: written
- where: research/universal/two_dials.md, Theorem 3
- says: One moving part among fixed obstacles plays exactly the paths if it slides or is screwed with end stops, exactly the paths and single cycles if it turns, and exactly the planar graphs, or those with a planar emulator when names repeat, if it is a ring that slides and turns on a post. A plate on a table and a ball in a socket play every finite graph, with three pegs in three small mazes. Each peg sees two of three independent coordinates. With several parts only the total freedom counts: one and two as above, three or more gives every graph.
- limits: For total freedom three solids are given for three sliders, three parallel dials, one plate, one ball, and a ring on a post with a parallel dial. Other mixtures were not worked out. Ideal joints without play.
- for: M bound
- needs: one_maze two_part_graphs two_shafts

### two_shafts
- status: written
- where: research/universal/two_dials.md, Theorem 4
- says: Two parallel shafts at distance 2 carry one finger of length 1 and half-width w in each layer. One layer blocks one connected patch of the torus that contains all angles up to w/2 and no angle above pi times the square root of w. For every closed set K inside an open set U of the torus there are two such shafts whose blocked set contains K and stays in U. Every click table with any blocked settings and steps is such a pair, and every motion rounds to single legal steps.
- limits: The blocked set is matched as closely as wanted and not exactly. Axles without play. The bounds were also sampled by the program.
- for: M T

## For index/lean.csv

TwoDials,seven_rooms_need_two_dials seven_rooms_on_two_dials eight_rooms_need_more no_slider_machine no_two_part_machine five_at_most six_at_most four_rooms_on_two_sliders six_rooms_on_two_sliders,"Two dials with four and six clicks play seven rooms joined two by two; no machine of two sliders or of a dial and a slider does, for every size, every blocked setting and step and every window that may repeat names; nor any puzzle where each position has six or more neighbors; eight rooms are impossible for two dials; two sliders play six rooms when names repeat; the step from solids to click tables is written only",,M limit example

## For research/families.csv

two_dials,What two dials can do that two sliders cannot,universal/two_dials.md,Seven rooms,motion,two parts that are dials or sliders,one part moves one click,a name in a window that may repeat,any legal setting,direct moves between names,lean,two dials play seven rooms joined two by two and no machine with a slider and one more part does for every size and window,click tables and the step from solids is written,one_maze five_regions

two_dial_tables,The smallest tables for rooms joined two by two,universal/two_dials.md,The seven-room machine,motion,two parts that are dials or sliders,one part moves one click,one connected place for each name,any legal setting,settings,computed,four five six and seven rooms on two dials need 6 9 16 and 24 settings and four rooms on two sliders need 9,found with a SAT solver and smaller tables excluded by it,two_dials

## For index/known.md

### planar_emulators
- cite: Y. Rieck and Y. Yamashita, Finite planar emulators for K4,5-4K2 and K1,2,2,2 and Fellows' Conjecture, 2008, https://arxiv.org/abs/0812.3700; M. Chimani, M. Derka, P. Hlineny and M. Klusacek, How not to characterize planar-emulable graphs, 2011, https://arxiv.org/abs/1107.0176
- says: An emulator of a graph G maps to G so that the neighbors of each vertex go onto all neighbors of its image. In a cover they go one to one. Negami's conjecture, still open, says that the graphs with a finite planar cover are those that fit on the projective plane. Some graphs have a finite planar emulator and no finite planar cover. Graphs with planar emulators are closed under taking minors.
- read: summary of both papers
- gives: The puzzles that two sliders play when a window may repeat names are exactly the graphs with a finite planar emulator (`two_part_graphs`). The full list is not known.
- limits: The papers treat graphs only and no machines.
- use: Cite it when names or views repeat in a machine with two freedoms.
- for: M limit
- where: research/universal/two_dials.md

### torus_hanani_tutte
- cite: R. Fulek, M. J. Pelsmajer and M. Schaefer, Strong Hanani-Tutte for the Torus, 2020, https://arxiv.org/abs/2009.01683
- says: If a graph can be drawn on a torus so that every two edges without a common end cross an even number of times, then it can be drawn there without crossings.
- read: abstract
- gives: A second proof that two dials with any rules play only graphs that fit on a torus. The note has a direct proof.
- for: M
- where: research/universal/two_dials.md

### two_freedom_pairs
- cite: L. Joskowicz and E. Sacks, Comprehensive kinematic analysis of higher pairs with two degrees of freedom, Princeton TR-421-93, 1993, https://www.cs.princeton.edu/research/techreps/123
- says: A program computes the blocked and free joint positions of two parts with two freedoms in all, such as gears, cams and ratchets.
- read: abstract
- gives: The standard picture of two parts as a region in a rectangle, ring or torus. It analyzes given parts and does not ask which puzzle graphs occur.
- for: M T
- where: research/universal/two_dials.md

## For index/dead_ends.md

### cover_from_availability
- tried: Conclude from "every move is available after every play" that the places of a machine form a cover of the puzzle graph.
- why: A place may touch two places with the same name. The places form an emulator. Some graphs have a planar emulator and no planar cover.
- where: research/universal/two_dials.md, Theorem 2
- instead: two_part_graphs
- for: M limit

### one_axle_for_two_dials
- tried: Put both dials on one axle and block single patches of the torus by contact between them.
- why: The contact then depends only on the difference of the two angles. One axle is enough for the display but not for the rules. Two parallel shafts block any patch.
- where: research/universal/two_dials.md, Theorem 4
- instead: two_shafts
- for: M

## For index/plain_words.md

Add `two_dials`, `six_joints` and `two_shafts` to lines about dials, turning and how many parts a puzzle needs.

## For research/open_questions.md

| [Fingers on two shafts in Lean](universal/two_dials.md) | Two dials play seven rooms and no machine with a slider does, in Lean for click tables (`two_dials`). That solid shafts with fingers give every table is a written proof (`two_shafts`). | (M) Describe the angles blocked by one pair of fingers by an interval and carry the rounding of `grid_motion` over to circles. |
| [Which puzzles do two sliders play when names repeat?](universal/two_dials.md) | Exactly the graphs with a finite planar emulator. Every position with at least six neighbors, or at least four without triangles, rules it out. Six rooms work with 6 by 8 places. | (M bound) Find the fewest settings for six rooms on two sliders. Decide K4,4 without one edge. Chimani and others (2011) leave it as the only doubtful case among the smallest graphs that do not fit on the projective plane. |
| [Two dials when names repeat](universal/two_dials.md) | They play every graph that fits on a torus, a projective plane or a Klein bottle, and no puzzle with at least seven neighbors everywhere. | (M bound) Find a graph that two dials play only with repeated names and that fits on none of the three surfaces, or show that there is none. |

## For research/universal/subtheorems.md, item 2 (parts that turn)

Add: for machines with two freedoms turning matters. Two dials have a torus of joint positions and play seven rooms joined two by two. Two sliders do not, with any rules and any window (`two_dials`). From three freedoms on there is no difference, since three bars already play every graph (`one_maze`).
