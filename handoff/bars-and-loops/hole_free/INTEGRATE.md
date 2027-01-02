# Entries for the four notes on mazes in one piece

Files. Move the notes to `research/universal/` and the programs to `lab/`.

| From | To |
| --- | --- |
| `research/hole_free.md`, `research/hole_free_bars.md`, `research/hole_free_small.md`, `research/knot_cube.md` | `research/universal/` |
| `lab/hole_free.py`, `lab/hole_free_bars.py` | `lab/` |
| `lab/test_hole_free.py`, `lab/test_hole_free_bars.py`, `lab/test_hole_free_small.py` | `lab/` |

Three notes and five programs already lie in `handoff/universal-research/hole_free/`. The versions here replace them. Links to programs in the notes are written for a folder next to `lab/`. Run `python -B lab/index.py --relink` after the move, then `--check`. `hole_free_bars.md` links to `guide_limit.md` and `crossbar_windows.md`, which are in `research/universal/`.

## (a) index/theorems.md, section "Few bars and flat mazes"

Replace the entries `whole_faces`, `knot_cube` and `small_cubes` and add the last three.

### whole_faces
- status: written
- where: research/universal/hole_free.md; lab/hole_free.py
- says: Every finite graph is the map of moves of three joined rods in a cube whose three faces are each one piece. With n vertices 2n+3, 4n-1 and 3n-1 positions suffice, and two faces depend only on n. If just one face has no hole, nothing but graphs occurs.
- limits: The third face has one open room. The sizes are not claimed to be least.
- for: M T

### knot_cube
- status: written
- where: research/universal/knot_cube.md; lab/hole_free.py
- says: Every knot, link and finite graph drawn in space is the position space of such a cube up to dead ends and a deformation of space, with every vertex of the graph drawn out to a segment.
- for: example
- needs: whole_faces arc_presentations

### small_cubes
- status: computed
- where: research/universal/hole_free_small.md; lab/test_hole_free_small.py
- says: The smallest cube with a loop has 2 by 3 by 3 positions, which is also proved. Two loops need 2 by 3 by 5 or 3 by 4 by 4, and K4 and the first nonplanar graph need 50 positions. With two positions in one direction at most floor((b-1)/2) floor((c-1)/2) loops occur.
- limits: With corridors only and no open two by two block, a loop is known in 5 by 5 by 5, two loops in 7 by 9 by 9 and K4 in 11 by 13 by 13. Least boxes for these are not known. A loop is excluded for 3 by 3 by 9 and 3 by 4 by 8.
- for: example bound

### hidden_slider
- status: written
- where: research/universal/hole_free_bars.md; lab/hole_free_bars.py
- says: Any set of rows crossed with a set of columns of closed cells in a flat maze can be opened and replaced by one hidden slider with two positions. The legal places, the visible steps from every setting, the least numbers of visible steps and the homotopy type stay the same. So loose cells of walls are never needed, at the price of at most one slider for each line that holds them.
- limits: Moves of the hidden slider are free. Within one maze the number of sliders is not claimed to be least.
- for: M T
- needs: quillen_fibre

### groups_of_bars
- status: written
- where: research/universal/hole_free_bars.md; lab/hole_free_bars.py
- says: If the space of positions of bars with rules between pairs has a hole of dimension k, there are k disjoint groups of bars, each a pair whose maze has a hole or at least three bars. So k-dimensional holes need 2k bars, and 3k bars when every maze is in one piece. Both numbers are sharp.
- limits: Bars on intervals only.
- for: M limit bound

### attached_walls
- status: written
- where: research/universal/hole_free_bars.md; lab/hole_free_bars.py
- says: With every maze in one piece, m commuting independent loops need 3m bars, and every group given by generators some pairs of which commute appears with 3 bars for each generator.
- for: M limit
- needs: hidden_slider

## (b) index/lean.csv

No rows.

## (c) research/families.csv

~~~
whole_faces,Three flat mazes in one piece for every graph,universal/hole_free.md,The pocket cube,motion,three joined rods in a cube,one unit along an axis,positions,realize a finite graph,positions of each rod,proof,every finite graph with 2n+3 by 4n-1 by 3n-1 positions and nothing but graphs,ideal rods and one open room in the third face,guide_limit crossbar
knot_cube,Knots as the only way round,universal/knot_cube.md,Why the picture is exact,motion,three joined rods in a cube,one unit along an axis,positions in space,realize a knot or link,positions of each rod,proof,every knot and link is the position space up to dead ends and a deformation of space,ideal rods,whole_faces
small_cubes,Smallest cubes with loops,universal/hole_free_small.md,Two positions of x,motion,three joined rods in a cube,one unit along an axis,positions,find the least box for a given map,number of positions,census,one loop needs 2 by 3 by 3 and two loops need 2 by 3 by 5 or 3 by 4 by 4 and K4 needs volume 50,faces without holes that may contain rooms,whole_faces
hidden_slider,A hidden slider in place of a loose wall,universal/hole_free_bars.md,The slider theorem,motion,bars with rules between pairs,step one bar,visible bars only,remove loose walls without changing the play,hidden sliders,proof,one slider with two positions replaces any closed set of rows crossed with columns exactly,moves of hidden sliders are free,whole_faces crossbar
groups_of_bars,Holes need disjoint groups of bars,universal/hole_free_bars.md,Beyond graphs,motion,bars with rules between pairs,step one bar,holes of the position space,bound the dimension of a hole,number of bars,proof,a hole of dimension k needs 2k bars and 3k bars when every maze is in one piece,bars on intervals,guide_limit guide_rank hidden_slider
~~~

## (d) index/known.md

### tree_shadows
- cite: Bose, De Carufel, Dobbins, Kim and Viglietta, The shadows of a cycle cannot all be paths, https://arxiv.org/abs/1507.02355
- says: A closed curve in space can have three shadows that are trees, found by John R. Rickard, but the three shadows cannot all be paths. They also build spheres with contractible shadows.
- gives: The loop of three flat mazes in one piece. It does not treat general graphs or knots.
- for: example
- where: research/universal/hole_free.md

### arc_presentations
- cite: Henrich and Kauffman, Unknotting unknots, https://arxiv.org/abs/1006.4176
- says: Every knot has a diagram of horizontal and vertical segments in which the vertical ones pass over, credited to Dynnikov.
- gives: The table of marks from which knot_cube is cut.
- for: example
- where: research/universal/knot_cube.md

### polyhedral_products
- cite: Bahri, Bendersky and Cohen, Polyhedral products and features of their homotopy theory, https://arxiv.org/abs/1903.04114
- says: Unions of products of pairs of spaces indexed by a simplicial complex. For circles and points such a union is aspherical exactly when the complex is determined by its edges, and its group then has one generator per vertex with the edges commuting.
- gives: The name and the standard facts for the spaces in attached_walls.
- for: M
- where: research/universal/hole_free_bars.md

### interlock_pin
- cite: US patent 4856362, Transmission shift rail interlock, https://patents.google.com/patent/US4856362
- says: Tapered pins between three parallel shift rails let only one rail leave neutral. Earlier pins and balls for the same purpose are cited there.
- gives: A working part that does what the hidden slider does when both sets are everything except neutral.
- for: T
- where: research/universal/hole_free_bars.md

## (e) research/README.md, topic table

~~~
| Can three flat mazes in one piece form every graph? | [Mazes that do not fall apart](universal/hole_free.md) · [Smallest cubes](universal/hole_free_small.md) · [Knots](universal/knot_cube.md) · [Tests](../lab/test_hole_free.py) |
| Can a hidden part hold a loose wall? | [A hidden slider in place of a loose wall](universal/hole_free_bars.md) · [Tests](../lab/test_hole_free_bars.py) |
~~~

## (f) research/open_questions.md

Replace the row "Every graph from bars without loose walls" by these rows.

~~~
| [Short travel without loose walls](universal/hole_free.md) | Three flat mazes in one piece serve every graph on n vertices, and one rod then has 2n + 3 positions. Three positions are enough with loose walls, or with at most n − 1 hidden sliders (`hidden_slider`). | (M bound) Decide whether the travel has to grow when all walls are attached and nothing is hidden. |
| [Mazes made only of corridors](universal/hole_free_small.md) | One loop, two loops and the complete graph on four vertices exist with three mazes that are trees of corridors without any open two by two block. They are glued from turned copies of one ring. In a limited search a fourth copy gave the triangular prism but no nonplanar graph. The general construction uses one open room. | (M) Find three corridor mazes for three houses and three wells, or a reason why some graph has none. |
| [Fewest hidden sliders](universal/hole_free_bars.md) | Loose walls of one maze can be replaced by as many sliders as it takes products of rows and columns to cover them. Over several mazes the count can be forced. | (M bound) Find a maze for which fewer hidden bars are enough, or prove that the covering number is least. |
~~~

## (g) index/dead_ends.md

### bridge_one_cell
- tried: Hold a loose island of a three rod maze by a thin wall across one corridor cell.
- why: The wall closes that cell for every value of the third coordinate, so moves are lost.
- where: research/universal/hole_free.md
- instead: whole_faces without loose walls, or hidden_slider with one hidden part.
- for: M T

### post_between_faces
- tried: Hold the islands of two opposite faces by a post through the cube.
- why: The other two rods sweep the inside and hit the post.
- where: research/universal/hole_free.md
- instead: whole_faces or hidden_slider.
- for: T
