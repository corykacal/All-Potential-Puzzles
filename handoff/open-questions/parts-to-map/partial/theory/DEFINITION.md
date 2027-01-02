# What the programs should output: places, stops, links

Short and implementable. Proofs go to research/universal/parts_to_map.md. Slide mode. Everything below depends
only on the shapes, not on how the free space was cut into rooms.

## 1. The local picture at a position
F = legal positions (all loose shifts t together). F is a finite union of closed polyhedra (rooms).
T(t) = the set of directions v with "t + s v is legal for all small s > 0".
From rooms: T(t) = union, over the rooms P(a) that contain t, of the cone K_a(t) cut out by the inequalities of P(a)
that are tight at t (right-hand sides set to 0).
From obstacles: v is in T(t) iff for no pair (i,j) and no obstacle O (open convex set of forbidden shifts of one piece of i
against one piece of j) with t_j - t_i on its border, v_j - v_i lies in the open cone Z_O of O at that point.

## 2. Classes
Two positions are ALIKE if T is the same at both and a motion joins them along which T stays the same.
A class is always a connected relatively open part of a flat of some dimension d (its FREEDOM).
- STOP: d = 0. One single position. No motion without a change of what can move.
- SLIDE: d = 1. An open segment or ray.   (With wedge-shaped parts several parts may move at different speeds here.)
- AREA: d >= 2.
There are finitely many. These are the connected faces of the polyhedron F in the sense of Nef.

LINK: class S is at the border of class S' (S in the closure of S', all of S or nothing of S). Write S < S'.
Two positions are joined by a motion iff their classes are joined by a chain of links.

## 3. The short map (report this one to people)
- PLACE: a class S with nothing above it. Equivalent and easy to test: T(t) is a linear space (every small motion can
  be turned round, and small motions can be added).
- JUNCTION: a class J below at least two places, such that no class above J lies below exactly the same places.
- Short map = graph on places and junctions, edge when J < S. It has the same components as F.
Tight stop-and-go puzzles (sliding trays): places = slides, junctions = stops. Loose ones: places = free areas.
Everything else (corners of areas, ends of slides) is a class below one place only. Ends of slides that are dead ends
are worth listing: a slide with one junction only is a dead end.

Start and goal: if the start is a class of its own or inside a class, store the class id. A goal region G is a union of
polyhedra: if G cuts through a class, compute T for the pair (F, G), that is compare T and also the directions that stay in G.

## 4. Exact test "T(x) = T(y)"
T(x) is contained in T(y) iff for every room a containing x, every pair (i,j) and every obstacle O of (i,j) whose border
contains y_j - y_i, the system  v in K_a(x),  v_j - v_i in Z_O(y)  has no solution. One small LP each. Test both directions.
Boxes: all inequalities are  v_q - v_p >= 0  or  > 0  on one axis. No solution iff on some axis a strict inequality lies
on a directed cycle. So it is a closure of a 0/1 matrix per axis, no numbers at all.
Linear-space test at x (is x in a place): among rooms at x pick the one whose cone K_a has the largest span H (boxes: p,q are tied
on an axis iff both v_q >= v_p and v_p >= v_q follow). x is in a place iff K_b lies in H for all rooms b at x, and H meets no Z_O.
d = dim H.

## 5. Listing the classes
Exact cells: for every pair and every axis (general parts: every facet plane of an obstacle) say whether the shift is at a breakpoint or
in an open gap between two breakpoints. T is constant on a cell. Search the nonempty legal cells from the start, going to cells in the
closure and cells above. Merge neighbours f < g when T is the same. The merged sets are the classes. Links are the remaining neighbours.
Cost grows fast in free areas (3 free coordinates per loose part), so:
- Independent groups of parts: if no pair between two groups can meet anywhere in the component, compute each alone. The map is the product.
- A part that can leave (some reachable room allows the shift of it alone to infinity, others at rest): report "out", drop it, go on with the rest.
  Nothing about the rest is lost: with the part far away the rest can do all it can do without it.
- If the list is still too long, output only rooms, components, path and ladder, and say so ("classes": "not listed").

## 6. Parts with gaps
Classes of the printed parts themselves are exact but useless: each stop turns into a small box with corners, edges, faces.
Rule: report the classes of a TIGHT VERSION whose map is certified to be the same.
- Tight version: every part grown (fixed part too), each face outward by some amount >= 0. All rooms shrink, labels stay the same.
- Certificate: every two rooms that meet (in the reachable component) still meet in the tight version, and no reachable room vanishes.
  Then grown and printed parts have the same components and the same answer. For loops also check triples of rooms.
  No other check is needed, because growing never creates a new room or a new meeting.
- Where the tight version comes from, in this order:
  1. field "tight" in the file (the designer's own numbers), or "grow": g (all faces out by g);
  2. water filling: move all faces out evenly until some meeting of two rooms would be lost; freeze the faces that hold it; go on with the others;
     stop at a cap (default 1/2 of the least nominal step, or given). Each step is one LP in (face offsets, one witness point per meeting).
- If the certificate fails for the designer's tight version, the gaps change the puzzle. Report the first meeting that exists only with gaps. That is a cheat
  or a shortcut candidate.
- Growing all faces evenly as far as the solution survives is NOT enough: it stops at the tightest passage and all other parts still jiggle.
- Clustering stops by distance is NOT enough: see parts_to_map.md for a counterexample.

## 7. Output
"classes":[{"id":0,"freedom":0|1|2..,"kind":"stop|slide|area","place":true|false,"junction":true|false,
            "shift":{"Key":[x,y,z],..} (one sample point, exact), "moves":[[{"Key":[1,0,0]}],..] (basis of the free directions),
            "unbounded":false,"start":false,"goal":false}],
"links":[{"below":id,"above":id}],
"short":{"places":[ids],"junctions":[ids],"edges":[[junction,place],..]}
Old fields "stops" and "links":[{a,b,parts,dir}] = the special case: stops are the classes of freedom 0, and every slide between two stops
gives one link {a,b,parts that move,dir}.

## 8. Worked examples (checked by ~/work/theory/classes.py, key.py; whole-number boxes, plane)
A. One unit square in an L tray, lanes [0,3]x[0,1] and [0,1]x[0,3]. 3 stops (both ends, corner), 2 slides. Short map: slide - corner - slide.
B. Two unit squares in the same tray. 2 components (who is first), each: 8 stops, 10 slides, 3 areas (8 - 10 + 3 = 1, no loop).
   Short map of one component: area(both in one lane) - junction - area(one in each lane) - junction - area(both in the other lane).
   The two junctions are the slides "one square sits in the corner, the other is free in its lane".
C. 2x2 tray, three unit squares. 2 components, each 12 stops and 12 slides in one ring, no area. Short map the same.
   Shortest solutions: number of slides = graph distance.
D. Pin and key. Pin 1x2 in an upright shaft x in [0,1], y in [-2,2]; key 2x1 in the lane x in [0,4], y in [0,1]. Key shift x in [0,2], pin shift y in [0,2],
   pin can rise only if x >= 1. One component: 5 stops, 5 slides, 1 area.
   Short map: slide(key covers pin, 0<x<1) - junction(x=1,y=0) - area(key clear, pin free). Two places: locked, unlocked.
   Classes: stops (x,y) = (0,0) start, (1,0) junction, (2,0), (1,2), (2,2).
