# Crossgrain · two solutions with no neighbors in common

**Nine tiles. One fixed tray.** Seat all nine on their posts. Then find the other complete assembly. Every tile must change location and every adjoining pair must break up. There is no picture, printed key or matching chart to check. A conflicting pair has overlapping solid teeth.

The same hardware supports a second challenge. Transfer one solution into the other with as few tiles off the tray at once as possible. Four suffice and three cannot. This handling challenge has a move convention. The two complete assemblies need only the fit test.

This is a proposed rigid geometry with a finite search certificate. No physical prototype has been tested. Names A–I below are for manufacturing and verification. They need not appear on the puzzle.

## Geometry for a first prototype

Look straight down. Let x point right and y point down. Use nine 36 mm square bodies on a 3 × 3 rectangular array. Give each body a 4 mm constant thickness. Horizontal center spacing is 46.8 mm, vertical spacing 49.2 mm. That leaves clear gaps of 10.8 and 13.2 mm between neighboring square bodies.

Each edge has six outward rectangular teeth, 2.6 mm wide, centered at offsets $-10,-6,-2,2,6,10$ mm from the edge midpoint. Each digit in a profile gives a length in units of 2.4 mm. Thus 1, 2 and 3 mean 2.4, 4.8 and 7.2 mm. Read north and south **left to right**, east and west **top to bottom**. Keep these directions on opposite sides. Do not walk around the perimeter when reading a profile.

| Tile | North | East | South | West |
|---|---|---|---|---|
| A | 313333 | 311212 | 133312 | 132312 |
| B | 313333 | 313332 | 133232 | 133232 |
| C | 311132 | 313322 | 132223 | 131112 |
| D | 312233 | 313332 | 133312 | 133232 |
| E | 311112 | 313322 | 132223 | 131112 |
| F | 313332 | 312132 | 132223 | 131122 |
| G | 312221 | 312322 | 131322 | 133232 |
| H | 313122 | 311112 | 131111 | 132122 |
| I | 311211 | 313232 | 131111 | 133232 |

At each site place two vertical round posts. The larger one is 6 mm in diameter at local $(-10,-10)$ mm. The smaller is 4 mm at $(10,10)$ mm. Cut matching through-bores in every tile. Add 0.50 mm **on diameter** to each bore, 0.25 mm per side, as in the [fit guide](../../guides/print_fit.md). Bevel the post tips and both mouths of every bore by 0.40 mm. Tune the holes and pins on a coupon first. The pins can stand flush with the tile tops. The occupied envelope including teeth fits inside 144 × 148.8 mm at nominal registration. A 150 × 154 mm base leaves a margin without requiring a wall.

A complete seating means one flat layer with every post in a bore, one post per bore. Distinct diameters force each large post into a large bore. In particular, there are no spare large bores available to small posts. The two bores of one tile cannot straddle different sites. Their center distance is $20\sqrt2$ mm. The nearest large and small posts belonging to different sites are $\sqrt{26.8^2+20^2}$ mm apart, over 5 mm farther. This persists under the small registration errors below.

Two distinct indexed points fix the in-plane rigid pose up to reflection in their line. At nominal registration the only alternatives are front up as tabulated and back up with the coordinates exchanged. Turn the tile over about the diagonal through its holes. Its sides then read

$$
(N,E,S,W)_{\rm back}=(W,S,E,N)_{\rm front}.
$$

No lane order reverses. Body and tooth profiles are planar extrusions without undercuts. Lay each tile flat to print or cut it from a sheet. Print the posts upright on the base or fit separate pins into a drilled plate. A thin base may warp, so check coplanarity, pitch and post alignment. Clean first-layer flare and test all three tooth lengths before committing to the set.

## Why a local fit does not reveal the answer

Opposed digits fit when their sum is at most 4 across a horizontal gap, at most 5 across a vertical gap. Require this in every lane. In length units the gaps are 4.5 and 5.5. Distinct lanes are clear of one another. The longest tooth is shorter than either gap and every tooth is well away from the corners. These facts exclude tooth-to-body contact and accidental interactions with diagonal sites. As the solids are straight extrusions, a legal planar placement also allows insertion from above and withdrawal straight up.

The first two lanes carry a global constraint. In the reference pose north and east start with 31, while south and west start with 13. Matching faces give sums 4 and 4. Mixed faces bring two 31 profiles or two 13 profiles together, putting a 6 in one lane. Even the larger gap refuses that. Since the occupied grid is connected at completion, **the entire solution uses one face**.

The other lanes determine the order. Flipping everything swaps the tight and loose tests in tile coordinates, which changes which neighbors can fit. Simply increasing all gaps could only admit more solutions. Here the clearances trade roles with the tray untouched.

At the tighter gap, even the most selective side of any front-up tile has at least two possible partners among the other eight front-up tiles. Across the 72 ordered pairs of distinct tiles, 33 pass the east–west test and 30 pass the south–north test. At the looser gap the counts rise to 46 and 48. An edge accepted in isolation need not extend to a full board.

## Solutions and certificate

Run `python -B -m unittest lab.test_comb_puzzle` from the root for an [independent center-out search](../../lab/test_comb_puzzle.py), the two uniform gap controls, the vacancy bound and a replay of the transfer sequence.

Read these solutions in the same physical tray coordinates.

    Front up      Back up
    A B C         B I D
    D E F         H A C
    G H I         F G E

No entry stays in its cell. The unordered edge pairs, sorted within each pair, are

    Front   AB AD BC BE CF DE DG EF EH FI GH HI
    Back    AC AG AH AI BH BI CD CE DI EG FG FH

The lists are disjoint. The unique first solution does not furnish a single reusable pair for the second.

**Exhaustion.** Fill cells in row-major order, always trying each unused identity in both poses. Compare west against the previous cell's east unless at the left edge. Compare north against the cell three steps earlier unless at the top edge. Discard a branch on its first failed lane. Count the empty root once. Record each surviving prefix before recursing. Every rejected contact is permanent on that branch and each assignment appears exactly once. This checks the full $9!\,2^9$ possibilities with pruning. The in-memory totals include both poses at every step, without assuming a global face.

| Tiles placed | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Valid prefixes | 1 | 18 | 63 | 175 | 735 | 865 | 590 | 1,104 | 227 | 2 |

As counterchecks, making both directions tight gives no complete seating. Making both loose gives 640. With the front face required and only the tight horizontal constraints retained, 144 placements survive. A prefix count is specific to the chosen order. It is not a measure of human difficulty.

## Transfer challenge

Start at the front solution. Each step lifts exactly one tile fully clear, or lowers a free tile into a legal empty site. A tile in the hand counts as off the board. Retained tiles must remain seated, and temporary placements are allowed. There is no restriction on how often a tile is handled.

**Lower bound.** Look at the first insertion that brings the number of back-up tiles to two. Their two cells have at least three distinct neighbors outside the pair. To check this, adjacent cells have at least $2+3-2=3$ outside neighbors and no common neighbor. Nonadjacent cells share at most two neighbors. Two corners share at most one, and any other nonadjacent pair has degree sum at least five. Every outside neighbor must be empty or face back up. No third tile faces back up, so at least three sites are empty after this insertion. Immediately beforehand the insertion site was also empty. Four tiles had to be off the tray.

**Attainment.** Number the sites 0 through 8 in row-major order from the upper left. Lift the indicated front-up tiles as a group of individual moves before each insertion. Return each tile back up.

| Lift first | Then insert | Site | Peak off tray during this row |
|---|---|---:|---:|
| E F H I | E | 8 | 4 |
| G | G | 7 | 4 |
| D | F | 6 | 4 |
| C | C | 5 | 4 |
| A | H | 3 | 4 |
| B | A | 4 | 4 |
| — | D | 2 | 3 |
| — | I | 1 | 2 |
| — | B | 0 | 1 |

The retained front-up contacts are subsets of the first solution, and the back-up contacts are subsets of the second. At each step the two groups are separated by vacancies. Every tile was lifted and inserted exactly once. Since every tile changes face this is also the minimum 18 elementary moves. The peak constraint is a separate handling rule, not sensed by the tray.

## Two alternative tolerance checks

**Registered lanes.** Apply the [comb fit model](comb_fit.md) to each direction separately. Suppose each actual tooth length and each actual gap differ from nominal by relative error at most $r$. The difficult loose rejection requires $6(1-r)>5.5(1+r)$, or $r<1/23$. This also guarantees loose acceptance at sum 5, tight acceptance at sum 4 and tight rejection at sum 5. The result assumes the opposing teeth still overlap laterally and distinct lanes stay clear.

**Planar errors, including play.** Here is a different sufficient condition in millimeters. Use the nominal post grid as the reference. In any fully seated pose assume each nominal bore center lies within 0.15 mm in Euclidean distance of its specified post center, **including** all play and registration errors. In the tile's own coordinates assume its body and each tooth contain their nominal rectangles inset by 0.10 mm and lie within the rectangles expanded by 0.10 mm, away from the intentional bores. Require flat mating faces, overlapping heights of opposed teeth and no extra material around the posts. Each intended post pair must actually enter the corresponding bores in either pose.

After accounting for the chosen reflection, the remaining rotation differs from identity in operator norm by at most $0.30/(20\sqrt2)$. The estimate follows by subtracting the two displaced bore centers. For a planar rotation the relative displacement per unit length is the same in all directions. The midpoint moves at most 0.15 mm. At every point of the relevant profile within 28 mm of the tile center the resulting pose error is under 0.45 mm. The same estimate holds for the inverse motion. Including rectangle deviations, nominal expansion and erosion by **0.56 mm per side** therefore bound the local solid near the contacts.

An accepted opposed pair has at least 1.2 mm nominal clearance. A rejected pair has at least 1.2 mm nominal axial overlap and 2.6 mm transverse overlap. Different lanes have a 1.4 mm transverse gap. All exceed twice 0.56 mm. A tooth stops at least 3.6 mm from the other body. Teeth on perpendicular sides end their transverse span at 11.3 mm, 6.7 mm short of a body corner. These margins preserve all contact decisions.

**How loose the bores can be.** The condition above charges the same play twice, for the shift and for the turn. Charge each bore once. Let a bore center move at most $r$ from its post, where $2r$ is the diameter allowance. A tooth tip at lateral position $y$ then retreats along its own axis by at most

$$r\bigl(\lVert(\tfrac12+c,c)\rVert+\lVert(\tfrac12-c,c)\rVert\bigr),\qquad c=\frac{y}{40},$$

to first order, because the displacement of a rigid tile is fixed by the displacements of its two bores. The outermost tooth edge has $y=11.3$ mm, so the retreat is at most $1.19r$ for one tile and $2.38r$ for two neighbors pushed apart. A wrong pair overlaps by 1.2 mm at 36 mm tile width and by 1.0 mm at 30 mm. An allowance of 0.50 mm uses 0.59 mm of that, and 0.60 mm uses 0.71 mm. The rest is left for errors of the print. A right pair needs no play at all, since a player can center it. [test_comb.js](../../test_comb.js) checks this inequality on the exported parts at the smallest tile width and the largest allowance. It assumes every tile lies flat.

The planar check of this section replaces the registered-lane error budget. Do not stack the two allowances. Measure a physical sample before relying on either.

## How to search for more

Choose two target permutations with different neighbors. In tile coordinates use the transpose of the desired physical back solution. Reserve the two pose lanes. For each remaining lane, sample outgoing digits and bound incoming digits by every required neighboring pair in the two targets. The first target uses limits 4 and 5 and the second uses 5 and 4. Increase or reduce digits subject to these bounds while keeping at least two candidate partners per side. Reject any trial with additional full assemblies. Delete redundant lanes and recheck both poses together. For this instance three horizontal data lanes sufficed and a fourth constant 2 aligns them with the four vertical data lanes.

This is an extension of physical edge matching. [Demaine and Demaine](https://people.csail.mit.edu/edemaine/papers/Jigsaw_GC/paper.pdf) study geometric and labeled matching puzzles. [Bosboom and collaborators](https://arxiv.org/abs/2002.03887) analyze numerical inequalities between adjacent edges. Here a vector of positive tooth lengths tests several inequalities at once. The proposed instance couples the face choice to two unequal fixed gaps and breaks every adjacency under the change. Historical priority is unknown.
