# Crossbar 78

**Four sliders have five positions apiece. Move from 1430 to 2121.** One click moves one slider to a neighboring position. The four sliders need only 1, 3, 1 and 1 steps respectively in empty space. The unique shortest legal solution takes **78**. Remove any one of the four interactions and the minimum falls to at most ten.

This is a discovery result in an ideal rigid mechanism. The [compiler and verifier](../../lab/crossbar.py) return a field layout and paths. The [independent tests](../../lab/test_crossbar.py) check the address arithmetic, reachability, diameter, deletions and continuous motion. No housing, fabricated parts or experimental solve times are claimed.

## A universal construction for pairwise rules

Let the first set of variables have ordered positions $0,\ldots,m_i$ and the second set $0,\ldots,n_j$. For each pair across the sets supply any table of forbidden position pairs. Omit unrestricted crossings. There is a mechanical implementation with **one slider per variable**, one probe per tested crossing, and one raised square stud per forbidden pair. A state is legal exactly when it breaks none of the rules.

Put the first set of sliders side by side in the lower deck, moving along x. Put the second set side by side above them moving along y. At a crossing with nominal origin $(X,Y)$ put an upper downward probe centered at $(X,Y)$ and a lower upward stud at $(X-i,Y+j)$ for each forbidden pair $(i,j)$. If the actuators have moved by $x,y$, respectively, the projected displacement between that stud and probe is $(x-i,j-y)$. Make their square sides both $\alpha$ units. Hold them in overlapping height ranges with positive vertical clearance to the opposite deck. Two interiors intersect exactly when

$$ |x-i|<\alpha \quad\text{and}\quad |y-j|<\alpha . $$

In the layout the pitch of the crossings is $2M+2$ where $M$ is the largest number of settings on any slider. No slider travels more than $M-1$ pitch units of its own scale. Both center coordinates remain within $M-1$ of their own crossing in the relevant direction. Even allowing $\alpha$ up to one, features in different fields cannot collide. Lower studs in the same field are at least one apart in some coordinate. Unused space houses the guides. A sample vertical section has lower carrier surface $z=0$, upper underside $z=3$, studs rising to $z=2$ and probes descending to $z=1$ in the same units. Guides must prevent lifting and rotation and enforce the slider travel intervals. The model assumes frictionless motion, boundary contact permitted, no flexure and no unrelated collision.

Discrete validity only needs $0<\alpha<1$. To preserve continuous connectivity use **$1/2<\alpha<1$**. At any legal off-grid position every combination of nearest integer settings is legal. A forbidden rounded pair would place both coordinates at most half a step from its address, hence force penetration. The closed nearest-vertex cells visited by a continuous trajectory form a connected intersection graph on its image. At a tie every intermediate rounding is legal, so each change can be serialized into valid one-click steps. Conversely each legal grid edge can be traversed continuously. No simultaneous action can connect two previously disconnected components. [The stronger retraction result](crossbar_retract.md) also treats families of unequal widths and round contacts.

**Why this is a useful form of universality.** The same physical medium implements every finite collection of two-variable relations across a bipartition. New rules change local relief, and their effects combine through shared rigid sliders. For example two rules can use the same position as a phase, an ordering threshold or a permission. There is no requirement that two rules have similar meanings. At the level of final settings a general finite constraint table can also be represented by a second-deck selector for each constraint, with one address for each allowed tuple and pair tests that its coordinates equal the first-deck settings. A full consistent assignment determines the selected tuples uniquely after deduplication. This is the familiar [hidden variable encoding](https://arxiv.org/abs/1109.5714). Empty tables represent impossibility.

**An important failure of that last extension.** For a free bit with allowed tuples 0 and 1, adding a selector required to equal the bit gives legal settings 00 and 11. A direct change of the original bit was possible. The two new settings are isolated. Preserving final fit alone does not certify a path puzzle. For that purpose every legal original move needs a realizable lift. This distinction is related to the [model transfer criterion](../background/model_transfer.md) and the classical [state complex of local moves](https://www2.math.upenn.edu/~ghrist/preprints/statecpx.pdf).

## The four local rules

Order the digits H0, H1, V0, V1. Each two-digit address in this table gives the forbidden horizontal setting followed by the vertical setting. The last two columns report what happens on **deleting** the entire row of constraints at that crossing, holding all other rules and endpoints fixed.

| Crossing | Forbidden pairs | New minimum | Shortest paths |
|---|---|---:|---:|
| H0 × V0 | 02 14 20 23 24 30 34 42 | 8 | 16 |
| H0 × V1 | 00 03 22 23 24 31 43 | 10 | 3 |
| H1 × V0 | 03 04 11 21 22 23 31 42 | 6 | 15 |
| H1 × V1 | 00 01 10 12 13 23 31 41 | 10 | 4 |

The complete board uses 31 studs and four probes. Of 625 registered configurations, 139 are legal, all connected by 178 undirected unit edges. The two specified endpoints are the unique unordered pair at the graph diameter. Exhaustion over the graph gives a single minimum route between them. Each rule therefore contributes to the delay even in the presence of the other three. This is stronger evidence of interaction than assembling four independent locks in series.

## A hidden shortcut in travel

The [separate travel proof](crossbar_travel.md) derives the entire curve $8+70\alpha$ for $1/2<\alpha\le1$. At exactly half width an ideal boundary-contact path drops the cost to six. This jump makes contact tolerances part of the puzzle design.

Unit steps and summed physical travel are different metrics. At $\alpha=3/4$ the minimum total absolute displacement is **60.5** pitch units. An ideal player can turn around between clicks. The 78-click certificate remains valid for the registered move rules. A physical detent that can be held between stops does not force the player to spend 78 units of travel.

Here is an independent method for exact continuous travel. Split each coordinate interval at all integers and at the in-range contact boundaries $i\pm\alpha$. No open grid face crosses a contact boundary, so a relatively open face is either free or forbidden. Free faces have free closures because forbidden interiors are open. In particular, adjacent critical levels connected along one axis give a free segment when both endpoints are legal. Otherwise some open forbidden interval would fill the segment interior and its center, an integer, would split the segment.

Compute ordinary shortest distances from the start on this finer grid with edge length equal to displacement. On each free closed cell extend the vertex distances by multilinear interpolation. Each partial slope is a convex combination of slopes on the parallel edges. Those slopes have magnitude at most one by the triangle inequality for graph distance. Hence displacement in the sum norm pays at least the change in the interpolated distance. This bound also holds along any rectifiable free path. Locally near each point, all sufficiently close cells contain that point in their closure because the complex is finite. On an arc-length parametrization this gives upper absolute one-sided rate at most one, so the interpolated change is bounded by the path length. Conversely the shortest weighted grid path realizes its value. Work only on the start component, where the distances are finite.

The [solver](../../lab/crossbar.py) uses integer ticks for exact rational widths. It reports each point in ticks for travel mode. The number of shortest grid paths in the refined graph is not a count of all physical paths. Tests at $2/3,3/4,4/5$ give $164/3,121/2,64$ respectively.

## Reproduce

~~~console
python -B lab/crossbar.py --input
python -B lab/crossbar.py --layout
python -B lab/crossbar.py
python -B lab/crossbar.py --omit 0
python -B lab/crossbar.py --travel 3/4
python -B -m unittest lab.test_crossbar
~~~

Supply a JSON path in the format printed by the first command to replace the rules, sizes and endpoints. The default layout uses square side 3/4. The grid search declines a request above 250,000 candidate vertices. The mathematical result is independent of this implementation limit. A discovery engine can retain a candidate only when all constraints pass a deletion test and then compare the discrete certificate against the costs of the actual ports and moving parts.
