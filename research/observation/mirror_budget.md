# Afterglow · one click past the answer

Slide one perforated card across another. At the middle stop the cards show one light if their labels share a letter. If they have no letter in common, the light must come **exactly one click later**. Can seven cards do this for every pairing?

## Try it with squared paper

Make seven cards labeled A, B, C, AB, AC, BC and ABC. Mark the top edge. Each card has three rows and three columns L, M and R. Leave two blank columns of margin at each side. Draw dots for holes while solving. Start with this **complete ABC card** and the three required middle holes on the single-letter cards. All other cards are yours to design.

~~~text
       ABC          A must include M1
      L M R         B must include M2
  1   o o .         C must include M3
  2   o . .
  3   . . .
~~~

1. Lay the lower card face up. Flip the top card over like a page of a book, keeping its top edge at the top. Its printed L is now on the right.
2. Start with the top card two columns to the left of full alignment. This is stop 0. Move right one column at a time through stops 1, 2, 3 and 4. Read the light through the lower grid only.
3. At **stop 2**, a pair sharing any letter must show exactly one light. Its other readings are free. Include self-tests by comparing a card to its reflected copy. Equivalently, give each card exactly one M hole and never mark both ends of one row.
4. A pair sharing no letter must give **0, 0, 0, 1, 0** lights on the five stops. Check the three pairs of single letters and A against BC, B against AC and C against AB.

You can solve this without cutting paper. For dots in the same row, give L, M and R values 0, 1 and 2. **Add the two values to get their flash stop.** For example, a middle and a right hole give a light at 3. Dots in different rows never meet. The order of the cards does not matter.

The puzzle has one solution. As a second challenge, predict how many different pairs have shown a light by each stop. A light that goes dark still counts as having flashed.

## Solution

| Card | Holes before flipping |
|---|---|
| A | M1 R3 |
| B | R1 M2 |
| C | R2 M3 |
| AB | L1 M1 R3 |
| AC | R2 L3 M3 |
| BC | R1 L2 M2 |
| ABC | L1 M1 L2 |

| Stop reached | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Pairs lighting for the first time | 2 | 5 | 8 | 6 | 0 |
| Distinct pairs that have lit | 2 | 7 | 15 | 21 | 21 |

Count unordered pairs of different cards. Just AB with ABC and BC with ABC light at the start. A budget of two steps recognizes exactly the 15 overlapping pairs. At three steps every pair can pass.

### A deduction by hand

Use A, B and C also as row names for rows 1, 2 and 3.

* Each pair of single-letter cards needs exactly one light at 3. Draw an arrow from i to j if card i has a right hole in row j. Exactly one arrow joins each pair. Two singletons cannot put a right hole in the same row, as that would light at 4. Thus each row receives one arrow. The three arrows form a cycle.
* No left hole is possible on a singleton. In a different letter's row it would light at 1 against that letter. In its own row it would light at 2 against the predecessor in the cycle.
* ABC already matches A in the middle. Its two left holes exclude R1 and R2 on A. So A points to C, forcing C to point to B and B to A.
* For a pair of letters i,j take their cyclic order i → j → k → i. The card ij cannot have any L or M hole in row k because it must stay dark against k until 3. Putting its middle hole in row i would require a left hole in row k to match j at 2. Therefore it uses M in row j and L in row j to match i. Other left holes would give false or duplicate matches. To light at 3 against k it needs R in row k. An R in row i would also light against k at 4. The self-test excludes R in row j.

This forces all positions. To check the pair cards, each is a copy of one singleton j plus the extra left hole in row j. Two such cards meet at the middle stop exactly once by the cycle. ABC meets each singleton exactly once and has no right hole to interfere with the new left holes.

### How the puzzle was discovered

Start with all [Mirror light](memory_search.md) decks satisfying the center tests, with the singleton middle holes fixed. The [checker](../../lab/mirror_budget.py) reflects coordinates and translates each upper card. For upper column x and lower column y the aligned position is $d-x=y$ at stop d. There is no wraparound.

| Successive requirements | Decks remaining |
|---|---:|
| All center tests | 2,592 |
| Disjoint pairs stay dark through stop 2 | 294 |
| Every such pair eventually lights | 6 |
| Every such pair gives exactly one light, only at 3 | 6 |
| Fix the displayed ABC card | 1 |

Thus the strict disjoint rule can even be discovered from the weaker condition of waiting until after center and eventually seeing something. That last implication is a finite result for this three-by-three grid.

## A shuffled-card challenge

Give a keeper a duplicate deck. Have them hide one card below the slider and leave it fixed. For each trial choose an upper card and a maximum stop. The keeper moves it from zero until the first light or your limit. They report only the first lit stop or a dash if dark throughout. Pay one per step actually taken. A fresh trial starts at zero for free. Can you name the hidden card in two trials? What if you can spend only two steps?

**Two trials need three steps in the worst case. A third trial reduces this to two steps.** Here are optimal plans chosen in advance. The numbers in parentheses give the maximum stops.

| Hidden card | AB (2), BC (1) | AB (2), AC (0), BC (0) |
|---|---|---|
| A | 1 – | 1 – – |
| B | 2 1 | 2 – – |
| C | – – | – – – |
| AB | 0 – | 0 – – |
| AC | 2 – | 2 0 – |
| BC | 2 0 | 2 – 0 |
| ABC | 0 0 | 0 – 0 |

For the two-step lower bound even unlimited stationary tests cannot distinguish the three singleton cards. After just one paid step there are only two outcomes for those cards.

To rule out two trials with two steps, consider the first probe. Against ABC a light at zero leaves AB, BC and ABC possible. No single further scan separates these three, even without a travel limit. For every other first probe, stopping at zero can leave at least five dark cards, exceeding the four reports available from a two-step scan. Stopping at one can leave at least four dark cards, exceeding three reports. Going to two leaves at least three candidates either sharing a first light at two or sharing darkness through two. A stationary follow-up has only two reports. These counts follow directly from the masks. The checker also minimizes worst-case travel over adaptive card choices, grouping the remaining possibilities by report after each scan.

## Turning lights into travel allowances

Imagine a horizontal slider starting at stop 0. At each exact registration a matching hole pair allows one pin to move from depth zero to depth one. The slider locks while any pin is extended. Allow only one pin to be out at a time. At zero depth all pins are retracted, with no other memory. A win ends at any fully extended pin. Pay one unit of travel per column and one for full insertion. Partial strokes, pauses and reversals are allowed and travel in either direction is charged.

Each flash at d supplies a distinct way to finish at cost $d+1$. Reaching a stop costs at least its displacement even if reversals are allowed. Two comparisons using the same deck illustrate the difference between the light seen now and the set of affordable finishes.

| Cards | Lights at stops 0, 1, 2, 3, 4 | Strategy groups at budgets 1, 2, 3, 4, 5 |
|---|---|---|
| AB and ABC | 1, 2, 1, 0, 0 | 1, 3, 4, 4, 4 |
| BC and ABC | 1, 1, 1, 1, 0 | 1, 2, 3, 4, 4 |

**Why all affordable plays are covered.** In this ideal model the state space is a metric tree, a horizontal interval with one pendant segment for each registration and pin. Parameterize plays on the unit interval with uniform distance. Different fully inserted endpoints cannot be joined by a continuous change of plays since the set of endpoints is discrete. For each endpoint fix its constant-speed shortest play. Move every point of an arbitrary play a common fraction $s$ along the tree geodesic toward the corresponding point of that shortest play.

Distances between two interpolated points are at most $1-s$ times their original separation plus $s$ times their target separation. For two segments with one common endpoint this follows by splitting at the branching point. For arbitrary segments insert the intermediate interpolation from the first original point to the second target point and use the triangle inequality. This is the usual [convexity of geodesic interpolation](https://perso.uclouvain.be/pierre-emmanuel.caprace/papers_pdf/CATlectures.pdf) specialized to trees.

Summing over time partitions bounds the new length by the same convex combination of lengths. The deformation is continuous, fixes each chosen shortest play and stays under the original budget. Each affordable endpoint therefore contributes exactly one contractible component. The same deformation works for every allowance. Components can appear but never merge in this tree. Compare [the reversible chamber](../universal/universal_sublevels.md) and [overlapping slider intervals](../spaces/slider_stack.md), where extra dimensions allow other behavior.

For an optical trial, count only at the five registrations. For parallel normal rays and equal square holes of width w on pitch p, suppose relative misalignment in each coordinate is at most e. The conditions $e<w$ and $w+e<p$ preserve all readings at the stops. Choosing $w+e<p/2$ also confines a flash to its own half-step neighborhood. Opaque margins or a viewing frame must block light around the cards. Oblique rays, plate spacing, pin interference and a lock with play require further checks. The paper puzzle and ideal pin model have no hardware or player validation.

## A stricter programming question

Suppose now that **every distinct pair** must light exactly once over the whole sweep. Prescribe either the center stop or the next stop. Each card still needs one self-match at center. Elsewhere the self-readings are free. Rows may be added as needed. Draw a graph whose vertices are cards, joining the pairs that must light late.

**Three columns suffice exactly when every connected component has at most one cycle.** Moreover the minimum number of rows follows from a choice of roots.

In a row used by two or more cards, each participating card can have only one hole. Otherwise a pair would have multiple flashes. A private row needs only a middle hole if it is used for a self-test. In a shared row containing a middle hole there can be no left hole, as that would light early. At most one card in that row can have a right hole, as two would light too late. For this construction reverse the earlier arrow convention. Direct each late edge from the card using M to the one using R. Each card has exactly one M, so at most one outgoing edge is possible. Every component therefore has at most as many edges as vertices.

Conversely, direct each tree toward a root. In each component with one cycle, direct the cycle consistently and point all other edges toward it. This is a special case of the [bounded-degree orientation problem](https://doi.org/10.1016/0016-0032(65)90340-6). Put all cards with the same successor in one middle row. Include one group for cards with no successor, if any exist. Punch the successor's R in each group row that has one. Cards with the same successor cannot be adjacent, so their middle matches are correct. Give each remaining center pair a private row using L on one card and R on the other.

**Minimum height.** For a fixed orientation let the nonempty successor groups have sizes $s_1,\ldots,s_g$. With $n$ cards and $m$ late pairs the minimum is

$$
g+\binom n2-m-\sum_i\binom{s_i}{2}.
$$

Any shared middle row must lie in one group. Merging all middle rows in a group saves rows and covers more center pairs. A row with no middle can supply at most one center pair because neither side may repeat. This proves the formula.

Every tree orientation with outdegree at most one has a single root. Each nonroot receives its degree minus one incoming edges, while the root receives its full degree. The number of cards with no successor is fixed. A group of size s contributes $[s>0]-\binom{s}{2}$ to the variable part of the formula. Making a degree-one vertex the root increases that part by one compared with its nonroot value. At degree $d\ge2$ the change is $-(d-1)$. Thus a **maximum-degree root** minimizes the height. An isolated vertex is already its own root. In a component with one cycle the indegrees are forced.

For the seven labels, prescribe late exactly for the disjoint pairs. The graph is a triangle of singletons, one leaf at each singleton, and isolated ABC. The successor sizes are 2, 2, 2, 1. The strict task needs **16 rows**. The original three-row puzzle saves thirteen by tolerating extra off-center flashes on overlapping labels.

### A short four-card challenge

Use just A, B, C and D. Ask AB, AC and BC to flash at 3 and all other distinct pairs at 2, exactly once during the sweep. This requires **seven rows**. Also delay AD and it takes only **four**. Also delay BD and no height suffices. The first graph is a triangle and an isolated vertex. Its four singleton groups give $4+3=7$. Adding AD permits groups of sizes 2, 1, 1 giving $3+2-1=4$. Adding BD creates a second cycle.

Here is the four-row layout. Each entry names every card punched at that position. A dash means no punch.

| Row | L | M | R |
|---:|---|---|---|
| 1 | – | A | B |
| 2 | – | B | C |
| 3 | – | C, D | A |
| 4 | B | – | D |

## Why five columns can program arbitrary budgets

Four letters defeat the original three-column task at any height. The four singletons alone need six late edges with at most four outgoing arrows. An even number of equally spaced columns cannot give a unique self-match at centered reflection since each matched position is then paired with a distinct mate.

With $2r+1$ columns, $r\ge2$, prescribe **any finite list of flash stops** in $0,\ldots,4r$ for each unordered pair of different cards. Repetitions demand simultaneous lights. An omitted pair must stay dark. Give each card a private middle row for its self-test. For each requested flash at d, take a fresh row. Choose noncentral column numbers x,y from $0,\ldots,2r$ with $x+y=d$ and put one hole on each card at its assigned column. If d equals the middle column index r, use 1 and $r-1$. For other d, use an extreme column if possible without the other summand being r. For $d=3r$ reflect the construction for r. Equal summands on two different cards are fine. Only the intended pair meets on this row. No side hole in a private flash row can add a center self-match.

This gives five columns as the smallest centered width for arbitrary alphabets in the original task. It also programs arbitrary finite multiplicities of **births** at integer pin budgets $1,\ldots,4r+1$, independently on every distinct pair. This construction bounds the number of rows by the number of cards plus the number of requested flashes. It does not generally minimize height. For richer changes in whole solution spaces see [the rail and gate](../spaces/filtration.md). For different entrance and exit alphabets with shared docks see [Switchyard](../boards/dock_partitions.md).

## Reproduction and precedents

~~~powershell
py -3 -B lab/mirror_budget.py
py -3 -B lab/mirror_budget.py --mode scan --pair AB ABC
py -3 -B lab/mirror_budget.py --mode identify
py -3 -B lab/mirror_budget.py --mode verify
py -3 -B lab/mirror_budget.py --mode thin
py -3 -B lab/mirror_budget.py --mode wide
py -3 -B lab/mirror_budget.py | py -3 -B lab/mirror_budget.py --mode check --request -
~~~

The last command checks the generated solution. To test your own cards, pipe a JSON object mapping each of the seven labels to a list of holes. In thin mode provide card names and late pairs. In wide mode provide card names and flashes, optionally adding an integer radius of at least two. Output rows list the card names punched in each column from left to right.

~~~powershell
'{"cards":["P","Q","R"],"late":[["P","Q"],["P","R"]]}' | py -3 -B lab/mirror_budget.py --mode thin --request -
'{"cards":["P","Q","R"],"flashes":[["P","Q",0],["P","Q",3],["P","Q",3],["P","R",8]]}' | py -3 -B lab/mirror_budget.py --mode wide --request -
~~~

Verification compares the minimum-height algorithm with exact cover over all possible individual rows, including the diagonal self-test obligations. Of the 1,099 labeled simple graphs on one through five cards, both methods found the same minimum on 676 and agreed on impossibility for 423. The checker also projects wide layouts back to their requested signals at radii two through seven.

Superimposed perforations have long been used for [optical coincidence retrieval](https://patents.google.com/patent/US3240114A/en). [Chung, Salehi and Wei](https://fanchung.ucsd.edu/mypaps/fanpap/97_opticalorthocodes.pdf) study binary sequences with controlled overlaps under cyclic shifts. The present test uses a finite reflected translation without wraparound. It specifies the stop and multiplicity of an overlap, optimizes physical rows in a restricted case and relates detents to affordable pin motions. Historical priority is open.
