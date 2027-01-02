# Three Landings

**Find one sequence of tips that works from three different starts.** Stand the same brick on a different face for each run. The first run must finish northeast, the second southwest, and the third right back at the start. Restore the writing on the brick each time.

On an open table there are **48 shortest scripts**. Draw one square around the starting point and just **one** of them fits. Make the square smaller and the shortest script gets longer twice before the puzzle becomes impossible.

## Try it with one brick

Use a rectangular block with edge lengths 1, 2 and 3 in the same unit. Six equal little cubes fixed together in a single layer of two by three will do. You also need paper, a pencil and a ruler. On 5 mm graph paper with a 1 cm unit the playing square is 29 little squares on a side.

1. Draw a square of side **14½** with its center marked. Mark two finish points, one 3 units right and 3 up from center, the other 3 left and 3 down. North is away from you.
2. Put the brick on its smallest face, short edge east-west. Label the faces pointing east, north and up **1, 2, 3** respectively. These labels give the thickness *through* each face. Leave the three opposite faces blank.
3. Write a script of E, W, N and S. Each letter tips the brick a quarter turn over the corresponding bottom edge. Keep the brick over the square. No sliding, spinning, lifting or tipping across a corner.
4. Run the **same script** from each start below. Between runs pick up the brick, set it in the new pose and center its footprint. Win when all three runs reach their own finish and all three labels point the way they did at the start of that run.

| Run | East face | North face | Top face | Finish of the footprint center |
|---|---:|---:|---:|---|
| A | 1 | 2 | 3 | Northeast mark |
| B | 2 | 3 | 1 | Southwest mark |
| C | 3 | 1 | 2 | Center |

The score is the number of letters in your script. Try **16**. Each direction is relative to the paper throughout. The starts are cyclic rotations around a corner, so all three are possible on the same brick. Reversing the letter order and exchanging E with W and N with S undoes a run.

**First hint.** East tips travel different distances. Watch which edge the brick pivots on. Each time A makes a long step, one of the other runs makes a short one.

### Solution

~~~text
NWNE  SSEN  WWWN  ESSE
~~~

If a run misses, check its center after each group. The coordinates below are in **half units**, with east and north positive.

| Tips | A | B | C |
|---:|---:|---:|---:|
| 0 | (0,0) | (0,0) | (0,0) |
| 4 | (2,9) | (−1,7) | (−1,8) |
| 8 | (7,7) | (3,0) | (2,5) |
| 12 | (−2,12) | (−12,4) | (−10,8) |
| 16 | (6,6) | (−6,−6) | (0,0) |

## Which opposite landings are possible?

Take any three distinct side lengths $0<a<b<c$ in the same cyclic arrangement. The runs have initial width, depth and height triples

$$
\ell_A=(a,b,c),\qquad \ell_B=(b,c,a),\qquad \ell_C=(c,a,b).
$$

Call a finish balanced if C returns home, A and B move by opposite vectors, and the labels of every run are restored. Work first on an open plane.

**Theorem.** If the two gaps $b-a$ and $c-b$ have irrational ratio, the only balanced displacement is zero. Otherwise write
$$
b-a=gr,\qquad c-b=gs,\qquad r,s\text{ coprime positive integers},\quad
D=g(r^2+rs+s^2).
$$
Then A can move exactly to
$$
(Dt,Du), \qquad t,u\in\mathbb Z,\qquad t\equiv u\pmod2 .
$$
For every such displacement the minimum script length is
$$
\boxed{\displaystyle 4(r+s)(|t|+|u|)+4\, [\text{exactly one of }t,u\text{ is zero}].}
$$
If the player may ignore the labels while restoring the footprint and height, remove the parity requirement. The same length formula holds.

For the original brick $D=3$. Sending A to $(3,0)$ while B goes the other way and C stays home is impossible with the labels. Ignore the labels and **ENEN WWWW SESE** does it in 12, with the initially east and north labels pointing west and south. To stay on that axis and restore the marks, the first nonzero target is six units away and costs 20 tips. The diagonal target costs 16 even though the total horizontal plus vertical displacement is the same.

### Six poses record every displacement

Ignore which side of a pair of faces is up. Use 1,2,3 to mean the axes initially pointing east, north and up in each run. Every tip exchanges one horizontal axis with the vertical one. E and W make the same exchange X. N and S make the same exchange Y. Thus the unsigned pose travels on a six-cycle.

~~~text
pose          123    321    312    213    231    132    123
edge              X      Y      X      Y      X      Y
pivot axis        2      3      1      2      3      1
~~~

On an X tip with pivot axis $j$, the distance traveled by the footprint center in run $i$ is
$$
\frac{a+b+c-\ell_{ij}}{2}.
$$
Indeed the center starts half the old width from the pivot and ends half the old height beyond it. A Y tip uses the same formula with the appropriate pivot. Each of the six edge types is uniquely specified by horizontal direction X or Y and pivot index. Crossing an edge either way on the pose cycle permits either sign of that tip on the table.

For a successful word the unsigned walk is closed. The totals on all six edges have the same parity, since the two edge counts at each vertex sum to an even degree. Also every E contributes the same sum $a+b+c$ of eastward distances across the three runs. A W removes that sum. Balance therefore requires equally many E and W, and equally many N and S. The three X counts add to an even number, so all six edge counts are even.

Write $2p_j$ for the signed E minus W count at pivot $j$, and $2q_j$ for N minus S. Both integer vectors sum to zero. The displacement in run $i$ becomes
$$
(-\ell_i\cdot p,-\ell_i\cdot q).
$$
Returning C forces $(c-b)p_1=(b-a)p_2$ and the same equation for $q$. This proves the irrational case. In the rational case the only possibilities are
$$
p=t(r,s,-r-s),\qquad q=u(r,s,-r-s).
$$
Substitution gives the stated displacements.

### The marks remember a half turn

Fix one initial axis $j$. On every tip for which it is not the pivot, it switches between vertical and horizontal. A closed unsigned walk therefore sends it into the vertical position on exactly half those tips. For E and N a sign reversal occurs on entry to vertical, for W and S on exit. Indeed an E tip sends the signed frame $(x,y,z)$ to $(z,y,-x)$, and N sends it to $(x,z,-y)$.

Consequently its sign reversal count modulo two is half the number of tips moving it, plus the number of negative tips moving it. Equivalently take half the positive-minus-negative count of tips moving it, since the two expressions differ by an even number. The signed count of **all** tips is zero. Subtracting the tips about $j$ leaves sign parity $p_j+q_j$ modulo two. The initial frame returns exactly when these three parities vanish. At least one of $r,s$ is odd, so this is precisely $t\equiv u\bmod 2$.

### Construct a shortest word

Put $2|p_j|$ copies on each corresponding X edge and $2|q_j|$ copies on each Y edge. The counts are lower bounds and give the main term in the formula. When both coordinates are nonzero the support is the entire cycle. When exactly one is nonzero the active edges are three disjoint pairs of vertices. Connecting them costs at least two more edges, each traversed at least twice because its desired signed count is zero. Choose any two of the three missing edges and give each two copies.

The resulting multigraph is connected with even degrees, so it admits an Euler tour from 123. Use the prescribed sign of every active edge. On a newly added edge use one tip of each sign. The sign proof guarantees the required finish independently of the chosen tour. The zero target takes the empty word. This proves the sharp bound.

## Counting shortest scripts

For each minimum choice of edges let $2m_i$ be the multiplicity of cycle edge $i$, numbered from zero in the diagram. The zero target has one shortest word. Otherwise each of the six vertices is used. On a closed tour the clockwise minus counterclockwise crossing count is constant around the cycle, say $2w$. Thus clockwise and counterclockwise multiplicities are
$$
A_i=m_i+w,\qquad B_i=m_i-w,\qquad -\min_i m_i\le w\le\min_i m_i.
$$

For each $w$ compute
$$
T=\sum_{j=0}^5\left(\prod_{i<j}B_i\right)\left(\prod_{i>j}A_i\right),\qquad
K=T\frac{\prod_{i=0}^5 (A_i+B_{i-1}-1+[i=0])!}
{\prod_{i=0}^5 A_i!\,B_i!},
$$
with cyclic subscripts. Sum $K$ over windings and minimum edge choices, multiplying by two for each added edge type whose pair of signs can be ordered either way.

This is the [van Aardenne-Ehrenfest and de Bruijn last-exit count](https://pure.tue.nl/ws/files/3311129/597493.pdf). Temporarily distinguish every copy. The last exits at nonroot vertices form a tree pointing to vertex zero. Omitting edge $j$ of the cycle leaves the unique inward directions counted by its summand in $T$. Order the other exits freely at each vertex, including all exits at the root. Following the lists cannot stop away from the root by balance. If it stopped at the root with unused exits elsewhere, following unused last exits toward the root would force an unused exit there too. Thus the orders count precisely the rooted tours. Divide by the permutations of parallel copies. Each resulting walk plus sign choices gives a distinct direction string, since the direction itself determines the next unsigned edge.

For the opening challenge the signed half counts in cycle order are $(1,-2,1,1,-2,1)$. The count is **48**. For the marked six-unit horizontal challenge it is **88**. The unmarked three-unit horizontal target has **28** shortest scripts.

## Cutting the mat to select exactly one solution

For every brick with lengths $a,a+d,a+2d$ where $a,d>0$, give A displacement $(3d,3d)$ and use the opposite and home targets. The same 48 shortest open-plane words work for every such brick. For a centered square mat there is **exactly one 16-tip solution** throughout the interval
$$
5a+9d\ \le\ \text{side of mat}\ <\ 5a+10d.
$$
It is the printed script. No 16-tip solution fits below this interval. At the upper endpoint four others enter.

**Why checking landings suffices.** In a cross section perpendicular to the pivot, let the initial extent behind it be $w$ and the height $h$. At angle $\theta$ between zero and a quarter turn the horizontal projection measured from the pivot in the tipping direction is $[-w\cos\theta,h\sin\theta]$. This stays inside the union of the two landing footprints. Parallel extent is unchanged. Thus a roll cannot clip a straight mat boundary undetected between stops.

**Finite certificate for all $a,d$.** Enumerate walks of length 16 from 123 using edge counts $2,4,2,2,4,2$ with signs E,S,E,N,W,N in cycle order. At each pose try its two incident edges with positive remaining count. There are 48 completions. For each completion, rotate the eight labeled corners at every step in each of the three runs. Record both extreme coordinates along each horizontal axis, taking the negative of the minimum and doubling all coordinates. The largest recorded value is the required side.

Every recorded value has form $Pa+Qd$. The orientation fixes which face attains each extreme independently of the lengths. The [certificate test](../../lab/test_hand_motion.py) recovers $P,Q$ by running the same labeled corners with $(a,d)=(1,1)$ and $(2,1)$, then subtracting. The printed solution has every $P\le5,Q\le9$ and attains $(5,9)$ together. Four other words have every $P\le5,Q\le10$ and attain $(5,10)$ together. Each of the remaining 43 has a record with $P\ge5,Q\ge10$ and at least one strict inequality. This proves the interval and endpoint claims without sampling aspect ratios.

### What happens below the interval

For the $1,2,3$ brick, a separate breadth-first search gives these results. Touching the boundary is allowed. Each integer threshold applies up to but excluding the next integer because the doubled center coordinates and widths are integral.

| Side of mat | Fewest tips | Number of shortest scripts |
|---:|---:|---:|
| 10 or smaller | Impossible | 0 |
| 11 | 20 | 8 |
| 12 | 20 | 10 |
| 13 | 18 | 12 |
| 14 | 16 | 1 |
| 15 | 16 | 5 |
| 16 | 16 | 13 |
| Open plane | 16 | 48 |

The state is one signed orientation and six doubled center coordinates. Try all four tips, rejecting a landing if any absolute doubled coordinate plus the corresponding width exceeds the mat side. Count all arrivals at a state at its first depth. The search is finite since all accepted coordinates are bounded integers. On an 11½-unit mat try **ESEN WWNE SSWN WNES ESWN** for a 20-tip solution.

**Measurement allowance.** For the 14½-unit challenge the intended script has at least a quarter unit of margin on every side. Each other shortest script misses a boundary by at least a quarter unit. With nominal integer lengths all landings have centers on a half-unit grid, so one can also judge final centers with a strict quarter-unit window per coordinate. If each side length differs from its nominal value by at most $\epsilon$, the error in a center coordinate through 16 rolls is at most $16\epsilon$ and the error in any extreme is at most $16.5\epsilon$. Thus the exact shortest answer survives when $16.5\epsilon$ plus any other accumulated coordinate error is strictly below a quarter unit and marks are read correctly. This is a sufficient bound for the short challenge. The irrational-ratio statement concerns exact targets at unlimited length.

## Two reversible moves with an endless product

The [two shared projective planes](../spaces/double_plane.md) give the infinite dihedral group, generated by two involutions whose product has infinite order. The same brick gives a direct action of that group on the open table. Give it just two commands, Horizontal and Vertical. Remember whether the number of tips since the start is even or odd, for instance by turning over a coin every tip. Equivalently read the parity of the current permutation of the three dimensions.

| Before the tip | Horizontal | Vertical |
|---|---|---|
| Even | E | S |
| Odd | W | N |

Each command performed twice rolls straight back, restoring both the brick and coin. But starting even, three Horizontal–Vertical pairs spell **ENENEN**. Each unsigned edge occurs once in the positive direction on the table. Every axis enters vertical twice and the marks return. The displacement in every run is $(a+b+c,a+b+c)$. Repeating this six-tip block therefore gives unbounded travel. The product has infinite order and the action is faithful. Indeed an alternating word of even positive length is a nonzero power of the product or its inverse. An odd word changes the coin. If the player records only the six unsigned poses, the product instead has order three. This gives a physical way to see the information lost by ignoring location.

## Connections and checks

The [four-fork die](rolling_mission.md) records the signed frame on a fixed track. In Three Landings the same frame controls *how far* each run travels. The [one-meter rooms](../spaces/roof_gates.md) vary a travel allowance to open new possibilities. Here a single spatial allowance filters entire direction strings.

[Buchin et al.](https://erikdemaine.org/papers/DiceRolling_CCCG2007/paper.pdf) study rolling-cube puzzles. [Tuggle, Murphy and Lorch](https://www.torontomu.ca/content/dam/canadian-conference-computational-geometry-2022/papers/CCCG2022_paper_14.pdf) give a shortest-route algorithm with a required top label for a single cube. [Path planning for Platonic solids](https://doi.org/10.1371/journal.pone.0252613) uses pose search for edge rolling. The specific claims here concern one common direction script for three different starts of a scalene brick, the resulting displacement lattice and the mat interval. Historical priority is unverified.

~~~text
python -B lab/hand_motion.py
python -B lab/hand_motion.py --mat 11
python -B lab/hand_motion.py --open --sides 2 3 5 --target 1 -1
python -B lab/hand_motion.py --open --target 1 0 --unmarked
python -B -m unittest lab.test_hand_motion
~~~

The [solver](../../lab/hand_motion.py) accepts integer side lengths in increasing order, with targets specified in multiples of $D$. It uses the tour calculation on the open plane and finite pose search for small mats. The [tests](../../lab/test_hand_motion.py) also count by meeting two half scripts in the middle through length 16, check all eight corners independently of the center formula and exercise impossible marked targets. These are mathematical and digital checks. No hands-on trial, manufacturing test or Lean proof is claimed.
