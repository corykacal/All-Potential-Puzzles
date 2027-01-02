# Breakwater

**Can twelve identical pieces make a filter that still works after a failure?** Cover a 5×5 board except for its center cell. Give each domino one round post at its midpoint. Let a small puck slide from the center to the outside. Trap a larger puck even if an opponent removes any one post of their choice.

The answer is unique up to symmetry. The same rule scales to every odd side length at least five. The proof below classifies all maximally resistant tilings, including the ones that fail the small-puck test. These are mathematical results for an ideal model. The construction, proof and flip game are proposals from this project. No claim of historical priority or measured print performance is implied.

## Rules and units

The board has $(2n+1)^2$ cells. Cell **indices** $(i,j)$ range from $-n$ to $n$, with north positive. Their **centers** lie at $(2i,2j)$ in half-pitch units. Place axis-aligned dominoes over adjacent cells, covering every cell exactly once except $(0,0)$. The vacancy is in the tiling. The sliding surface is flush across it. Ignore tile seams.

Test one circular puck at a time. Its center starts at the origin. It may translate continuously at fixed height, with positive clearance, until free of the board. The posts stay fixed. A deletion disables just that post and leaves the floor unchanged. No tipping, lifting, flexing, wall around the board or moving a tile during an escape test.

Inflate every post by the puck radius. The puck center must avoid the resulting closed disks. Write $a$ for the small effective radius and $R$ for the large one. The main theorems assume

$$
5/3 < a < 2,\qquad 2 < R < 3/\sqrt{2}.
$$

| Example specification | Value |
|---|---|
| Cell pitch | 20 mm |
| One coordinate unit | 10 mm |
| Post diameter | 12 mm |
| Small puck diameter | 24 mm, giving $a=1.8$ |
| Large puck diameter | 29.2 mm, giving $R=2.06$ |

Write $r$ for the **fewest posts an adversary must remove to free the large puck**. A board with $r=3$ withstands any two deletions. All counts below use a stationary board and indistinguishable dominoes. Rotated placements count separately until symmetry is explicitly factored out.

## The five-by-five solution

Each letter below occupies one domino. The dot marks the starting cell.

~~~text
A A B B C
D D E E C
F F . G G
H H I I J
K K L L J
~~~

The small puck follows $(0,0)\to(-1,0)\to(-1,4)$ and continues north. It stays at least 2 units from all posts. For the large puck, join the post centers in each of the cycles **D E I H D** and **A B C G J L K F A**. Each polygon encloses the origin. Consecutive centers are at most 4 apart, so each segment lies in the union of the two inflated disks. The cycles have no common post. A single deletion leaves at least one whole barrier.

There are 196 tilings. The small puck escapes in 112. Eight tilings withstand every one-post deletion, four of which let the small puck out. Those four are rotations of the diagram.

## Why resistance has a sharp upper and lower bound

Call the cells with $\max(|i|,|j|)=k$ **ring $k$**. A domino spanning rings $k$ and $k+1$ is a radial domino at $k$. A domino within a ring is tangential.

**Lower bound.** Join consecutive centers around ring $k$ to make a square. Each point on it is within 1 of a cell center and hence within 2 of that cell's post. If no post incident to the ring is removed, this square blocks the large puck. All $n$ rings must be hit. Each deletion hits at most two. Thus $r\ge\lceil n/2\rceil$.

**Diagonal step.** Call a cell clear if its own post has been deleted or it is the central vacancy. Every remaining post is at least $\sqrt5$ from a clear cell center because all posts one unit away would have been incident to it. A diagonal step between clear cell centers is safe. Translate and reflect to study the segment from $(0,0)$ to $(2,2)$. A post $(u,v)$ has integer coordinates of opposite parity. If $|u-v|\ge3$ its distance to the supporting line is at least $3/\sqrt2$. Otherwise $|u-v|=1$. An interior closest projection would give $u+v=1$ or $3$, making it a post incident to one of the two clear cells.

**Upper bound.** Delete the posts of the $n$ cells $(1,1),\ldots,(n,n)$. Walk diagonally through their centers and continue outward. Hence every board satisfies

$$
\lceil n/2\rceil\le r\le n.
$$

If only boards passing the small test are considered, the same bound holds for $2<R<\sqrt5$. Use the [straight escape criterion](barrier_census.md). Orient the clear strip north with posts at $x=-3,1$ on every positive row. Remove the $n$ posts at $x=1$ on those rows. The north ray $x=0$ clears the remaining posts by at least $\sqrt5$. The wider range applies to this bound and the constructions below. The uniqueness proof uses the stricter diagonal threshold.

## Which tilings attain the maximum?

For $n\ge2$ and $2<R<3/\sqrt2$, the complete list of tilings with $r=n$ is

1. Tile each ring independently by pairing consecutive cells in one of its two alternating patterns.
2. Start with one of the four rotations of the 5×5 solution, then tile rings $3$ through $n$ independently in either alternating pattern.

Every listed board has $n$ barriers with pairwise disjoint sets of posts. Each separately tiled ring supplies its own square barrier. The five-by-five core supplies two. This proves sufficiency. Necessity takes a local shortcut argument.

### A sideways step around a post

Suppose two clear centers are orthogonal neighbors. Translate and turn them to $(0,0)$ and $(0,2)$. Call the possible posts at $(\pm2,1)$ their flanks. If either flank is absent, take the two straight segments through $(1/2,1)$, reflected if necessary to bend toward the absent flank. This path stays at least $\sqrt5$ from remaining posts.

To check the first segment, parameterize it by $(t/2,t)$ for $0\le t\le1$. The starting distance is at least $\sqrt5$. At the bend, the only possible posts closer than $\sqrt5$ are incident to a clear cell or at the missing positive flank, as enumeration of the integer coordinates of opposite parity shows. For an interior perpendicular projection one needs $0<u+2v<5/2$. None of the integer points with $u^2+v^2=5$ satisfy that. For squared norm at least 9 the projection subtracts at most $4/5$ from the squared norm. Reflect in $y=1$ for the other segment.

### A radial domino can save one deletion

Consider a north-facing radial domino from index $(i,k)$ to $(i,k+1)$, $|i|\le k$, $1\le k<n$. Use the analogous argument after rotation on each other side.

- If $i+k$ is even, reach $(i,k)$ by $k$ diagonal steps increasing the row each time. Delete the post of each visited cell. The radial domino's outer cell is now clear too.
- If $i+k$ is odd, then $|i|\le k-1$. Reach $(i,k-1)$ by $k-1$ diagonals and step north into the deleted radial domino, spending at most $k$ deletions in total. This works unless **both** adjacent columns $i-1,i+1$ carry parallel dominoes spanning rows $k-1,k$.

Once at the inner cell, step north across the deleted domino unless both adjacent columns carry parallel dominoes spanning rows $k,k+1$. Finish with $n-k-1$ diagonals increasing the row, deleting at most one post per step. Choose horizontal signs to stay within the board. Continue outward on reaching the rim. This costs at most $n-1$, contradicting maximal resistance.

Consequently, on a board with $r=n$, any radial domino with even $i+k$ forces both lateral neighbors to be parallel across the same two rows. Each such neighbor still on the side now has a neighbor crossing outward, so the exception for the incoming step is impossible. It too forces both flanks. Propagation gives a **full strip** of parallel dominoes in columns $-k-1$ through $k+1$, including the two beyond the corners. The only alternative for a radial domino is an **isolated** one with odd $i+k$ flanked on both sides by parallel dominoes spanning the previous pair of rows $k-1,k$.

### Why the strips stop at the core

Suppose $k\ge2$ and no domino arrived from ring $k-1$. An isolated outward domino would need an incoming flank from that ring, since at least one of $i-1,i+1$ has absolute value at most $k-1$. Only full strips remain possible. Adjacent sides cannot both carry one because they share a corner. A single strip consumes an odd $2k+1$ cells of the $8k$ cells in the ring. Two opposite strips leave two disconnected arcs of $2k-1$ cells each. Neither remainder can be tiled within the ring. Thus no domino goes outward, and the argument continues inductively.

At $k=1$, isolated outward dominoes require both corners along their side to pair inward along the two flanks. Adjacent isolated dominoes compete for a corner, opposite ones compete for a side midpoint. With no full strip there could be at most one isolated domino, excluded by parity. This yields the first family.

Otherwise rotate the full strip to the west. It pairs columns $-2,-1$ throughout rows $-2$ to $2$. North and south can have neither a full strip nor an isolated domino because their western flanks are occupied. Another full strip east would leave the north and south midpoint cells stranded. Parity therefore requires the isolated east domino from $(1,0)$ to $(2,0)$, and its two flanks are forced.

At ring 2 the west is occupied. The north and south cannot have full strips, and any isolated one would need a flank in column zero from row $1$ or $-1$, already occupied. On the east an isolated domino at row $\pm1$ would force $(1,\pm2)$ to pair with $(2,\pm2)$, stranding $(0,\pm2)$, with the same sign throughout. A full east strip is impossible because $(2,0)$ is occupied. Thus the remaining cells pair uniquely as in the diagram. For $n=2$ the boundary already excludes outward dominoes. For larger boards induction now forces all outer rings to be independent.

## Counting the optimal filters

There are $2^n+4\cdot2^{n-2}=2^{n+1}$ maximally resistant tilings for $n\ge2$ before applying the small-puck test. The first family never passes that test because its first ring lacks the required outward pairs. In the second family the displayed core offers north and south chutes. A further ring extends exactly one of those two, depending on its alternating pattern. Every subsequent ring must continue the chosen one.

This leaves **four** solutions at $n=2$ and **eight** for every $n\ge3$. They form one orbit under rotations and reflections. The choice of full-strip side and, for $n\ge3$, which neighboring direction opens, distinguishes the placements. At $n=1$ the two ring tilings both have $r=1$ and neither passes the small test.

## Constructing every intermediate resistance

For any $\lceil n/2\rceil\le r<n$, begin instead with this core.

~~~text
A A B B C
D D E E C
F F . G G
H I J K L
H I J K L
~~~

Partition rings $3,\ldots,n$ into $n-1-r$ adjacent pairs and the remaining singles, in any order. Use these instructions in **cell indices**, with shell positions numbered counterclockwise from zero at $(k,0)$.

- For one ring, pair every odd position with the following even position modulo $8k$.
- For a double block $k,k+1$, join $(k,0)$ to $(k+1,0)$ and $(-k,1)$ to $(-k-1,1)$. Pair consecutive cells on each of the remaining arcs. The omitted positions on ring $j$ are $0$ and $4j-1$, leaving two even arcs.

Both choices continue the northern strip. Each block and the core independently enclose the center by the square-barrier argument. To breach them, delete G and one post per block. In half-pitch coordinates choose $(2k,-1)$ for a single and $(2k+1,0)$ for a double. Move from $(0,0)$ to $(0,-1/2)$ and continue east. The remaining core posts are at least $\sqrt5$ from this path. In the eastern columns of every added block, the nearest remaining side posts have $|y|\ge3$. Top and bottom posts are farther from the ray. Thus exactly one deletion per block, plus G, suffices. There are $r-1$ blocks, giving the prescribed $r$.

## Turn the Tide

Reuse the 5×5 board. Keep its orientation fixed. Turn the starting arrangement into its quarter-turn counterclockwise image. Letters only show pairings.

~~~text
AABBC    CCGJJ
DDEEC    BEGIL
FF.GG    BE.IL
HHIIJ    ADFHK
KKLLJ    ADFHK
~~~

A side is open if the small puck can reach it first from the center, using the lines through the outer cell centers for the four boundaries. Equivalently, look for a **contiguous 2×4 rectangle** flush against that side, filled with four dominoes parallel to the side. Rotate this visual test for a vertical side.

Flip a parallel pair in a 2×2 square to the other orientation. The square may not touch **any** side open before the move. At least one side must remain open after it. Test the completed positions and set the puck aside while handling tiles. This rule makes the transition graph directed. Lifting two posts can open the large-puck barrier during a move.

The **unique shortest solution** takes eight flips. Each pair of digits below gives the column then row of the square's upper left cell, starting at 1 in the board's upper left.

~~~text
13  34  13  14  12  31  41  42
~~~

The third flip undoes the first in a changed setting. Open sides go from north and south to north alone after move 1, west alone after move 5, then west and east after move 8.

## How to check the finite results

For the 5×5 census, repeatedly choose the first uncovered cell in row order and pair it with each still free orthogonal neighbor. Skip the vacant center. This gives each tiling exactly once. I checked the resulting continuous-motion claims by two kinds of finite certificate.

- **Escape.** Search the integer points in $[-4,4]^2$ by horizontal, vertical or diagonal unit segments. Check each segment's endpoints and midpoint against the squared effective radius. All post centers are integral, so those samples include the closest projection whenever it is internal. On reaching a boundary, continue normally outward. Failure of this restricted search alone would be inconclusive.
- **Barrier.** Connect post centers less than twice the effective radius apart. Their joining segments are covered. A closed walk with odd crossing parity against a generic ray from the origin proves separation. Propagate binary crossing labels from a root in each connected component. Inconsistent labels give the required walk. For a particular exit side, close the other three sides with line segments. Include perpendicular connectors from disks reaching those walls to the feet of their projections on the walls. The same parity test now forbids reaching the selected side first. This uses the principle behind [Kumar et al., Point Separation and Obstacle Removal by Finding and Hitting Odd Cycles](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SoCG.2022.52).

At the stated example sizes the certificates resolved every test for all 196 tilings, both puck sizes and each of 13 deletion choices including no deletion, giving 5,096 cases. The visual rule also agreed with the individual exit-side tests in all 784 cases.

Generate flip neighbors by scanning the sixteen possible squares, excluding those containing the vacancy. Of 196 tilings, 112 have an open side. The restricted graph has 352 directed moves. Breadth-first search from the diagram gives layer sizes $1,2,2,4,6,10,10,12,10,14,10,16,9,6$. Sum shortest-path counts over all parents in the preceding layer, starting with one at the source. The target has depth eight and count one. Keeping an open passage but dropping the ban on touching an open side gives 32 shortest solutions of length six.

## A hinged version of the same escape test

Suspend two equal links of length 5 units above the 5×5 board, with the shoulder over the center. Separate the links vertically, allow unrestricted shoulder rotation and elbow angles from 0 to $\pi$, and put the test puck at the tip. Only the tip intersects the post layer. Fold the links back over each other to start.

For a tip at distance $\rho$ and azimuth $\phi$, set $\alpha=\arccos(\rho/10)$. Choose shoulder angle $\phi-\alpha$ and relative elbow angle $2\alpha$. Adding the two link vectors gives exactly the desired point. This is the equal-link case of [planar inverse kinematics](https://publish.illinois.edu/ece470-intro-robotics/files/2024/02/ECE470Lec11-2.pdf). The reach disk contains the entire board and extends beyond all inflated posts. A polygonal escape can be lifted continuously by choosing the initial shoulder angle while folded, discarding any prefix that returns to the center, and following a continuous azimuth thereafter. Conversely every permitted arm motion projects to a puck motion.

Thus the two embodiments preserve **existence of escape** under the stated assumptions. They can differ in effort, dexterity and observation. This is a kinematic proposal. Joint design, friction, post attachment and print tolerances still require physical testing.
