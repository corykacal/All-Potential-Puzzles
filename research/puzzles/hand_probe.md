# Notched Quilt

**Turn just the diagonal upside down.** Nine identical squares sit in a grid. Each has one small notch. You can turn pieces over by rows or columns. The two flips use different axes. You can never pick out a single tile.

Eight sweeps suffice. There are 16 shortest solutions, but write any of them around a bracelet and they are the same sequence up to turning the bracelet over. Move two of the target marks and the minimum rises to nine, with **288** shortest solutions.

## Make the nine tiles

Cut nine equal squares from plain card. In each square make a small triangular nick in the **top edge, a quarter of the way from the left**. Leave the corners intact. The off-center position matters. It makes all eight possible poses visible even if the paper is identical on both sides.

Place the tiles in three loose rows of three, with room for fingers. Number rows from top to bottom and columns from left to right. Start every tile with the nick in that same top position. In the goal, the diagonal tiles have the nick on the bottom edge, a quarter of the way from the right. Everything else must look exactly as it did at the start.

~~~text
Start     Goal     Second challenge
· · ·     X · ·     · X ·
· · ·     · X ·     X · ·
· · ·     · · X     · · X

·  top edge, left of center
X  bottom edge, right of center
~~~

1. For a **row sweep**, choose one row or two neighboring rows. Turn every selected tile over, top to bottom, around the horizontal line through its own center.
2. For a **column sweep**, choose one column or two neighboring columns. Turn every selected tile over around its own **bottom-left to top-right diagonal**. Pinch those two corners and swap the other two.
3. Return each tile to its own square. You can handle them one at a time. Complete the whole sweep before starting another. A single line and a pair both cost one sweep. No flat spins.

Check your fingers on a fresh tile. A row sweep puts the nick on the bottom edge toward the **left**. A column sweep instead puts it on the **right edge** below center. Undo either sweep by repeating it. To reset a whole solution, perform its sweeps in reverse order.

**Hint.** Try a row, a column, the same row and the same column. Only their intersection changes. It flips four times and ends up rotated half a turn. Can you share work between the three intersections?

### Solutions

Here R12 means rows 1 and 2 together. C3 means just column 3.

~~~text
Diagonal          R12  C23  R3  C3  R23  C12  R1  C1
Second challenge  R12  C23  R3  C3  R1  R3  C12  R2  C1
~~~

In the first challenge, starting with **R12 C23** forces the remaining six sweeps if you insist on eight. Swapping C23 with the next R3 spoils the answer. In the second challenge, the two separate row sweeps in the middle arise because rows 1 and 3 cannot be taken together.

## Why the notches expose a matrix

Use east and north coordinates in each square, with initial notch $(-1,2)$. The row action $R(x,y)=(x,-y)$ and column action $C(x,y)=(y,x)$ are involutions. Their commutator $RCRC$ is the half turn $Z(x,y)=(-x,-y)$. It commutes with both actions. Thus switching the order of adjacent R and C actions costs exactly one extra $Z$ on their overlap.

This is a tangible version of the [support test](../words/run_marker.md#reading-the-answer-as-an-equation). Away from the overlap the flips cancel. On the overlap their failure to commute is visible and has order two, as in the [four-counter tests](../words/pass_steps.md). Here we ask how many **individual sweeps** it costs to build a whole image, allowing all the commutators to interleave.

Record a row sweep by a binary column vector $a$ indicating the rows selected. Use $b$ for a column sweep. For a final picture made entirely of start poses and half turns, define $M_{ij}=1$ when position $(i,j)$ is half turned. All additions below are modulo two.

**Sweep rule.** A script makes exactly $M$ if and only if its row vectors sum to zero, its column vectors sum to zero, and
$$
M=\sum_{\text{row sweep }a\text{ before column sweep }b} ab^\mathsf{T}.
$$

To see this, move every row action to the right past the later column actions. These exchanges contribute the displayed sum of half turns. On a tile the remaining column and row actions reduce to their parities. Neither a lone reflection nor the product of the two different reflections can give the required start or half-turn pose, even after a further half turn. All eight images of our notch are distinct. Both parities therefore vanish, which also suffices.

### When any number of parallel lines can move together

For a nonzero binary target of rank $r$, the exact minimum and number of shortest scripts are
$$
2r+2,\qquad 2\prod_{i=0}^{r-1}(2^r-2^i).
$$
The empty picture takes no moves. The score counts ordered lists of sweeps, ignoring the order of handling tiles inside a sweep.

Indeed the row masks must span the column space of $M$ in the sense that their span contains it. They also sum to zero. Thus at least $r+1$ are needed. Likewise for column masks. At equality the script alternates. Adjacent sweeps of the same type could be replaced by their sum, skipping a zero, contradicting the lower bound. This argument also prohibits adjacent sweeps of the same type at the bound in any restricted menu, since the lower bound applies even after dropping restrictions.

Start with a row sweep. Denote the cumulative sum of rows just before column sweep $j$ by $P_j$ and its column mask by $b_j$. The sweep rule gives
$$
M=\sum_{j=1}^r P_j b_j^\mathsf{T},\qquad
P_{r+1}=0,\quad b_{r+1}=\sum_{j=1}^r b_j .
$$
Choose any ordered basis $P_1,\ldots,P_r$ of the column space of $M$. The coordinates of its columns determine the $b_j$ uniquely and they are independent. Use row masks $P_{j-1}+P_j$ with $P_0=0$. All required masks are nonzero. Conversely equality forces such a basis. This gives the standard ordered basis count above and a factor of two for starting on either axis. By comparison, finishing one four-sweep commutator before beginning another would cost $4r$ because each contributes a single outer product and the displayed decomposition attains $r$ products.

## Pairs turn optimization into path cover

Return to one line or two. Choose a graph $G$ on the line numbers, using its edges as the permitted pairs for **both** rows and columns. Every singleton is available. A list of pairs on a slip of paper is sufficient. The original rules use the path $1,2,\ldots,n$.

Let $p(G)$ be the fewest disjoint simple paths covering all $n$ vertices. A single vertex counts as a path. **For the diagonal challenge on an $n$ by $n$ board the minimum is**
$$
\boxed{2n+2p(G).}
$$
Moreover a minimum script can select every row and every column exactly twice. Thus the same construction minimizes the number of times each individual tile must be handled, four, independently of any nonnegative handling prices.

**Lower bound.** For the row sweeps draw a multigraph on the line numbers and a new vertex 0. A pair gives its own edge. A singleton $i$ gives the edge $0i$. Every line has even degree by the sweep rule, hence 0 does too. The graph is connected. Otherwise all masks have even intersection with a nonempty component away from 0, contradicting the full rank needed for $M=I$.

Take an Euler circuit starting and ending at 0. If it uses $L$ edges it has $L-1$ internal visits. Keep one occurrence of each nonzero vertex, **breaking the list** at every deleted visit. The $L-1-n$ deletions leave at most $L-n$ runs. These are disjoint paths in $G$ covering every vertex. Thus the row sweeps cost at least $n+p(G)$. Apply the same argument to columns. Each line occurs at least twice since it must occur and its degree is even.

**Upper bound and recipe.** Take one covering path with line labels $i_1,\ldots,i_m$. Draw a chain of $m+1$ dots numbered $0$ to $m$ with the successive edges labeled $i_1,\ldots,i_m$. Visit the even dots in increasing order, then the odd dots in decreasing order, then return to dot 0.

* For each jump sweep the **rows** labeling the chain edges crossed by the jump.
* Immediately sweep the **columns** labeling the edges touching the arrival dot.

Every jump crosses one or two consecutive edges and every dot touches one or two. Thus all pairs are allowed. For example, line labels 1,2,3 give dot visits $0,2,3,1,0$ and exactly the eight sweeps printed above.

At each column sweep, the cumulative row mask consists of the edges between 0 and the current dot. A column label occurs exactly at the two endpoints of its edge. The two cumulative masks there differ by precisely that edge, giving its single diagonal mark. The row mask returns to zero. Each chain edge is crossed twice, once going out and once coming back. Thus the path costs $2(m+1)$ sweeps with every line selected twice. Concatenate these scripts for the covering paths to finish the proof.

**A design consequence.** Even when every puzzle is solvable, deciding if $2n+2$ sweeps suffice is NP-complete. It asks exactly whether the pair graph has a Hamilton path. A script has polynomial length and can be checked directly. Hardness follows even when the pair graph is a grid graph with missing sites, by [Itai, Papadimitriou and Szwarcfiter, Corollary 1 and the observation on unspecified endpoints](https://www.ibr.cs.tu-bs.de/courses/ws2122/ag/Papers/Ch8/1982-Itai_GridGraphs.pdf#page=6). The graph specifies permitted pairs on a separate card. The adjacent-only version has the explicit solution above.

## All scripts at the rank bound

Allow different row and column pair graphs $G,H$, with singletons on both sides. For $n\ge2$, let $h$ be the number of Hamilton paths in $G\cap H$, counting reversal as the same path. The exact number of diagonal scripts of length $2n+2$ is
$$
\boxed{4(n+1)h.}
$$
Thus a shared spanning path is necessary even if each graph separately has many spanning paths. For one tile there are just the two commutators.

**Recover the hidden path.** Consider an alternating script starting with rows, with $N=n+1$ sweeps of each type. The multigraph of the column sweeps is connected and even on $N$ vertices with $N$ edges. It is a simple cycle because $N\ge3$. Removing 0 leaves a spanning path of line labels in $H$.

Turn this into the chain of dots used in the recipe. Each column sweep is a dot. A line label joins its two occurrences. To see the chain, walk the old cycle from 0 and list the edges traversed. These are the dots in path order, joined by the nonzero vertices encountered. Consecutive columns in **time** need not be consecutive on this chain.

At each dot put its cumulative row mask $P_j$. The masks at the two ends of the chain edge labeled $i$ differ by the single coordinate $i$, because column $i$ of the target is that unit vector. The last column sweep has mask $P_N=0$. Thus the row sweep between any consecutive dots in cyclic time is forced. It selects exactly the chain edges between them. The wrap from last dot to first gives the initial row sweep.

**Only one cyclic order works up to reversal.** The cycle of visits has $n+1$ jumps of chain length one or two. Each of the $n$ cuts between consecutive chain dots must be crossed at least twice. The two end dots each force their incident length-one jump, since each has just two possible neighbors in range. Thus total jump length is at most $2(n+1)-2=2n$. Equality forces every possible length-two jump, of which there are $n-1$. These join the even dots into one path and the odd dots into the other, with the two ends joined as in the recipe. In particular **every consecutive pair of edge labels** occurs together in a row sweep. The recovered path belongs to $G$ too.

Conversely each common path gives exactly $2N$ row-first scripts. Choose a starting dot and one of the two directions around the forced cycle. The dot masks are all distinct, and the path can be recovered from them, so nothing is counted twice. The same count applies starting with columns. Equivalently, moving the first sweep to the end preserves the half-turn target by centrality. All cyclic shifts and reversals for a given path are distinct. This proves the formula and the bracelet claim.

### Change the target or the tool

For a target with one mark per row and column, say row $i$ needs column $\pi(i)$, relabel the columns by the rows they serve. A column pair $i,j$ is now allowed if $\pi(i),\pi(j)$ are neighbors in the original column graph. With ordinary line adjacency on both axes, length $2n+2$ therefore works only for the two long diagonals. More generally use the ordinary script and rename each column $i$ to $\pi(i)$. Split any forbidden column pair into two singleton sweeps. Each adjacent pair occurs once, so this costs one extra sweep per broken adjacency. With exactly one break this is optimal, proving nine for the second challenge. The argument gives an upper bound when there are more breaks.

Direct search gives the following results for the nine-tile diagonal.

| Allowed sweeps | Minimum | Shortest scripts |
|---|---:|---:|
| Single lines | 12 | 8,376 |
| Single lines or neighbors | 8 | 16 |
| Any one or two parallel lines | 8 | 48 |
| Any nonempty set of parallel lines | 8 | 336 |

**The nick must distinguish all eight poses.** Put it instead at a corner on the column mirror axis. That column flip fixes a fresh tile. In the one-tile challenge R, C, R moves a nick from upper right to lower right, upper left and finally lower left, which looks like a half turn. The four-sweep lower bound would be false for this observation.

## Precedents and checks

[Demaine et al., Lemma 4 and Section 5](https://arxiv.org/pdf/1106.5736#page=9) already use even horizontal and vertical move counts to localize changes on Cartesian products of cubie clusters. Their [ideal-solution reduction](https://arxiv.org/pdf/1106.5736#page=23) uses interleaved repeated lines and proves hardness for solving a specified subset of a thin cube. These are close precedents. The paper squares here stay in fixed positions. Their two flips have a central half turn as commutator. The claims here concern the exact script prices, optimal path construction and counts for the stated sweep permissions. Historical priority remains unverified.

The [solver](../../lab/hand_probe.py) minimizes the number of missing adjacencies in an ordering by dynamic programming over the last vertex and remaining set. Splitting at missing edges gives a path cover, and concatenating any cover gives an ordering with at most that many breaks between paths. For unrestricted masks it uses binary elimination. The independent breadth-first search stores the actual notch position on each tile and reflects the selected positions, with no rank or path-cover test.

~~~text
python -B lab/hand_probe.py --check
python -B lab/hand_probe.py --size 4 --pairs 12 13 14
python -B lab/hand_probe.py --free 101 011 110
python -B -m unittest lab.test_hand_probe
~~~

The [checks](../../lab/test_hand_probe.py) compare physical-state search with all 512 unrestricted targets on nine tiles, check all eight three-label pair graphs, test the swapped target and an incorrect move order, and compare the path algorithm to permutation enumeration for every graph through five labels. The catalog of arbitrary pair graphs is a model for changing the rules with a paper card. There is no mechanism preventing an illegal flip. No physical trial, player test or Lean proof has been performed.
