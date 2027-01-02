# A countable limit on what a dial can select

Four interval sliders can present any **countable** list of compact planar puzzles. With any fixed finite number of sliders, even the family of parallel segments
$$L_c=\{(x,x+c):0\le x\le1/2\},\qquad 0\le c\le1/2,$$
is impossible if each can be selected and traversed with its prescribed visible history. No sphere, hole or bound on surface detail is needed.

Together with the [smooth construction](../universal/smooth_dial.md) this gives the minimum possible **largest guide dimension** for an exact universal dial with direct position readings. It is one for a single output and two for every larger number of outputs in the allowed nonquasianalytic classes. In the divergent case in that paper neither dimension suffices.

## The experiment

Each of finitely many real coordinates describes a whole slider. Legal poses satisfy arbitrary fixed unary and binary relations between coordinates. These include static obstacles and pair collisions. A setting pins designated control sliders at specified values. Two other sliders report $x,y$ directly. At a setting for $L_c$ every legal pose must report a point of $L_c$. Require a continuous motion with $x(s)=s/2,\ y(s)=s/2+c$ on $0\le s\le1$. All parts may move simultaneously. Reach the far end and reverse to reset. The visible horizontal travel is $1/2$. No charge is assigned to hidden motions.

One lift per setting is enough. Hidden poses may be nonunique. For closed constraints in a compact box, uniqueness of the pose per reported point automatically gives continuous lifting by compactness.

## Freezing coordinates

Let $A$ be any nonempty family of legal poses with all coordinates outside a set $S$ fixed. Take a tuple on $S$ satisfying the fixed tests internal to $S$. Suppose each entry is individually attained somewhere in $A$. Then the tuple can be combined with the frozen coordinates to give a legal pose.

Each mixed test has only one variable value. Its witness in $A$ has exactly those frozen coordinates. The individual witnesses need never coexist.

## Countability theorem

Take the lift for one of the offsets. Starting with an open parameter interval, process the coordinates in turn. If a coordinate is constant on a nonempty open subinterval, restrict to that subinterval. Otherwise keep the interval unchanged. After finitely many steps each coordinate is constant or nowhere locally constant there. The latter coordinates form $S$ and include both outputs. No pinned coordinate belongs to $S$.

For each $i\in S$ the range is a nondegenerate interval. The times when the coordinate is at either endpoint of its range form a relatively closed set with empty interior for each endpoint. Avoid all finitely many sets at once. Around the resulting pose on $S$ take an open box $B$ with rational endpoints strictly within the individual ranges.

The pair $(S,B)$ carries no frozen values. Inside that box keep exactly the tuples satisfying the original tests internal to $S$. This set is nonempty. **Every** tuple in it reports $y-x=c$, by the freezing argument. Consequently the same code cannot work for two offsets. There are only countably many codes.

This proof works for finite graph tracks too. On a smaller interval each nonconstant track variable stays in an open edge, since preimages of finitely many vertices have empty interior. Use countably based edge coordinates. Each visible report must still come from its own track by a fixed reading function.

* Each code captures an open subarc of the visible graph, by continuity at the chosen pose. Thus there are at most countably many distinct nonconstant real analytic functions on a common open interval whose graphs can each be selected and traversed with the indicated input parameter. Two such functions agreeing on that subarc agree everywhere.
* For segments a single pose suffices if its active coordinates are each at least $\delta>0$ from both ends of their ranges in $A$, with those ranges intervals. Normalize the $d$ unpinned coordinates to the unit interval and divide it into $N$ bins of diameter less than $\delta$. Encode each coordinate by its bin or a frozen mark. With $x,y$ active there are at most $N^2(N+1)^{d-2}$ offsets with such witnesses. Equal codes let the active values of one pose transfer to the other setting.

This argument covers reparametrizations with a subinterval of strict progress. A continuous traversal with dense pauses might not have one. [The pause obstruction](slider_pause.md) gives a separate lower bound even for such traversals.

## Four sliders attain the countable bound

Given any sequence of compact sets $K_j\subseteq[0,1]^2$ for $j\ge1$, let $a_j=2^{-j}$ and $U_j=[a_j,3a_j/2]$. Use a setting slider $t$, a hidden slider $u$ and the outputs $x,y$. The only three pair tests are the following closed sets, listed in the indicated coordinate order.

| Pair | Positive bands, union over $j$ | Additional band at zero |
|---|---|---|
| $(t,u)$ | $\{a_j\}\times U_j$ | $(0,0)$ |
| $(u,x)$ | $u=a_j(1+x/2)$ for $0\le x\le1$ | $\{0\}\times[0,1]$ |
| $(u,y)$ | $(a_j(1+r/2),y)$ for $(r,y)\in K_j$ | $\{0\}\times[0,1]$ |

Each positive band is compact, and all possible limits across distinct bands are included at zero. Since the $U_j$ are disjoint, at $t=a_j$ we have exactly $K_j$, with unique continuous lift $u=a_j(1+x/2)$. At zero we deliberately allow the whole square. These are pinned tasks, with no in-play requirement to move the setting from one band to the next. A finite list can omit the zero band.

For even the two segments $L_0,L_{1/4}$, three sliders $t,x,y$ cannot suffice. At the first setting, $(x,y)=(0,1/4)$ passes every test. Both individual values occur at that setting and the pair occurs at the second setting. It misses the first segment. Four sliders are optimal in the worst case for this interface.

## Realizing the three tests with connected solids

Use the [closed planar test](../universal/smooth_dial.md#a-smooth-test-for-a-closed-planar-set) three times, transposing the first pair to put $u$ first. A single profiled body moves by $(-u,0,0)$ and carries the three downward-facing test patches. The three independent tip bodies move by $(0,t,0)$, $(0,x,0)$ and $(0,y,0)$ respectively. Their relative translations are exactly the required pairs. Space the centers 20 units apart along the first axis. The three upper slabs, each with horizontal half-width three, join through a continuous backing between heights seven and eight. This clears the lower tips, whose highest point is at zero. The unit strokes keep unrelated patches separated. Each tip is a single connected solid. Rectangular guides fix all orientations. This uses no further movable body. It inherits exact touching, infinitesimal detail and the lack of a uniform error margin from the planar test.

## What happens if motion is ignored?

In the [universal compact relation](../universal/compact_dial.md#using-a-fixed-set-of-profiles) take the nonempty compact space of triples $(t,x,y)$. A Cantor set maps continuously onto this space. For instance repeatedly cover each compact node by finitely many nonempty compact children with diameter tending to zero by depth, and use successive finite bit blocks to choose children surjectively. Nested choices give the continuous surjection. Use the Cantor code as $u$ and three closed pair tests imposing the three coordinate functions of that surjection. The same four-body construction gives every compact planar fiber. Yet every continuous motion has constant $u$, hence constant reports. A test of the feasible positions alone would declare this mechanism universal.

## Formal scope

[ScalarBox.lean](../../proofs/ScalarBox.lean) verifies freezing, transfer, the three-pose lower bound and the matching tagged construction assuming a separating scalar encoding. For disjoint reports indexed by infinite bit streams, `local_obstruction` proves impossibility given local basic sets as in the proof. It includes the finite-coordinate coding and the diagonal argument. Obtaining the neighborhoods from continuous paths, embedding bit streams into the interval of offsets, and the smooth geometry are written arguments.

[Binary encodings of finite constraints](https://cs.uwaterloo.ca/~vanbeek/Publications/BCvBW02.pdf) use a related extra-variable principle. [Ghrist and LaValle](https://epubs.siam.org/doi/abs/10.1137/040609860) study curvature and coordination of one-dimensional robots. Here countability comes from freezing and a countable base, even when the desired spaces have trivial topology. The result concerns a fixed mechanism with independent pins and direct reports. A setting-dependent decoder, a three-variable test or a planar moving part changes the problem. No priority or physical test is claimed.
