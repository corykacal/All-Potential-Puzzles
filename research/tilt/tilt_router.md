# Eight tilts per permutation, even with arbitrary controls

Give two permutations of $n$ places. Can a maze apply either one repeatedly, with the same effect on a single ball, a full set of balls or any subset? Can a player find a shortcut by reversing a tilt partway through the intended sequence?

**Result.** A fixed connected three-dimensional board uses $O(n^{3/2})$ open cells in a box of the same volume. Every control word has a common interpretation for every starting place. For configurations on marked pads the minimum number of tilts equals **eight times** the shortest word length in the two supplied permutations. This holds for labeled balls and for colors, including a repeated color.

Use a cubic grid with a fixed open set. Each command slides every ball along one signed axis until blocked. Wait until all balls have settled before the next command. A ball occupies one cell. Uppercase $X,Y,Z$ mean positive axes and lowercase $x,y,z$ mean negative axes. Only observations after settling count, and each command costs one. A goal names the occupied pads and the labels or colors there. Partial tilts, friction, bounce and mid-slide steering are outside the model.

## A five-ball challenge

Start with ball $i$ on pad $i$ for $i=0,\ldots,4$. Use the cycle $(0\,1\,2\,3\,4)$ for bit zero and the swap $(0\,1)$ for bit one. Leave the first two balls in place at the finish and put balls $2,3,4$ on pads $4,2,3$ respectively. Intermediate movement is unrestricted.

One of the two shortest solutions is $00001010000$ with each bit expanded using the two commands below. The physical control word is 88 tilts long. In this instance the board has 1,906 open cells and 3,360 reachable settled configurations. Exactly 120 are on pads. The [tests](../../lab/test_tilt_router.py) search the entire six-command graph using simultaneous movement and separately search the directed two-generator graph.

| Bit | Eight successive tilts |
|---|---|
| 0 | Z Y X Z y x z y |
| 1 | z Y X z y x Z y |

## A four-tilt permutation between faces

The [constructor](../../lab/tilt_router.py) first solves a simpler problem. In a $k$ by $k$ array send source $(r,c)$ to destination $(a,b)$. Use row-major indices starting at zero. Join input row $r$ to output column $b$ by an edge for each source. The bipartite multigraph is $k$-regular. For any set of left vertices the incident edges require at least as many right neighbors, by counting degree. Hall's theorem supplies a perfect matching. Remove one matching at a time to obtain $k$ colors $h=0,\ldots,k-1$. Parallel edges represent distinct sources.

Use the following points in order, multiplying every coordinate by a fixed pitch of at least two.

$$
(r,c,0),\quad(r,c,h+1),\quad(r,k+b,h+1),\quad
(k+a,k+b,h+1),\quad(k+a,k+b,k+1).
$$

Open all lattice points along these segments. Each route uses $Z,Y,X,Z$. At any common height there is at most one Y segment per source row and one X segment per output column. Vertical lines are private to each input or each output. At the turn between Y and X, the first coordinate is low and the second high, so there is no vertical line. At the other two turns the low and high coordinate ranges exclude an unintended horizontal direction. Pitch keeps distinct parallel lines apart, and an orthogonal crossing in the interior offers no stop. Therefore even arbitrary commands from an endpoint or turn can only wait, advance or retreat on that same route. This slab by itself permits reversal.

## Returning to the same pads

Put $k=\lceil\sqrt n\rceil$. Pad the array by fixed points for the coloring calculation, then omit all extra paths. Each real pad is $(12r,12c,0)$. For bit $i$ let $s=1-2i$ and use its own coloring $h$. For each edge $(r,c)\mapsto(a,b)$ put

$$
R=12r,\ C=12c,\ A=12a,\ B=12b,\quad U=A+12k,\ V=B+12k,
$$
$$
D=B+4+4i,\qquad H=4s(h+1),\qquad J=4s(k+1+((a+b)\bmod k)).
$$

Open the eight legs with vertices

$$
\begin{array}{lll}
q_0=(R,C,0)&q_1=(R,C,H)&q_2=(R,V,H)\\
q_3=(U,V,H)&q_4=(U,V,J)&q_5=(U,D,J)\\
q_6=(A,D,J)&q_7=(A,D,0)&q_8=(A,B,0).
\end{array}
$$

At each $q_j$ for $1\le j\le6$ open one more cell opposite the direction of leg $q_jq_{j+1}$. Call it pocket $j$. Also extend the final Y line of each destination pad to $(A,B+9,0)$, called its cap. That line includes both positions $B+4$ and $B+8$.

As in the [general automaton construction](tilt_space.md), connect the input stems in the plane $z=2$. Along each occupied row open the segment joining the first and last pad projections there. Join these segments along the first column. This connects the open set. Every incoming vertical line through the added cells continues past the plane, and no intended stop is in or adjacent to the new passages. The only pockets at $z=3$ are at the distant $(U,V)$ coordinates.

**Why the stops are exact.** The first horizontal pair uses the four-tilt coloring. The return pair uses the Latin square $(a+b)\bmod k$, distinct across every output row and column. Thus for each bit and occupied return level, the Y lines have distinct $U$ and the X lines have distinct $D$. The two sets of levels are disjoint. The vertical lines have three types.

* Lines through pads join the two first turns of a common source.
* Lines at $(U,V)$ join the levels on each side of the board, with a gap between the two sides. There is one destination per bit at each such pair.
* Lines at $(A,D)$ belong to a single destination and bit. They end at zero.

At $q_2$ and $q_5$ the coordinate pairs $(R,V)$ and $(U,D)$ belong to none of these vertical types. At $q_1,q_3,q_4,q_6$ the unused horizontal direction is absent by the low and high ranges. At zero the last Y segments of different pads are disjoint with a gap. The only intentional shared stops are the pads and caps. All main vertices have coordinates divisible by four. A pocket is one step from its own vertex and can have no neighbor on another line perpendicular to its leg, since the changed coordinate would have to be a multiple of four. Distinct pockets are at least two cells apart in Manhattan distance. At the cap the same argument applies using the outer return position. As in the slab, interior crossings never stop a ball. The whole board fits in a box with sides at most $24k,24k,16k+3$.

## Every possible command

There are 28 phases per pad index. Two are the pad and its cap. Each bit has seven turns and six pockets indexed by the starting pad. All these stops are distinct. The following rules follow from the open lines above.

* From a pad the two Z directions choose a first turn. Positive Y reaches the cap. Only negative Y leaves the cap, returning to that pad.
* At a turn, following the next leg advances one turn. Its opposite goes to that turn's pocket. Only the forward command leaves the pocket, going to the next turn without stopping at the old turn.
* Reversing the preceding leg from turn one swaps the bit, keeping the source. From any later turn it goes to the preceding pocket.
* Turn seven has a special next leg. Negative Y reaches the destination pad and positive Y reaches its cap. Either move emits the chosen bit and replaces the pad index by the image under its permutation.
* Every remaining direction waits.

Thus the command history fixes a phase and emitted bit string independently of the initial pad. On any one command the map of pad indices is a permutation. Two distinct balls cannot share a maximal open interval in the commanded direction, since their single-ball endpoints would then coincide. Consequently simultaneous play follows these same rules for **every subset** of initially occupied pads, by induction.

Each emitted bit costs at least eight tilts. Choosing a first turn costs one and advancing to the output takes at least seven more. The displayed sequences achieve equality and end on pads. Equality for a finish on pads requires direct advances throughout, since an emission to a cap would require another tilt to reach the pad. Thus even the **number of shortest solutions** is preserved when the two bits are counted as separate choices. For a nonempty initial configuration, if its orbit on pads has size $m$, exactly $28m$ settled configurations are reachable. Each phase can be entered from any pad arrangement without another emission, and its positions uniquely recover that arrangement.

With a single ball, the other pads seen at the first return or within eight tilts are exactly the prescribed nonidentity neighbors. The [open-cell lower bound](tilt_bound.md) therefore applies. The exponent $3/2$ is sharp in the worst case for this contract.

## Counting every command word and predicting random play

Fix a nonempty initial arrangement on pads and a goal set of pad arrangements. Let $A(t)$ count binary words reaching the goal by length. Let $P(t)$ count all six-direction command words reaching the goal by length, including wasted tilts. The following formula applies to every pair of permutations and every such goal.

$$
D=1-8t+14t^2,\qquad
S=\frac{1-5t}{D},\qquad
B=\frac{t^8(1-4t)^6}{D^7},\qquad
\boxed{P(t)=S(t)\,A(B(t)).}
$$

To see this, split a command word at each visit to the pad phase. At a pad there are three commands that wait. A fourth goes to the cap, where five commands wait and one returns. Thus the series for one excursion that emits nothing is
$$
L=3t+\frac{t^2}{1-5t},\qquad \frac1{1-L}=S.
$$
Each bend from two through seven has this same series for waiting or retreating to the preceding pocket and coming right back. Advancing to the next bend, or finishing at a pad from bend seven, has series
$$
F=t+\frac{t^2}{1-5t}.
$$
Here the second option goes via the outgoing pocket or the final cap. At bend one a retreat toggles the bit. For either prescribed final bit, there are $4^j$ prefixes of $j$ waiting or toggling moves with a suitable initial Z direction. In fact, read backwards from the prescribed bit. There are three ways to wait and one to change bit at each step, then the initial direction is determined.

Consequently any number of idle pad excursions followed by the first excursion completing a prescribed bit has series $S\,tF^7 S^6/(1-4t)=B$. Each bit ends on a pad ready to start afresh. There is one final idle factor $S$. This gives the formula by unique splitting. Conversely, every coefficient of $A$ can be recovered successively because $S(0)=1$ and $B$ starts with $t^8$ with coefficient one. Even counts that forget which commands succeeded retain the binary count sequence.

**Random controls.** Choose each tilt independently and uniformly. Then $B(1/6)=1/2$, so the next completed excursion with a bit almost surely occurs. Its bit is fair and independent of the time taken, since both conditional time distributions are identical. Starting afresh at each such pad return gives independent repetitions. The mean number of tilts per bit, including idle excursions, is
$$
\left.\frac{tB'(t)}{B(t)}\right|_{t=1/6}=66.
$$
Thus expected first arrival time at any pad goal is exactly 66 times the mean number of fair binary steps to that goal. Sum the expected duration of the next excursion over all prefixes still short of the goal. This also covers an initially achieved goal or an infinite mean.

## Checks and prior work

Run `python -B lab/tilt_router.py` and `python -B lab/test_tilt_router.py`. The audit uses the open voxels to replay all $168n$ phase, index and command combinations. Tests cover every ordered pair through four pads, incomplete squares, a missing cap, off-program commands, the five-ball search and the separate slab. A direct command count from pad zero to each of five pads through length 48 checks the series formula. These are discrete model checks. There is no physical or Lean verification here.

[Alon, Chung and Graham](https://mathweb.ucsd.edu/~ronspubs/94_04_routing.pdf#page=7) use repeated matchings for permutation routing on product graphs. [Reiss and Szeszlér, Section 3.2](https://real.mtak.hu/20801/1/jh2005_reiss_szeszler.pdf#page=6) use bipartite coloring to assign heights in three-dimensional channel routing. Their wires must be disjoint. The present paths can cross inside a straight run.

[Becker et al., Theorems 2–4](https://swarmcontrol.ece.uh.edu/wp-content/papercite-data/pdf/becker2014-reconfiguring-massive-particle.pdf#page=10) already realize matrix permutations by four planar tilts and combine generators, including the cycle and swap used above. [Fekete et al., Theorems 1 and 4](https://arxiv.org/pdf/2611.37557#page=5) treat simple planar environments and trade space against sequence length. Here the question is whether every command word, including mistakes, respects the same permutation action for every occupancy and preserves the shortest distance up to one exact factor. No claim of priority or optimality of eight tilts is made.

[Fekete et al., Tilt Automata, Observation 9 and Lemma 10](https://www.ibr.cs.tu-bs.de/users/fekete/hp/publications/PDF/2026-tiltautomata_socg.pdf#page=9) already give a common interpretation for words returning to representative cells in a quadratic-area planar implementation of binary automata. The construction above specifies all intermediate phases in three dimensions and also handles simultaneous blocking balls. For noninvertible transitions see the [eleven-tilt construction](tilt_space.md) with a single ball.
