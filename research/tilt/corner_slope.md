# When moving away from the goal always saves a command

One bead starts in any chamber. A command slides it to the far end of the maximal uninterrupted interval on one signed coordinate axis. Before seeing the bead choose a word. The keeper may omit any $k$ calls, including fewer than $k$. Win when every possible play ends at G. Pay the length of the word and reset to a new hidden start. Let $L_k$ be the optimum, possibly infinite.

Use a finite subset of an integer lattice with $d\ge1$ varying coordinates. Ignore constant coordinates. Physical three-axis examples use the [chamber model](tilt_turn.md) subject to its drive assumptions. Extra dimensions describe an abstract register puzzle. No inertial or fabrication claim is needed.

## The minimum possible slope

Each varying coordinate requires at least one direction to approach G from some start. That direction must occur at least $k+1$ times, by deleting every one of its occurrences otherwise. If any goal coordinate is strictly between its extremes then both directions on that axis are required. Thus

$$ L_k\ge(d+1)(k+1) $$

unless G is a corner. Reflect a corner so all its coordinates are maximal. A sink is a cell where every positive command is blocked. If a second sink exists the same bound holds. Starting there, the keeper could otherwise omit all the negative commands.

**Theorem.** If G is the only positive sink then there is an integer $C$ with
$$
L_k=dk+C\qquad\text{for all sufficiently large }k .
$$
Conversely, the two obstructions above exclude this eventual price on all other boards. The test uses just coordinate extrema and immediate neighbors. In particular a limiting price strictly between $d$ and $d+1$ is impossible. No general claim about existence of a limit in the obstructed class is required.

**Trimming.** Take a script tolerating $k+1$ omissions. Mark the last positive occurrence on each axis. Under any history with at most $k$ omissions, the bead must be at that axis maximum just before the marked call. Otherwise skipping that call as well would make success impossible. A positive tilt there does nothing. Erase all $d$ marked calls together. To see this preserves robustness for $k$, replay any omissions of the shorter word at the same surviving positions in the original, with every marked position kept. All marked calls are idle on this very run. Hence
$$
L_{k+1}\ge L_k+d .
$$
This works also for the positive-only optimum. It extends the [track deletion argument](tilt_chain.md#the-known-forward-test) to branching motion with reversals. The key difference is that the proof uses forced idleness, with no need to match a prescribed subsequence.

**Bounded excess.** On the positive move graph discard loops. Each remaining edge increases the coordinate sum. Let $R$ be the largest number of edges in a directed path. Use $R+k$ rounds containing every positive axis once in any order. At least $R$ rounds are intact, each advancing at least one edge unless already at the unique sink. Even broken rounds never move backwards. Thus
$$
L_0\le L_k-dk\le dR.
$$
The integer excess cannot decrease, so it eventually stabilizes. This proof bounds how many times the excess can change. It does not bound the last change by that number.

## Eleven chambers that need a retreat

Read each layer left to right and top to bottom. X moves right, Y down and Z toward layer two. Lowercase reverses the axis. Dots are solid.

~~~
z=0    z=1    z=2
o..    o..    ooo
o..    oo.    .oo
...    ...    ..G
~~~

For **every** $k\ge0$ the two optimal costs are

| Allowed calls | Optimal script | Cost |
| --- | --- | --- |
| All six | $y(ZX)^{k+1}Y^{k+1}$ | $3k+4$ |
| Positive only | $(ZX)^{k+2}Y^{k+1}$ | $3k+5$ |

The ordinary positive cost is at least five. From $(0,1,0)$ the only productive positive calls are successively Z, X, Z, X, Y. A length-three signed solution must contain each positive command by quota, so four is a lower bound with all calls. Trimming adds three per omission to both lower bounds.

For sufficiency, after an intact ZX pair any cell is at $(2,0,2)$, $(2,1,2)$, G or $(1,1,1)$. The last possibility needs another intact ZX. Intervening partial pairs never undo progress, and a final Y sends the top right column to G. With the preliminary y executed, every cell below layer two is now at $(0,0,0)$, $(0,0,1)$ or $(1,1,1)$. Partial pairs before the first intact pair cannot produce a state needing two more pairs. Thus one intact pair suffices. If y is omitted, at least two intact pairs survive. The positive-only word always leaves two. In both cases at least one Y survives.

Consequently even when all starts admit positive progress, excluding negative moves from a solver can lose at **every** budget in dimension three. In dimension two the [corner theorem](tilt_corner.md) makes the two costs equal eventually.

### How many shortest scripts?

Put $n=k+1$. Allowing the retreat saves one call and reduces the number of shortest scripts from
$$
\frac{1}{2n+1}\binom{3n}{n}\quad\text{to}\quad n .
$$
We count words in the fixed coordinate system, before any omissions.

**Positive calls.** A positive word solves precisely when it contains ZXZXY as a subsequence. Necessity follows from the forced route out of $(0,1,0)$. For sufficiency, after the first selected Z, the only possible cells below layer two are $(0,1,1)$ and $(1,1,1)$. Y fixes both. After the selected X only the second can remain below, and the next selected Z clears it. In layer two a subsequent X followed later by Y suffices, with any other positive calls interspersed.

By the [ordered grid criterion](tilt_chain.md#the-known-forward-test), surviving $k$ omissions requires $n$ copies of ZXZXY, increasing strictly in position at each fixed role. Consequently at least $n+1$ occurrences each of Z and X are needed, and at least $n$ of Y. At the optimum these counts are exact. In copy $i$, numbered from one, the two Z ranks must be $i,i+1$. The first needs $i-1$ predecessors, the second needs $n-i$ successors, and the two are strictly ordered. The X ranks are pinned in the same way. Thus deleting all Ys must leave $(ZX)^{n+1}$, and the $i$th Y must follow the $(i+1)$st X. These conditions suffice by taking those very ranks for every copy.

Remove the opening ZX. Among the remaining $2n$ fixed letters interleave $n$ Ys so that each prefix contains at least twice as many fixed letters as Ys. Call these steps $+1$ and $-2$, respectively. Prepend a $+1$ to get a path with total one and strictly positive partial sums. Conversely every such path begins with $+1$ and removing it recovers an allowed interleaving. Among all rotations of any step word of total one, exactly one has strictly positive partial sums. It begins just after the last minimum of the prefix sums, including the empty prefix. Indeed later sums must be strictly larger, and earlier sums must be at least that minimum because wrapping adds one. All rotations are distinct since a repeated block would make the total divisible by the number of repeats. The count is therefore $\binom{3n+1}{n}/(3n+1)$ as claimed.

**All six calls.** The complete list is
$$
y(ZX)^k Z Y^j X Y^{n-j},\qquad 0\le j\le k .
$$

First, the only ordinary solution of length four is yZXY. From $(0,1,0)$ a route avoiding both $(0,0,0)$ and $(0,0,1)$ still needs the five forward steps above, even if it backtracks. Either of those two cells needs at least three further calls because all three coordinates differ from G. So the first call must be y to $(0,0,0)$, from which ZXY is forced in three moves.

Trim a shortest signed word $k$ times. The result must be yZXY. Trimming preserves every negative call and the first occurrence of each positive direction, so the word starts with its sole negative y and has $n$ copies of each positive command. For $k\ge1$, omitting y leaves a positive script tolerating $k-1$ more omissions. Its Z and X counts still meet the grid bounds exactly, forcing the projection $(ZX)^n$. This also holds for $k=0$ by the ordinary solution.

If the first Y precedes the last Z, omit all $e\le k$ earlier Zs. From $(0,0,0)$ the first Y then lands at $(0,1,0)$. Of the remaining $n-e$ Zs the keeper can leave just one, defeating the forced route. Also the last X must precede the last Y. Otherwise omit the first $k$ Xs from start $(0,0,2)$, where Y is blocked until X. This proves the stated form.

Conversely, consider the first $k$ ZX pairs. One intact pair suffices if y survives, and two suffice if it does not. In those cases the bead already has maximal X and Z coordinates and at least one Y survives. Otherwise every omission is spent on y or those first $k$ pairs. If y survived, the bead is in layer two or at $(0,0,0)$, $(0,0,1)$ or $(1,1,1)$. If y was omitted, at least one early pair survived, leaving at worst $(1,1,1)$ below layer two. In either case the intact suffix $Z Y^j X Y^{n-j}$ first reaches layer two and then solves because $n-j\ge1$.

## A tower and a product rule

One can prescribe **when** the marginal price changes. In three dimensions the bead can even be required to escape through a single opening in the ceiling.

First change the goal of [Bypass](tilt_corner.md#choosing-when-the-shortcut-loses) temporarily. Each start need only **visit** the goal at some time, which may depend on the start and deletions. Its optimal price remains
$$
P_H(k)=\min\{3(k+1),H+2k\}.
$$
Indeed the two axis quotas are still necessary. Below $3(k+1)$ use the same [odd blocks](tilt_corner.md#forcing-a-positive-solution) to delete $k$ commands. Replace each surviving block by one **positive** tilt on its axis. All but possibly the last block had this same final effect already. If a play first visited the goal within a block, that interval contains G. Its positive endpoint is G. The replaced word therefore reaches G by this block and stays there. This gives an ordinary positive solution of length at most the original price minus $2k$. The argument covers a visit in the last block even if the block ended negatively. The original upper bounds already finish at G.

Attach a unit step directly above the old G and end the puzzle there. In dimension $d>3$ continue that staircase with a single step on each remaining fresh axis. The only way up is through the old G. Before the first visit to G, calls on new axes do nothing. Spending the entire omission budget on the planar calls gives the visit lower bound, and every new axis separately needs $k+1$ positive calls. Conversely run the planar solution followed by $k+1$ copies of each new positive step in order. This also gathers starts on the staircase. The exact price is
$$
(d-2)(k+1)+P_H(k).
$$
Thus the eventual excess $C$ can be any integer at least $d+1$. A path using each axis once gives $C=d$. A board attaining the other side of the slope gap uses just five planar cells, at $(0,0),(1,0),(0,1),(0,2),(1,2)$ with goal $(1,2)$, and the same staircase. The cell $(1,0)$ is a second positive sink, and repeating each call of xYX before the staircase attains $(d+1)(k+1)$.

For multiple switches take the Cartesian product of independent boards on disjoint axes. Each projected script must tolerate the full omission budget by itself. Conversely any shuffle of locally robust scripts works. Hence the price is exactly the sum of the prices even with one shared keeper. With Bypass parameters $H_i$ the increment from $k$ to $k+1$ is
$$
2m+\#\{i:k<H_i-3\}
$$
for $m$ boards. This allows any finite multiset of positive switch times. The product rule does not assert additivity if several mazes share a command axis.

## Evidence and scope

[CornerSlope in Lean](../../proofs/CornerSlope.lean) proves trimming, monotone excess, the repeated-round upper bound and the sink dichotomy. It assumes distinct positive commands, one repair for each deficit, idleness without a deficit and a bounded decreasing rank on productive positive moves. [LatticeBoard](../../proofs/LatticeBoard.lean) derives these laws from full slides on every finite list of cells and proves the theorem above for boards. [RetreatBoard](../../proofs/RetreatBoard.lean) proves both prices of the eleven chambers and the single retreat, [BoardProduct](../../proofs/BoardProduct.lean) the product rule and [SwitchTimes](../../proofs/SwitchTimes.lean) every list of positive switch times. The number of shortest scripts and the tower remain separate mathematical arguments.

Run the [generator and independent checks](../../lab/test_corner_slope.py) with

~~~sh
python -B -m unittest lab.test_corner_slope
~~~

The tests search shortest signed and positive-only scripts independently of the formula. They also replay the proposed words against all omission patterns by carrying each possible position set forward at each budget. The three-dimensional tower and the eleven-chamber retreat puzzle use ordinary full slides. The higher-dimensional product can be played on separate boards with separately addressed controls. The proof concerns ideal transitions, with no test of hardware or historical priority.
