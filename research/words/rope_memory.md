# The hidden winding

Two fixed square posts, one cord and a sliding eyelet make a puzzle with **85,009 distinguishable settings at the same visible home position**. The limit on cord payout lets the player read its history.

In the first challenge two windings have the same length, the same number of turns in each direction and zero net winding around either post. Four attempts distinguish them. Eight suffice to identify the hidden winding and put it back. Give the player a payout gauge and both costs halve.

[Play with a keeper](#play-with-a-keeper) · [Answer](#answer) · [Geometry](#the-two-post-geometry) · [Memory count](#how-much-memory) · [Handoffs](#a-station-that-retains-history) · [Probe theorem](#how-long-can-the-secret-stay-hidden) · [Checks](#checks-and-prior-work)

## Play with a keeper

Use a pencil, two slips of paper and a screen. The keeper chooses either slip in secret.

~~~text
Copper   bAAABaabaB
Silver   bAAABabaaB
~~~

1. The player names one of **a, A, b, B**. Lowercase winds counterclockwise around the indicated post. Uppercase goes clockwise.
2. The keeper appends that letter on the right. If it cancels the last letter, erase both. Opposite cases of the same letter cancel.
3. Compute the run from the table. If it exceeds 263, undo the attempt and say **blocked**. Otherwise keep the new word and say **yes**.
4. Identify the slip and restore its exact starting word. Every attempt costs one, including a refusal. There is no reset. In a second round have the keeper also announce the run at home after each answer.

| Reading a reduced word | Run to add |
|---|---:|
| Empty | 0 |
| First letter | 28 |
| Repeat the previous letter | 24 |
| Change post, keep direction | 26 |
| Change post and direction | 28 |

Score the worst case over both possible slips. No mid-turn view, sound, force or timing information passes the screen. The keeper can use the cord mechanism below in place of paper in the ideal model.

## Answer

Try **b A b A**. Runs after applying each command are shown below. Only the yes or blocked result is public in the first round.

| Slip | Start | b | A | b | A |
|---|---:|---:|---:|---:|---:|
| Copper | 262 | 234 | 208 | 232 | 260 |
| Silver | 262 | 234 | 210 | 236 | 264, blocked at 236 |

On Copper restore with **a B a B**. On Silver use **B a B** because the final command never took effect. With the gauge, stop after **b A** and restore with **a B**. This resolves a distinction that would be lost by retaining only the registered position, the original run or the two ordinary winding counters.

## The two-post geometry

Use the [height-ordered strand](rope_station.md#geometry-and-travel) with fixed posts extending all the way between the guides. The lower eyelet is fixed at the origin. The **upper eyelet moves**, starts and ends each command at the origin in plan, and follows a prescribed path. The strand is the graph of a planar path over height $0\le z\le H$. It may cross itself in projection, while different heights stay apart in space. The reel can take up excess material outside the chamber. It cannot pay out more than the cap.

In planar units the open interiors of two squares are forbidden. They have half-side 3 and centers $(-7,0)$ and $(7,0)$. The surrounding rectangle can be $[-13,13]\times[-6,6]$. A letter runs from home to a near corner, along three sides of that square, then from the other near corner to home. With axes as drawn on squared paper the two positive guides are

~~~text
a   (0,0)  (-4,3)  (-10,3)  (-10,-3)  (-4,-3)  (0,0)
b   (0,0)  (4,-3)  (10,-3)  (10,3)     (4,3)    (0,0)
~~~

Reverse each route for its uppercase letter. The eyelet reaches home after each command, even if it has to back out of a blocked turn. A keeper or constrained drive must enforce complete routes and exact backtracking on refusal. Extra free paths between commands, partial-turn reports and lifting over a post are outside the rules.

**Why a word is stored.** The planar trace from the bottom eyelet to the top is a based loop at home. A move of the top along a guide appends its homotopy class on the right. This follows by tracing the boundary of the continuous deformation rectangle in height and time. The two loops generate the free group of the punctured rectangle. One can cut upward from each top edge midpoint to the frame to read the signed crossings. Fixed-end deformations preserve the reduced word.

### Exact shortest run

Let $D(w)$ be the shortest planar run in class $w$. To draw a taut representative of a nonempty reduced word keep each letter's three outside sides. The first and last home connections have length 5 each. Replace every intermediate trip through home by a bridge.

| Adjacent letters | Bridge | Length |
|---|---|---:|
| Same letter | Along the near face | 6 |
| Other post, same direction | Horizontally over the gap at $y=\pm3$ | 8 |
| Other post, opposite direction | Diagonally through home | 10 |

Replacing a trip through home stays in the clear middle strip and preserves the winding. Every junction is either straight or wraps a corner. For a turn, the shorter angular sector between the two rays pointing away from the corner passes through the forbidden interior. The available angular interval has length at least $\pi$. Thus the route is locally geodesic in the intrinsic metric. As in [the fixed-peg proof](rope_station.md#holding-a-fixed-set-of-pegs), the universal cover of this planar square complex is CAT(0). There a local geodesic is globally shortest, by [Schwer, Proposition 1.10](https://www.uni-muenster.de/AGKramer/SeminarSS15/CubeCplx-Lecturenotes.pdf#page=4). Counting 18 per lobe plus the bridges proves the run table.

With scale $\sigma$ mm per planar unit the least possible deployed length is

$$
L(w)=\sqrt{H^2+\sigma^2D(w)^2}.
$$

Indeed the planar distance traveled is at least $D(w)$. The triangle inequality applied to successive height and horizontal increments gives the lower bound. Traversing the taut planar path at constant speed per unit height attains it.

**No extra slack during a command.** Each guide by itself lifts to a geodesic, including when used to cancel the previous letter. Distance from the fixed bottom lift to a moving point of that geodesic is convex, hence at most the larger endpoint distance. Use the lifted shortest strand to the moving eyelet at every instant and project back. These strands vary continuously and obey the same payout bound. Thus a command from a legal state succeeds exactly when its proposed endpoint fits. A blocked attempt can retrace its partial motion without changing history. This uses the same convexity principle as [Teshnizi and Shell, Lemma 2](https://arxiv.org/pdf/2102.13212#page=5) for two tethered robots and [Yang, Xiong and Wang](https://arxiv.org/abs/2208.03969) for a tethered workspace.

### A scale for the first trial

Choose $\sigma=2$ mm and $H=120$ mm. The upright excluded squares are 12 mm wide and 28 mm apart center to center. Set the active payout cap to $\sqrt{120^2+526^2}\approx539.51$ mm. Runs 260, 262 and 264 need about 533.67, 537.56 and 541.46 mm respectively. The first attempt at a hardware check should distinguish the latter two taut lengths under the same load. After **b A** the two gauge readings would be about 432.96 and 436.81 mm.

A possible trial uses a smooth bottom feed, a small ring moved above the chamber on a marked transparent lid, and an opaque sleeve for the player. The keeper needs access to lay out and check the cord. Use the first word's commands from a straight strand to prepare Copper, or the second word for Silver. All preparation prefixes fit. An ideal tensioning reel minimizes deployed length within the current class. A frictional spool or cord stranded at a corner can fail this test. The quoted dimensions describe the allowed **centerline** region. A real corner round, cord diameter, guide offset, elastic extension or coil buildup changes the effective region or payout. There is no verified print or physical trial.

## How much memory?

For payout limit $L_{\max}\ge H$ define $R=\sqrt{L_{\max}^2-H^2}/\sigma$. A home word fits exactly if $D(w)\le R$. With finite $R$, the allowed words $K_R$ form a rooted tree. Deleting the last letter always lowers the required run and the remaining three directions add 24, 26 or 28 once each. The empty word has four children, each costing 28. Consequently

$$
F(t)=0\quad(t<0),\qquad
F(t)=1+F(t-24)+F(t-26)+F(t-28)\quad(t\ge0),
\qquad |K_R|=1+4F(R-28).
$$

| $R$ | 28 | 56 | 159 | 263 | 367 |
|---|---:|---:|---:|---:|---:|
| Home settings | 5 | 17 | 1,073 | 85,009 | 6,803,233 |

**All these settings are distinguishable with yes or blocked alone.** Take two different starts $u,v$. For $R\ge28$ the maximum possible word depth is $d=1+\lfloor(R-28)/24\rfloor$, attained by repeating a single letter. Write $h$ for the nonempty reduced word $vu^{-1}$. Choose a letter $c$ that does not cancel the end of $h$. From $u$ follow the tree path to $c^d$, costing at most $2d$ attempts. If the same commands all succeeded from $v$, they would end at $hc^d$ with depth greater than $d$. Hence some reply differs. For $R<28$ there is only the empty start.

This proves the exact deterministic state count for predicting future replies. All states are reachable from empty. A model merging any pair fails on a subsequent experiment. For example 85,009 possibilities require at least 17 bits at the handoff if the decoder has no other record or access. The count grows exponentially with $R$ because every reduced word through depth $\lfloor R/28\rfloor$ fits, while none exceeds $d$. A stack stores the word, and a running total updates the gauge using only the last two letters on a pop.

**Removing the cap changes the answer.** Each finite experiment still uses finite cord, but with arbitrarily available payout every turn succeeds. The yes-or-blocked observer now needs just one state. Add even a single extra test asking whether the cord can go straight with both eyelets fixed. Then infinitely many settings are necessary. Apply $u^{-1}$ and test. Exactly start $u$ clears. An unbounded supply with a fixed slope limit would still bound the run. This infinite version removes both bounds. No finite frame is claimed to hold infinitely many windings of actual thick cord.

## A station that retains history

A hidden winding matters even without a human observer. Let a first device end with a home strand and the next require one. Free adjustment at fixed eyelets is possible exactly when the words agree. The entire space of these adjustments is contractible for each compatible pair of poses. Lift the two strands from the same bottom point, interpolate by heightwise geodesics and project. The payout inequality in the [rope station proof](rope_station.md#holding-a-fixed-set-of-pegs) still holds. Pointwise interpolation to this canonical adjustment contracts every other connecting history with its endpoints fixed.

Thus if $E_g$ and $F_g$ are incoming and outgoing choices of winding $g$, with free marked adjustment and no other shared constraint, matched choices including the adjustment have homotopy type

$$
\coprod_{g\in K_R} E_g\times F_g .
$$

The endpoint maps must be continuous, the submotions marked and the allowed connectors exactly as above. Winding is locally constant under small fixed-end changes, and the canonical connector varies continuously within each component. This is a specific case of [matching station interfaces](../boards/interface_prior.md#what-has-to-match). A single visible home position does not justify a product of the entire choice spaces.

Here winding distinguishes components of the **stored cord states**. Within a component all free adjustments between two fixed poses contract to a canonical one. The [free dial](../universal/universal_interfaces.md) and the [ring with one temporary opening](../tilt/assembly_memory.md) exhibit the complementary phenomenon. Their adjustments can themselves carry winding, even when any final setting can be reached.

If the interface allows paid turns instead, the exact cost to change $g$ to $h$ is the reduced length $|g^{-1}h|$. Undo to the longest common prefix and rebuild. No step needs more payout than the larger endpoint. The combined optimum for attained incoming and outgoing prices $A(g),B(h)$ is therefore

$$
\min_{g,h\in K_R} \left(A(g)+|g^{-1}h|+B(h)\right).
$$

Use infinity for unavailable settings. A two-pass tree calculation avoids all pairs. Initialize each vertex with $B$. In postorder lower each parent by taking the minimum with each child's value plus one. This finds the best destination in its subtree. In preorder lower each child by taking the minimum with its parent's updated value plus one. Every remaining destination is reached through that parent and any duplicated detour adds cost. Add $A$ and minimize. The work after enumerating the states is linear in their count.

## How long can the secret stay hidden?

The first pair belongs to a family with a sharp distinction between diagnosis and diagnosis followed by restoration. For $m\ge1$ let $k=2m$ and use the common prefix $P=b^m A^{m+2}B$. Set

$$
u=P\,aab\,(aB)^m,\qquad v=P\,aba\,(aB)^m,\qquad R=159+104m.
$$

Every letter and its opposite occur equally often, and both words have $4m+6$ letters. Both runs equal $R-1$. The keeper discloses no intermediate information. A refusal counts one attempt and returns the complete mechanism to its previous registered state.

| Observation after an attempt | Identify | Identify and restore, worst case |
|---|---:|---:|
| Yes or blocked | $4m$ | $8m$ |
| Also give the taut run | $2m$ | $4m$ |

**Upper bounds.** Play $(bA)^m$, which strips the common tail. The remaining runs are $X=160+48m$ and $X+2$. A gauge can tell them apart. Repeat $(bA)^m$ to use the stop instead. The first extra b costs 24 for Copper and 26 for Silver. Every later step of this second block costs 28. The proposed final runs are $R-3$ and $R+1$, so precisely Silver blocks on the last step. Undo all successful commands in reverse order with opposite cases to restore.

**Lower bounds.** While any of the original common tail remains, identical successful commands keep the two runs equal. The only possible difference when retracting is on removal of its very first letter, where the predecessor changes. Reaching that difference needs at least $k$ attempts. Refusals cannot help, since they change neither start. This proves the gauge bound.

At the instant the common tail disappears the larger remaining run is $X+2$, leaving $R-X-2=28k-3$ units. Even $k-1$ further commands adding 28 each must all succeed from both states. Binary replies therefore cannot differ before attempt $2k$. This argument covers adaptive play since the histories until then are identical.

At the first differing reply, consider the branch where the distinguishing command succeeded. Any prior common refusals and immediate backtracks could be omitted without changing the two states before the test. The distinguishing command cannot undo the last remaining common success, since that would work on both branches. Thus after deleting detours, that branch has moved at least the proved identification distance in the tree. For a gauge distinction by different runs after two successes, an inverse last step would also return identical earlier readings. Returning the unknown winding requires at least the same distance again. This gives the two sharp restoration bounds. Compare [restoring an unknown dial](../boards/context_models.md) and [charging blocked probes](../observation/active_probe.md).

## Checks and prior work

Run `python -B lab/test_rope_memory.py -v`. The [checker](../../lab/test_rope_memory.py) independently runs a shortest-path search on the home point and eight corners. Each visible segment carries the signed crossings of the two upward cuts. The search tracks its reduced crossing word. It reproduces every shortest home run through 120 units, 161 states. On the same tree four downstream price tables give identical results by two-pass propagation and direct all-pairs comparison. A separate prefix enumeration counts all 85,009 states at 263. Partition refinement checks the binary minimal state count through selected caps up to 159. A paired search for $m=1,2,3$ compares command replies until they differ and then prices both shortest returns. It reproduces the four bounds at each size.

[Moore](https://www.cs.cmu.edu/~cdm/resources/Moore1956-gedanken-experiments.pdf) studies distinguishing machine states by experiments. [Minimum paths in specified homotopy classes](https://www.sciencedirect.com/science/article/pii/0925772194900108), [tethered planning](https://www.sciencedirect.com/science/article/pii/S0925772115000577) and [enumerating admissible tether configurations](https://arxiv.org/abs/2507.11880) are established work. The proposed puzzle combines an exactly weighted winding tree, a finite-payout state count, and a pair of restoring experiments with different costs. No priority claim or physical reliability result is implied.
