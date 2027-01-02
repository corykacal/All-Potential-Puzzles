# The loop that changes nothing

**Suppose that, with all other switches held fixed, a rule forbids exactly one of the eight settings of some three switches. Then every exact mechanism for it whose parts run on one-dimensional tracks and object only in pairs has an idle loop.** An idle loop is a closed sequence of moves that cannot be shrunk to nothing inside the mechanism, although what the switches show can be shrunk. Longer tracks, more hidden bars and turning cams do not help. For rules on three or four switches this is the only cause. Every other such rule has a machine without idle loops.

For plays in whole steps the theorem is checked in Lean, for parts on tracks of any shape and any number of switches ([IdleLoop.lean](../../proofs/IdleLoop.lean)). [Seven settings always leave a loop](idle_loop_lean.md) gives that proof in words. It uses no geometry.

## Try it

Take the lock of [two fit, three never do](two_fit.md), where bars $x,y,z$ are never all off. Hold $x$ on and walk $(y,z)$ through

$$(0,0),(1,0),(2,0),(2,1),(2,2),(1,2),(0,2),(0,1),(0,0).$$

Switch $y$ goes on, $z$ goes on, $y$ goes off and $z$ goes off. With $x$ on the rule has nothing against $y$ and $z$ being switched at the same moment. The lock does, because the cell $(1,1)$ is blocked, and the walk goes once around it. The theorem says that no cleverer lock can fill this hole without opening another one.

## Shrinking a play

Use the words of [two fit](two_fit.md#bars-studs-and-exact-machines). Let $P$ be the set of legal poses. Fill in a segment, square, cube and so on whenever all its corners are legal, and call the result $|P|$. Two plays with the same ends are deformable into each other in $|P|$ exactly when one can be changed into the other by exchanging two consecutive steps of different bars across a legal square, and by inserting or deleting a step followed by its reverse.

For a rule $A$, build $K_A$ in the same way from the allowed settings. Reading each visible bar, and sliding linearly across its cut, gives a map $r:|P|\to K_A$.

A **Borromean corner** of $A$ consists of three switches and fixed values of all others such that exactly seven of the eight settings of the three are allowed. In $K_A$ three squares then meet at the allowed corner opposite the missing one. Their outer boundary runs once around the other six allowed settings.

## Three regions that meet in pairs

A *region* is the set of legal poses at which each bar lies in a set of positions prescribed for that bar.

**Lemma.** Let three regions of one machine have no common pose. Let a closed play consist of three consecutive parts, the first inside the first region, the second inside the second and the third inside the third. Then the play cannot be shrunk to a point in $|P|$.

**Proof.** At a legal pose take several single steps of different bars such that any two of them span a legal square. Then all of them together span a cube. Every two bars of that cube occupy a pair of positions already seen in one of the squares, and legality is a condition on pairs. So every vertex link of $|P|$ is a flag complex, which means that $|P|$ has nonpositive curvature, and its universal cover $X$ is CAT(0). See [Sakai and Sakuma, Propositions 2.3, 3.1 and 3.3](https://arxiv.org/pdf/2302.10500).

The part of $X$ over a region consists of all cubes whose corners lie over the region. At each of its vertices, steps that stay in the region and together span a cube span a cube of the region. By [Theorem 1.1 of the same paper](https://arxiv.org/pdf/2302.10500) each connected piece of this part is convex in $X$.

If the play could be shrunk, it would lift to a closed path in $X$. Let $W_1,W_2,W_3$ be the pieces that contain the lifts of the three parts. Consecutive ones share the point where one part ends and the next begins, so they meet in pairs. Convex subcomplexes of a CAT(0) cube complex that meet in pairs have a common vertex by the Helly property, see [Hagen, Remark 2.4](https://arxiv.org/pdf/2005.09536). Its image is a legal pose in all three regions, a contradiction. $\square$

**Theorem.** Let an exact pair machine, with any number of hidden bars and with tracks that are intervals, circles or other finite graphs, realize a rule with a Borromean corner. Then it has a closed play whose reading runs once around the six settings. No such play can be shrunk in $|P|$, while its reading can be shrunk in $K_A$.

**Proof.** Exactness provides the play, since every setting is connected and every allowed change is available. Let $c$ be the forbidden corner. Region $j$ consists of the legal poses at which switch $j$ of the three reads as in $c$ and all further switches have their fixed values. A pose in all three regions would read $c$. The six settings differ from $c$ in switch 1, in 1 and 2, in 2, in 2 and 3, in 3, and in 3 and 1. While the play goes from the first to the third of these, switch 3 reads as in $c$. From the third to the fifth it is switch 1, and from there back it is switch 2. The lemma applies. The reading bounds the disk made of the three squares. $\square$

So $r$ loses a loop, and it is never a homotopy equivalence. In particular, the hidden positions over the points of $K_A$ cannot all form contractible sets, by the theorem on contractible maps quoted in [interface prior](../boards/interface_prior.md).

## Every other small rule avoids it

Three switches are enough in the definition, because a larger block of settings with one missing corner contains a block of eight with one missing corner.

**Computed.** Up to reordering and reversing there are 22 rules on three switches, and only the lock has a Borromean corner. Among the 402 classes on four switches 71 have one. For each remaining class the stored machine in the kits of [two fit](two_fit.md#every-rule-on-three-switches) makes $r$ a homotopy equivalence. These machines have tracks $1{+}1,2{+}2,2{+}2$, or four times $2{+}2$, and no hidden bar.

The check is short. Both $|P|$ and $K_A$ collapse to graphs with equally many components and equally many independent loops. By exactness every loop of $K_A$ is the reading of a closed play, so $r$ maps the free fundamental group of each component onto that of its image. Since the numbers of loops agree in total, they agree for each component, and a map from a free group onto a free group of the same finite rank is an isomorphism.

## The Cam Bank without cams

The nine settings of the [Cam Bank](../puzzles/cam_bank.md) have no Borromean corner. Four straight bars are enough, with nine studs and no hidden part. Slider 2 gets positions 0 to 4 and is on at 3 and 4. Sliders 1, 3 and 4 have two positions and meet only slider 2.

~~~
slider 2      0  1  2 | 3  4
1 on          #  .  . | .  .
1 off         .  .  # | .  #
3 on          #  #  . | .  .
3 off         .  .  . | #  .
4 on          .  .  . | .  #
4 off         .  #  # | .  .
~~~

Start with everything at 0. The goal is sliders 1 and 2 on, 3 and 4 off. The shortest play has nine steps and is unique. It is $4,2,1,2,3,2,4,2,3$, with the same six switch changes as the cam version. There are twelve legal poses, and $|P|$ shrinks to a point. A SAT search found no machine with fewer than eleven positions in total.

## Cams, circles and continuous motion

**Theorem.** Let finitely many parts move continuously, each on its own finite graph, with legal poses $X$ described by conditions on one or two parts at a time. Let three regions be given by closed sets of positions for each part, with no legal pose in all three. Then a closed path made of three parts as in the lemma cannot be shrunk in $X$.

**Proof.** Suppose a disk in $X$ fills the path, and let $B$ be its compact image. Follow [the guide theorem](../universal/guide_limit.md#factoring-a-compact-experiment). Subdivide the tracks finely. For every one or two tracks take the closed cells that meet the projection of $B$, and let $C$ be the set of points whose projections all lie in these cells. Then $C$ is a cube complex described by pairs, and it contains the disk. Enlarge each closed set of positions to the union of the cells it meets. Since the path can be shrunk in $C$, the proof of the lemma gives a point of $C$ in all three enlarged regions. As the cells shrink, a limit of such points has all its one-part and two-part projections in those of $B$, so it is legal, and it lies in all three original regions. $\square$

For one shaft of the Cam Bank with three sliders, take for region $j$ the poses where condition $j$ is at most half way to true. The note on the Cam Bank shows that these three regions have no common pose. Its idle turn, possible when all three conditions hold, is therefore not a defect of that design. Any replacement with one-dimensional guides has some idle loop. With straight bars the loop involves at least two of them, since a straight bar alone has none. In the full Cam Bank puzzle the idle turns come from the shafts and not from the rule.

To get rid of the loop, some part needs two degrees of freedom, as the [triangular plate](../universal/triangle_selector.md) has, or three parts must object at once. [One rider per clause](riding_pieces.md#no-idle-loop) is another way.

## Reproduce

~~~console
python -B lab/pair_gates.py --cam-bank
python -B lab/test_pair_gates.py
~~~

The checker decides whether a play can be shrunk by exchanging and cancelling steps as far as possible, which is correct by the normal form in right-angled Artin groups. On the lock it compares the answer with a winding number for 300 random closed plays. It builds a tour around the six settings for every Borromean corner of all stored machines and of several locks with up to five switches, with and without hidden bars, and confirms that none can be shrunk.

## Evidence and scope

The lemma and the first theorem are checked in Lean for plays in whole steps, by an argument about lists of steps. The proofs here, and the theorem on continuous motion, use the cited results on nonpositive curvature. The statement on three and four switches is a finite computation. Not every rule without a Borromean corner has a machine without idle loops. [Two gates on one bridge](../universal/curvature_rule.md) gives a rule on seven switches and the reason. The same reason cannot occur on five or six switches, where the question is open. By [the guide theorem](../universal/guide_limit.md) a further necessary condition is that the fundamental group of $K_A$ embeds in a right-angled Artin group, and we do not know a rule that fails only there. The statement says nothing about the length of the loop or about what a player would notice. A short targeted search found no earlier form of it. Nothing has been built.
