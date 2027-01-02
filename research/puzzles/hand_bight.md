# One Bight

**Straighten four interlaced cords. You may add a single back-and-forth bend, once.** In the sixteen-crossing challenge, straightening takes 22 plays. Put a hundred times as many turns into each twist and that one bend is still enough.

The starting braids and their obstruction to simplification are due to [Alexei Vernitski](https://arxiv.org/pdf/2611.27472#page=4). His [question 3](https://arxiv.org/pdf/2611.27472#page=29) asks, in particular, whether the extra crossings required for $W_k$ grow. **For this family exactly two extra crossings suffice, counting even the cumulative number inserted.** The same solution simultaneously minimizes each of four move counts, even against competitors allowed unlimited insertions. This is a proposed answer for the specified family and rules. It does not bound all hard braids.

## The loom

Use four differently colored shoelaces or ribbons. Clip them side by side to the top of a board. Work downwards, leaving slack and giving each crossing a separate row. Clip the ends to the bottom. Keep all cords descending from top to bottom. A strip of paper beside the board can track the order of the crossings.

~~~text
Positions     1   2   3   4
Lane            a   b   c

Start        BB  aC  bb  cA  bb  aC  BB  cA
Finish       four straight cords in the original order
~~~

Each letter exchanges two neighbors in the indicated **positions**. Lowercase passes the left cord over the right, uppercase passes it under. Read the start from left to right. The two middle cords twist, the outer two enter over them to twist together, then each twist is undone in the same order. Both ends already match.

A play changes consecutive crossing rows. Each costs one.

1. **Pull** out a crossing and its immediate opposite, like bB.
2. **Add** such a pair anywhere, in either order. This small doubled bend is the bight.
3. **Swap** two independent crossings in lanes a and c, in either order.
4. **Slide** a crossing past a third cord that passes over both strands or under both. The three crossings reverse order, keeping the same overstrand for each pair.

For a slide, the lanes must read $iji$ with $i,j$ adjacent. Replace them by $jij$, putting the original cases in reverse order. For example Cbc becomes bcB. Alternating cases like aBa and AbA are forbidden. They describe a cycle of overpasses with no strand free to slide across both others.

**Challenge.** Find where to spend the one addition. May you spend it in the middle of a twist? To reset, reverse the plays or re-lay the cords.

### Solution

Insert cC between the two lowercase b crossings of the first outer twist. This is position 6 counting from one. The following positions always refer to the current row list. A position names the first row of a change, or the row before which to insert.

~~~text
Add 6 cC    Slide 4    Slide 6    Pull 8
Slide 7     Swap 6     Swap 5     Slide 3    Pull 2
Slide 6     Swap 5     Swap 4     Slide 2    Pull 1
Pull 6      Slide 4    Slide 3    Pull 2
Pull 4      Pull 3     Pull 2     Pull 1
~~~

After the first line the diagram reads **BBabccBAbbaCBBcA**. The outer twist has moved out of the middle lane. After the next two lines only **abccBAaCBBcA** remains. The old and new forms of the outer twist now undo one another.

There is plenty of room to improvise. An exhaustive count finds **29,417,495,708** shortest scripts for this start. A script specifies the type and position of each play, including the gap and signed first letter at insertion. Independent changes made in a different order count separately.

## Exact cost

Write $A=a^{-1},B=b^{-1},C=c^{-1}$ and take nonzero signed $p,q$ with $P=|p|\ge2$ and $Q=|q|\ge2$. Use

$$
Y=aC b^q cA,\qquad D=b^{-p}Y b^pY^{-1}.
$$

Allow the game moves with arbitrarily many additions. Each power expands into separate crossings.

| Resource | Minimum |
|---|---:|
| Pairs added over the whole solution | $1$ |
| Peak crossings above the initial $2P+2Q+8$ | $2$ |
| Pulls | $P+Q+5$ |
| Swaps | $PQ$ |
| Slides | $2(P+Q)$ |
| Total plays | $PQ+3(P+Q)+6$ |

The counts apply also after exchanging lanes a and c throughout, inverting all letter signs throughout, or both. In particular they include Vernitski's printed $W_k$, whose two-letter blocks are Ca and Ac, with $p=q=2k$. For that order use the lane exchange and sign inversion starting from $-p,-q$. The same one-pair and peak bounds hold for arbitrary separate reorders of the four two-letter blocks by commuting them first. Such preliminary swaps need not be free, so the sharp total above is stated for the displayed orders and their global symmetries.

### One addition serves both twists

[Vernitski's Lemma 5](https://arxiv.org/pdf/2611.27472#page=4) and [Theorem 17](https://arxiv.org/pdf/2611.27472#page=13) move an inner crossing through the outer twist by a long power replacement, elementary plays, and the reverse power replacement. Keep the intermediate form for the whole job. Crucially the last inverse twist can undo it directly.

1. Put $t=\operatorname{sign}(q)$. In $Y$ add $cC$ just after the first $b^t$. Slide $C b^t c$ to $b c^t B$. For each remaining $b^t$ slide $B C b^t$ to $c^t B C$. Pull the final $Cc$. This converts $Y$ to $Z=a b c^q B A$ using one addition, $Q$ slides and one pull.
2. Put $s=\operatorname{sign}(p)$. In $Z b^s$ slide $B A b^s$ to $a^s B A$, swap the $a^s$ left over the $Q$ letters of $c^q$, then slide $a b a^s$ to $b^s a b$. This gives $b^s Z$. Pull the newly adjacent $b^{-s} b^s$. Repeat $P$ times. The result is $Z Y^{-1}$.
3. Pull $Aa$ in the center. The word becomes $a b c^q B C b^{-q} c A$. Repeatedly slide $c^t B C$ to $B C b^t$. Pull $bB$, cancel the opposed powers, then pull $Cc$ and $aA$.

The first slide has opposite outside signs. Each later slide has two consecutive equal signs. Thus all slides work for either twist direction. No step replaces a long power in one play. The schedule never adds crossings again.

### Why no move count can improve

**One addition is forced.** As in [Vernitski's Theorem 6](https://arxiv.org/pdf/2611.27472#page=5), the middle runs have length at least two. The two-letter separators contain distinct distant lanes. No pull or slide is possible, even cyclically, and swaps only reverse a separator. Thus the first length change must add a pair. Each addition entails one extra pull over half the original length.

**Follow the crossings through the solution.** Label the four cords by their top positions, retained throughout. Each crossing carries the unordered pair of cord labels involved. At a slide the three events reverse order and keep their labels and signs. At a swap the two events do the same. Draw a track following each event over time, and join the two ends created at an addition or removed at a pull by a little arc. There is room to draw a swap as a transverse intersection of two tracks and a slide as a triple intersection. No other intersections are necessary.

This is the track construction from [Vernitski, Section 3](https://arxiv.org/pdf/2611.27472#page=6), where the diagram for $W_1$ already shows the two-by-two grid inside eight hexagons. For related intersection lower bounds on reduced permutation words see [Autord and Dehornoy](https://dehornoy.lmno.cnrs.fr/Papers/Dhx.pdf#page=1). Here additions and pulls can create extra arcs and closed curves. We bound every successful history.

The initial word sits on the boundary of this drawing. The final word is empty. Every initial event therefore belongs to an arc ending at another initial event of the same pair. Their signs are opposite. In following an arc from one initial end to the other the direction of time reverses an odd number of times, precisely at additions and pulls, each of which reverses the sign.

Focus on just the pairs $I=\{2,3\}$ and $O=\{1,4\}$. The only events with those labels are the four runs in the middle lane. They appear in order $I^P O^Q I^P O^Q$, with opposite signs on opposite runs. Odd exponents can exchange the cords *within* a pair but leave this description intact. The separators cross one cord from each pair.

* Every one of the $P$ inner arcs has alternating boundary ends with every one of the $Q$ outer arcs. Thus each such pair of arcs must intersect. Their four labels are distinct, so a three-cord slide cannot supply the intersection. At least $PQ$ swaps are necessary.
* Each of these $P+Q$ arcs starts and ends in lane b. To participate in a swap it has to reach lane a or c. Only a slide changes the lane of an event along its track, including when passing a pull or addition backwards. Thus each arc needs at least two slides. No slide can serve two of these arcs, because it uses three different cord pairs among just three cords. This gives at least $2(P+Q)$ slides.

Together these bounds prove simultaneous optimality. They survive free cyclic changes of the starting row and reversed inversion as in the source. Push every reversed inversion to the end by symmetry of the rules. For cyclic changes, draw successive rows of the history around a cylinder, moving the cut as necessary, and cap the empty end. The result is a disk with the original cyclic boundary. Labels transport across the cut because the initial braid and every intermediate one have identity permutation. The same alternating-end proof applies.

### When each cord becomes a band

Replace each of the four strands by $m$ parallel strands with no internal twists, replacing each crossing by its full $m$-by-$m$ exchange. In any elementary solution, keep only one chosen strand per band. An operation with any participating strand discarded disappears after projection. For instance a triangle with two strands retained projects to the very same single crossing before and after. Every remaining operation is a legal elementary operation on four strands.

There are $m^4$ such choices, each recovering the original input diagram before solving. An addition is retained in at most $m^2$ choices, a slide in at most $m$ and a swap in at most one. Thus any elementary solution needs at least

$$
m^2\text{ additions},\qquad 2(P+Q)m^3\text{ slides},\qquad PQm^4\text{ swaps}.
$$

This projection bounds cumulative counts. It does not show that all these additions must coexist, and wider local replacements may project to non-elementary moves. The [band analysis](../words/band_loops.md) studies that distinction.

## What the price measures

The challenge uses **one fixed viewpoint**, and moves are scored on successive diagrams. A crossing belongs to a particular pair of cords. Two independent events exchanging vertical order cost one even if a different physical viewpoint would hide the change. Since every resource minimum is attained together, arbitrary nonnegative prices per operation type give the corresponding weighted sum. For a version with free swaps, the same schedule minimizes the remaining total, $3(P+Q)+6$.

The [six-body](../universal/ray_hardware.md) and [four-body](../universal/four_bodies.md) constructions retain a two-complex inside a physical configuration space. The braid presentation gives such a complex after triangulation. Each word here is a contractible based motion in that model. The [loose path theorem](../universal/loose_path.md) alone does not equate our insertion price with clearance, time, arc length or peak travel of a continuous contraction. Our price counts changes to a discrete diagram, unlike the [single thread around fixed punctures](hand_thread.md) or [triangle edits of an edge loop](loop_game.md). See also [what can be done without any increase at all](../words/braid_window.md).

The tabletop version assumes flexible cords, slack and compliance with the local moves. Big simultaneous hand motions could perform a forbidden long replacement. No material trial, kit, enforced constraint or drop test is claimed. The proof concerns the stated rules. The proposed resolution of the $W_k$ part of question 3 has not been peer reviewed and historical priority has not been established.

## Reproduce

~~~text
python -B lab/hand_bight.py
python -B lab/hand_bight.py 4 4 --printed
python -B -m unittest lab.test_hand_bight
~~~

The [constructor](../../lab/hand_bight.py) prints each play and the resulting diagram. The [checks](../../lab/test_hand_bight.py) build a separate move table from the overstrand order on actual colored cords, verify every two- and three-letter case, and exhaust four examples without additions. All four get stuck at the 16 separator choices. The checker replays all 784 combinations of signed exponents of magnitudes 2 through 8, two lifts and two global block orders, plus $W_{20}$. It verifies the final state, peak and all move counts. The lower bounds use the track proof above.

For the 16-crossing challenge a separate breadth-first search on the word and a flag recording whether the bight has been spent finds distance 22. For each state it sums the counts on all incoming operations from the preceding distance layer. This counts the scripts quoted above. Extra additions cannot tie this distance by the independent move bounds.
