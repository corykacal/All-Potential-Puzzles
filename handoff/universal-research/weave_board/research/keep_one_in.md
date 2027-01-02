# Keep one bar in

The [board that shows its own rules](weave_board.md) has one demand that is not a contact between two bars. Neither side may become empty. **The bars can enforce this themselves if a bar that is out may stand on up to three different places. The complete board then has $2n$ bars with at most four places each and no hidden part. It plays every puzzle, and it has exactly the shape of its puzzle whenever no three states are joined in a triangle.** If there is only one place for out, hidden bars must help. [Two for every three bars](hidden_two_thirds.md) is the exact price, and this note gives a second proof that fewer never work.

## Drive from town 1 to town 3

Three towns lie on one road. You can move between towns 1 and 2 and between towns 2 and 3. Draw these three strips twice, as a left row and a top row, and put one counter on each strip.

~~~
 strip 1      R  N
 strip 2   L  R  N
 strip 3   S  L  N
~~~

A counter at N is in, and everywhere else it is out. One move pushes one counter by one square. There are three rules.

* Strips 1 and 3 are never both in, neither in one row nor across the two rows, because towns 1 and 3 are not joined.
* In each row a counter at R forbids L on the next strip.
* In each row strip 1 at R forbids S on strip 3.

You are in a town when its strip is the only one in, in both rows. Start in town 1 with all other counters at L and drive to town 3. Fourteen moves are enough, and no play is shorter. Two things hold whatever you try. You can never get all three counters of a row out, and you can never skip town 2.

## What a side must do

A setting of a side is the set of its bars that are in. Every nonempty set should be possible. In the words of [two fit, three never do](two_fit.md#bars-studs-and-exact-machines) the side should be *exact* for this rule.

1. Every legal pose has a bar in.
2. For every nonempty set $Y$ of bars the legal poses in which exactly the bars of $Y$ are in form one connected piece.
3. If two nonempty sets differ by one bar, some legal pose allows this single move.

Then from every pose the player can prepare every allowed change while no other bar goes in or out, and nothing else can happen. [Gopalan, Kolaitis, Maneva and Papadimitriou](https://arxiv.org/abs/cs/0609072) call this faithful expressibility in their Definition 3.1.

## Arrows on the bars

Number the bars of a side from left to right. Give each bar the places S, L, R and N, in this order from the outer stop. The first bar has only R and N, the second has no S and the last has no R. R on a bar excludes L on the next bar and S on the next but one. This is the [arrow chain](or_bars.md#the-arrow-chain). It is exact for every $n\ge2$ and has $2n-3$ contacts. [Three places on every bar](or_bars.md#how-many-positions-are-needed) would not do for $n\ge5$. We use two simple facts.

* Before the first bar that is in, every bar stands at R. The first bar has no other place out, and each later one can be neither at L nor at S because of the two bars before it. Since the last bar has no R, this also shows that one bar is always in.
* A bar that is out can stand at L unless the bar before it is at R. Only a bar at R hinders later bars.

## The complete board

Use one chain for the left bars and one for the top bars. Put the posts of the board at the places N, between the two sides and also within each side. The station of a state $v$ consists of the poses in which $v$ is the only bar that is in on both sides.

**Theorem 1.** For every puzzle $G$ this machine of $2n$ bars is exact for the settings of its board. So every walk can be played. A trip between states at distance $d$ needs $4d$ moves that take a bar in or out, and no fewer. If $G$ has no triangle, every station is connected, and every move $uv$ has one connected corridor, which touches exactly the stations of $u$ and $v$. Then the cube complex $|P|$ has the homotopy type of $G$.

*Exactness.* All posts stand at places N. So once it is fixed which bars are in, the legal poses are the pairs of legal poses of the two chains. They form one connected piece, and every change that the posts allow can be prepared. The number $4d$ is Theorem 2 of [the board](weave_board.md).

*Pushing.* Suppose that in a set $Q$ of poses the places open to bar $i$, while the others rest, always form an interval that contains the place $c$. Then $|Q|$ shrinks onto the poses with bar $i$ at $c$. In a filled cube in which other bars move, the places open at all corners still form an interval with $c$. So the straight slide to $c$ stays inside.

*One state.* Let $A_v$ be the poses of one side with only $v$ in. The bars before $v$ stand at R. Push the later bars to L, from left to right. So $A_v$ shrinks to a point.

*One move.* Let $A_{uv}$ with $u<v$ be the poses of one side in which $u$ or $v$ or both are in and no other bar is. The bars before $u$ stand at R, and $u$ stands at R or N. Push $u$ to N, and then the bars between $u$ and $v$ to L. If $v$ is the last bar, push it to N. Otherwise L and N are always open to $v$. An open S can be pushed to L. Only R depends on the later bars. Let $B$ be the set of their positions when $v$ is not at R, and $B_R\subseteq B$ when $v$ is at R. Pushing to L shrinks $B$ to a point. In $B_R$ bar $v+1$ is not at L. It is not at R either, since then all later bars would be at R. So it is at S, and pushing the others to L shrinks $B_R$ to a point. Two copies of $|B|$ at the ends L and N are now joined by $|B_R|$ times the interval from L to N. This is contractible.

*Gluing.* Without triangles the bars that are in, on both sides together, belong to one state or to the two ends of one move. A filled cube has a corner with the most bars in. So it lies in $|A_v|\times|A_v|$ or in $|A_{uv}|\times|A_{uv}|$. Two moves at $v$ share exactly $|A_v|\times|A_v|$. All pieces are contractible, so $|P|$ has the homotopy type of $G$. The corridor of $uv$ is connected by exactness, since seven of the nine pairs of nonempty subsets of $\{u,v\}$ remain and they form a connected strip. ∎

## When three states are joined

Take the three states of a triangle. Keep one of their top bars in and all bars of other states out. Their three left bars can then have every setting except all out. By [the loop that changes nothing](idle_loop.md) every exact machine for such a rule has a closed play that cannot be shrunk, although its settings can. This holds for any number of hidden parts that run on tracks and touch in pairs. So near a triangle no referee keeps the shape of the settings. The complete board of a triangle still plays the puzzle. But it has ranks 1, 2, 1, where the triangle has 1, 1 and the filled triangle has 1. For the exact shape put an extra state on one move of each triangle, or use the [board of $2n+1$ short bars](relay_bars.md), which has no such demand.

## Hosts and helpers

Now each of the $n$ bars has just two places. Then [two teams](hidden_two_thirds.md) of $\lceil2n/3\rceil$ hidden bars in all do the work, with at most six places on each. The proof there that fewer fail counts the ends of tracks. Here is a different one.

**Theorem 2.** Let $n\ge3$ bars with two places and some hidden bars on straight tracks be exact for "at least one of the $n$ bars is in", with contacts between pairs only. Then there are at least $2n/3$ hidden bars.

*Demands of one kind.* Two of the $n$ bars never exclude each other, since a third can be in. A place of a hidden bar may demand that some bars are in and others out. If place $p$ demands that $i$ is out and $q$ demands that it is in, they never occur together. Forbid this pair as a contact, or the place itself if $p=q$. Then drop all demands of the first kind. Let $M_Y$ be the hidden positions that are now legal and demand only bars of $Y$. A position with the set $D$ of demands was legal before when exactly $D$ is in, and $D$ is not empty by 1. So $M_Y$ is the union of the old positions for the nonempty subsets of $Y$. By 2 and 3 it is nonempty and connected for every nonempty $Y$.

*Three groups.* A hidden bar serves a group $g$ of bars if in some position of $M_g$ it stands on a place with a demand. No hidden bar serves three disjoint groups. Otherwise let the middle one of the three places demand bar $e$, and let $Y$ contain all bars but $e$. The outer two places occur in $M_Y$, and a path in $M_Y$ would carry the hidden bar over the middle place.

*Count.* In a position of $M_{\{i\}}$ some hidden bar stands on a place that demands $i$. Call it the host of $i$. A hidden bar hosts at most two. Let $d$ hidden bars host two, $s$ one and $z$ none. Then $n=2d+s$. Let a hidden bar host $i$ and $j$, and let $l$ be a third bar. In a position of $M_{\{l\}}$ the host stands on a place $q$ without a demand, since it serves no third group. This place lies between the two host places. Otherwise a path in $M_Y$, with all bars but $i$ or all but $j$ in $Y$, would have to cross one of them. Follow a path in $M_{\{i,j\}}$ from the host place of $i$ to that of $j$. When the host passes $q$, another hidden bar serves the group $\{i,j\}$. By the rule of three groups this helper does not host two. If it hosts one, it helps one pair only, and if it hosts none, at most two pairs. So $d\le s+2z$. With $k=d+s+z$ hidden bars, $3k-2n=s+3z-d\ge z\ge0$. ∎

## What it costs

| Referee for one side | Extra bars | Places |
|---|---|---|
| Arrows on the bars | none | at most four on each of the $n$ bars |
| [Two teams](hidden_two_thirds.md) that press on each other | $\lceil2n/3\rceil$ | two on each bar, at most six on a hidden one |
| One hidden selector with a place for each bar | fails for $n\ge3$ | from place 1 to place 3 it needs bar 2 |
| [Short bars that take turns](relay_bars.md) | one latch for both sides | at most five on a bar, no demand is left |

## Reproduce

~~~sh
python -B lab/test_keep_one_in.py
~~~

It plays the three towns from rules written out by hand and the chain for two to seven bars. It cuts the complete board into stations and corridors for all labelled triangle-free graphs with two to four states and four with five, and compares ranks over the field with two elements. It counts the moves in and out for all kinds of graphs with three and four states. Two teams of hidden bars are tested with separate code for three to eleven bars. For three bars one hidden bar with at most five places is never enough.

## Scope

The theorems are about rigid bars on straight tracks that move one at a time. Two bars that touch must not slide in parallel, since a contact would then see only the difference of their shifts. Three directions in turn are enough for a chain, and posts within a side may need more. We give no layout. Theorem 2 uses the order of places on a track. One hidden disc with three angles keeps one of three bars in, since any two angles are neighbours. Nothing has been printed or played. We did not find the complete board or the count of hidden bars in a targeted search, and we claim no priority.
