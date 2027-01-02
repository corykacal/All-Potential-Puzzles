# Arrows that cannot all be wrong

**For every number $k\ge2$ of bars there is a lock that allows every combination except "all off", with no hidden part, at most four positions per bar, and contacts only between bars at distance one or two.** If every bar may have only three positions and there is no hidden part, such a lock exists exactly for $k\le4$. The words bar, stud, setting and exact are those of [two fit, three never do](two_fit.md#bars-studs-and-exact-machines), which treats $k=3$. How few positions are enough in total is the subject of [a later section](#how-many-positions-are-needed).

## Try four bars

An off bar shows an arrow. R means "someone to my right is on". L means "someone to my left is on". S also points left and has stepped aside.

| Bar | Positions from bottom to top |
|---|---|
| 1 | R, **on** |
| 2 | L, R, **on** |
| 3 | S, L, R, **on** |
| 4 | S, L, **on** |

Only two kinds of pairs collide.

* Neighbors must not point at each other. Bar $i$ at R collides with bar $i+1$ at L.
* Bar $i$ at R collides with bar $i+2$ at S.

Start with only bar 4 on, so bars 1, 2, 3 show R, R, R. Reach the position with only bar 1 on. Then try to switch off the last bar. It stays stuck, because bar 1 has no left arrow and bar 4 has no right arrow. Four correct arrows always point to some bar that is on.

## The arrow chain

Let bar $i$ of $k$ have the off positions S if $i\ge3$, L if $i\ge2$ and R if $i<k$, in this order from the bottom, and one on position at the top. Use the two kinds of studs above.

**Theorem.** The arrow chain is exact for "at least one of $k$ bars is on". It has $4k-4$ positions and $2k-3$ studs.

**Proof.** *All off is impossible.* Bar 1 would be at R. If bars $1,\ldots,i$ are at R and $i<k$, then bar $i+1$ is not at L because of bar $i$, and not at S because of bar $i-1$. So it is at R. Bar $k$ has no position R.

Now fix a setting with at least one bar on, and let $a$ be the first bar that is on. By the same argument bars $1,\ldots,a-1$ are all at R in every legal pose.

*Each setting is connected.* We bring every later off bar to L. While some bar after $a$ is at R, take the first such bar $i$. Bar $i-1$ is on, at L or at S, so bar $i$ can step down to L. When none is left at R, every later bar at S can step up to L. The resulting pose is legal and depends only on the setting.

*Each switch can be made.* Consider an off bar $i$ and the pose just described. If $i<a$, bar $i$ is at R, its top off position. If $i=k$, it is at L, its top off position. If $a<i<k$, first move bar $i+1$ from L to S if it is off, which is legal because bar $i-1$ is not at R. Then bar $i$ can move from L to R, since bar $i+1$ is not at L and bar $i+2$ is not at S. An on position collides with nothing, so the bar can now be switched on. Reversing the step switches it off. The counts are immediate. $\square$

A second family has the same totals and only one long bar. Bar $z$ has $k$ positions and $k-1$ bars have at most three. It is the `comb` of the [constructor](../../lab/pair_gates.py), checked for $k\le10$.

## A hidden bar with two positions is never needed

**Lemma.** Let an exact machine have a hidden bar $h$ with two positions. Remove $h$. For two bars $i,j$ make positions $a,b$ collide whenever $a$ collided with one position of $h$ and $b$ with the other. Forbid a position that collided with both. The new machine is exact for the same rule.

**Proof.** A pose of the other bars extends to $h$ unless one of its positions blocks $h=0$ and one blocks $h=1$. So the new legal poses are exactly the old ones with $h$ forgotten. Readings are unchanged. Connected sets stay connected, and steps of other bars stay steps. $\square$

If a visible bar has just two off positions, keep it off. It becomes a hidden bar with two positions, and the lemma removes it. **From a lock on $k$ bars we get one on $k-1$ bars with the same tracks.**

## Three positions per bar

With three positions per bar, each bar has at most two off positions. Four bars are possible, for example with off positions 0, 1 and the studs

$$(1{:}0,3{:}1),\ (1{:}1,4{:}1),\ (2{:}0,3{:}0),\ (2{:}0,3{:}1),\ (2{:}1,3{:}0),\ (2{:}1,4{:}0),$$

where $(1{:}0,3{:}1)$ means that position 0 of bar 1 collides with position 1 of bar 3.

**Computed.** At most two off positions on each of five bars is impossible, whatever the on parts are.

Hence it is impossible for more than five bars too. A bar with two off positions can be removed by the lemma. A bar with one off position can be held there, and what remains is a lock on the other bars. Repeat until five bars are left.

## How many positions are needed

Count the off positions of all bars together. Let $f(k)$ be the least total for a lock on $k$ bars without hidden parts.

| Bars $k$ | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|
| Least off positions $f(k)$ | 2 | 5 | 8 | 11 | 14 | 16 |

**Computed.** The arrow chain gives $f(k)\le3k-4$. It is best through six bars and not for seven, where a lock with 16 off positions exists. Since every bar needs an on position, the least totals of all positions are 4, 8, 12, 16, 20 and 23. The [checker](../../lab/test_pair_gates.py) excludes smaller totals for three, four and five bars by a complete search and confirms the example for seven. The values for six and seven bars rest on a longer complete search that the checker does not repeat.

## How many studs?

**Theorem.** A lock without hidden bars on $k$ bars has at least as many studs as it has off positions minus $k-1$.

**Proof.** Draw the off positions as points and the studs between them as lines. No choice of one point per bar avoids all lines. For any $k-1$ bars such a choice exists, because the remaining bar may be the only one that is on. We show that the drawing has at most $k-1$ connected pieces, which gives the count.

Call a set of bars crowded if its points lie in fewer pieces than it has bars. By Hall's theorem some set is crowded, since otherwise the bars could use points in different pieces. Take a largest crowded set $B$. If it is not everything, it has a good choice. By Hall's theorem again the bars outside $B$ either have points in different pieces that avoid the pieces of $B$, which completes a good choice for all, or some of them are crowded after removing the pieces of $B$. Adding those to $B$ gives a larger crowded set. Both are impossible, so $B$ consists of all bars. $\square$

The chain has $3k-4$ off positions, which is [the least number for $k\le6$](#how-many-positions-are-needed). So for $k\le6$ it also has the fewest possible studs, $2k-3$. For seven bars the least number of studs is 10 or 11.

## Reproduce

~~~console
python -B lab/pair_gates.py --chain 4
python -B lab/test_pair_gates.py
~~~

The checker tests both families for $k\le6$ from the list of studs alone, and we ran the same test for $k\le10$. It excludes five bars with two off positions each by a complete branching search that needs no solver. A SAT search with a different encoding, in which connectivity is added when it is violated, agrees.

## Evidence and scope

Proved by hand are the arrow chain, the lemma and the stud bound. [Lean has checked the arrow chain](pair_gates_lean.md) for every $k$. The limit of four bars with three positions rests on the finite search for five bars.

Our lemma for two positions is the elimination of one variable from a formula with two literals per clause. For solution sets alone this is [Dechter (1990), Theorem 2](https://cdn.aaai.org/AAAI/1990/AAAI90-084.pdf): two-valued hidden variables never help a network of pair constraints. We add that removing the bar keeps the hidden poses over each setting connected and keeps every single step. Choices avoiding all lines are known as independent transversals. [Graf and Haxell, Theorem 2 and its proof](https://arxiv.org/abs/1811.02687) give a much more general domination statement, which suggested the stud bound. The argument above is self-contained. A short targeted search did not turn up the arrow chain. The model is rigid bars on separate straight tracks with unit steps. Nothing has been built.
