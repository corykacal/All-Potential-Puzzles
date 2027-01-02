# Seven settings always leave a loop

**Three switches show seven of their eight settings and never the eighth. The machine may have any number of hidden parts, on tracks of any shape, but every rule concerns one part or two. Then the machine has a closed play that cannot be shrunk to waiting, although every closed walk through the seven settings can. Lean has checked this for all such machines, also for rules on more switches when the others are held fixed. The proof uses no geometry. It cuts one closed play into three pieces and follows single steps.**

This is the theorem of [the loop that changes nothing](idle_loop.md) for plays in whole steps. There it rests on cited results about spaces of nonpositive curvature. The files are [IdleLoop.lean](../../proofs/IdleLoop.lean) and, in the words of the earlier files on straight bars, [IdleLoopBars.lean](../../proofs/IdleLoopBars.lean).

## Try it by hand

Take three bars. Bar $x$ has the places 0 and 1. Bars $y$ and $z$ have the places 0, 1 and 2. A bar is on at its top place. There are two rules. While $x$ is at 0, neither $y$ nor $z$ may be at 0. And $y$ and $z$ are never both at 1. So at least one bar is always on.

Start with $x$ at 1 and the others at 0. Write $y2$ for "$y$ goes to 2" and play

$$y1\quad y2\quad z1\quad x0\quad z2\quad y1\quad x1\quad y0\quad z1\quad z0.$$

The bars that are on are $x$, then $xy$, $y$, $yz$, $z$, $xz$ and $x$ again. Now try to shrink the play. Two neighbouring steps of different bars may be exchanged when the two bars are allowed together at all four combinations of the ends of these steps. A step next to its reverse may be deleted. The step $x0$ can pass $z2$ and $y1$. It meets $x1$, and both disappear. Nothing else can be done, because every step of $y$ and every step of $z$ have an end at 1. Eight steps remain. They go once around the forbidden cell where $y$ and $z$ are both at 1.

On paper the same walk of settings can be shrunk, through the setting with all three on.

## The model

Parts, tracks, rules, plays and their kinds are as in [unwinding a play](../universal/unwind.md). A track is any graph of places and gaps. The rules are arbitrary conditions on single parts and on pairs of parts. Two steps of different parts are **independent** when the two parts are allowed together at all four combinations of the ends. A closed play can be **shrunk to waiting** when exchanges across legal squares and inserting or deleting a step with its reverse turn it into no play at all.

A **switch** belongs to a part and is on or off according to the place of that part. Two switches may share a part. A machine is **exact** for a set of allowed settings when

1. every legal pose shows an allowed setting, and every allowed setting is shown,
2. any two poses that show the same setting are joined by a play that never changes it,
3. every change of one switch between two allowed settings can be made from some pose.

**Theorem 1** (`idle_loop`). *Let a machine be exact for a rule on any number of switches. With all other switches held fixed, let the rule forbid exactly one of the eight settings of three switches, the setting $c$. Then some closed play shows, one after the other, the six settings that differ from $c$ in one or two of the three switches. It cannot be shrunk to waiting. The walk through these six settings can.*

More is checked.

* No closed play that shows these six settings in this order can be shrunk, and this needs only that $c$ is never shown (`tour_resists`).
* Any number of rounds of the play cannot be shrunk either, even when the start may slide along the play (`idle_loop_lasts`).
* With exactly three switches and any forbidden setting $c$, every closed walk through the seven other settings can be shrunk (`seven_shrink`, `three_switches`). So the switches by themselves have no loop at all.

## Proof of Theorem 1

Write $\bar w$ for the play $w$ backwards. Call a play **tight** when no step can reach its reverse through independent steps. By [Theorem 1 of unwinding](../universal/unwind.md#the-shortest-play-of-a-kind) exchanges and cancellations turn every play into a tight one, and two tight plays of one kind differ by exchanges alone.

**Two plays in a row** (`meet`). *Let $u$ and $v$ be tight and let $v$ start where $u$ ends. Up to exchanges $u$ is $a$ and then $c$, $v$ is $\bar c$ and then $b$, and $a$ followed by $b$ is tight.*

Go through $u$ from its last step to its first. Suppose that the rest of $u$ is already $ac$, that $v$ is $\bar cb$ and that $ab$ is tight. Let $s$ be the next step. If $s$ cannot reach $\bar s$ in $ab$, put $s$ in front of $a$. Otherwise $\bar s$ is not reached inside $a$, because $u$ is tight. So $s$ is independent of all steps of $a$, and $\bar s$ can be brought to the front of $b$, say $b=\bar sb'$. Now $u$ is $a$ and then $sc$, and $v$ is the reverse of $sc$ and then $b'$. Since $ab$ is $\bar sab'$ up to exchanges, $ab'$ is tight. $\square$

**Three regions** (`three_regions`). *A region prescribes for each part a set of places. Let a closed play consist of three pieces $u,v,w$, each inside its own region. If it can be shrunk to waiting, then some legal pose lies in all three regions.*

Exchanges and cancellations never bring a part to a place that it did not visit before. So the pieces can be made tight without leaving their regions. Take $a,b,c$ for $u$ and $v$ as above, and let $m$ be the pose after $a$. The play $ac$ stays in the first region, so $m$ lies there. The play $\bar cb$ starts at the end of $u$ and passes through $m$ after $\bar c$, so $m$ lies in the second region. If the whole play can be shrunk, $ab$ is of the same kind as $\bar w$. Both are tight, so they differ by exchanges, and $ab$ stays in the third region. So $m$ lies there as well. $\square$

**The tour.** Call the three switches $x,y,z$. The six settings differ from $c$ in $x$, in $x,y$, in $y$, in $y,z$, in $z$, in $z,x$, and then in $x$ again. Exactness gives a closed play that shows them: from every pose a hidden play leads to a pose where the next change can be made. From the first to the third setting $z$ is as in $c$. From the third to the fifth $x$ is as in $c$, and from there back to the first $y$ is. All switches other than $x,y,z$ are as in $c$ all the time. These are three regions, because each switch depends on the place of one part. A pose in all three regions would show $c$. So the play cannot be shrunk. $\square$

## Three steps and a cube

Here is a fact about single steps with the same proof.

**Theorem 2** (`interlaced`). *Let a closed play make three steps $x,y,z$ in this order and later undo them in the same order. Let it cross the gaps of these steps at no other moment. If the play can be shrunk to waiting, then there is a legal pose from which the three steps can be made in every order.*

The condition on the gaps cannot be dropped (`once_needed`). Take three parts that are up or down, and let at most one of them be up. Part 1 goes up and down, then part 2, then part 3, and then all of this again. The play can be shrunk. The first way up and the second way down of each part form three pairs, and each two of these pairs interlace. But no pose allows two parts to be up.

**Proof.** Between $x$ and its reverse everything unwinds to steps independent of $x$ (`strip`). The piece between $x$ and $y$ is, up to exchanges and cancellations, a play of steps independent of $x$ and then a play of steps independent of $y$ (`turning`). Both follow from the statement on two plays in a row, and $y$ is one of the steps that remain between $x$ and its reverse, so $x$ and $y$ are independent. The same holds for $y,z$ and for $z,x$. Let $A$, $B$ and $C$ be the poses at the turns between $x$ and $y$, between $y$ and $z$, and between $z$ and the reverse of $x$. They are joined by a closed play with three pieces. It goes from $C$ to $A$ next to $x$, from $A$ to $B$ next to $y$ and from $B$ to $C$ next to $z$, and it can be shrunk like the play from which it was made. Here "next to $x$" is a region: the part of $x$ stands at an end of its gap, and every other part stands at a place that is allowed with both ends. By the statement on three regions some legal pose is next to $x$, $y$ and $z$. The three steps are pairwise independent, so from this pose each of the three parts can be brought to either end of its gap, whatever the other two do. $\square$

## What follows for bars

Every exact machine of straight bars for "at least one switch is on" with three or more switches has an idle loop, however many hidden bars it has and however long they are (`some_idle`). The lock of three bars above is one example (`lock_idle`), and so are all the relays of [PairGates.lean](../../proofs/PairGates.lean) (`relay_idle`). Only a rule on three parts at once or a part with two coordinates can avoid the loop.

## Reproduce

`IdleLoop.lean` needs `Unwind.lean` in front of it. `IdleLoopBars.lean` needs `PairGates.lean`, `StepGraphs.lean`, `Unwind.lean`, `UnwindBars.lean` and `IdleLoop.lean` in front of it, in this order. They check with Lean 4.12 in about 12 seconds and one minute. No statement rests on an unproved assumption. The same tours are tested on stored machines by `python -B lab/test_pair_gates.py`.

## Limits

* One part moves at a time by one gap. For parts that move continuously on graphs the theorem is proved on paper in [the last part of the earlier note](idle_loop.md#cams-circles-and-continuous-motion).
* Seven of eight settings are one cause of an idle loop. The theorem does not say which other rules force one.
* Nothing is said about the length of the loop or about what a player would notice.

## Known results used or repeated here

* The steps of a play are letters of a right-angled Artin group. In such groups the part $c$ is the greatest common divisor of $\bar u$ and $v$. [Esyp, Kazachkov and Remeslennikov](https://arxiv.org/abs/math/0512401) show in Section 3.3 that it exists for any two elements and describe it as the letters that cancel in the product.
* The statement on three regions is a form of the Helly property of convex subcomplexes: if finitely many of them meet in pairs, all of them have a common vertex. Theorem 2 corresponds to the fact that hyperplanes which cross in pairs all cross in one cube. Both are in [Hagen, Remark 2.4](https://arxiv.org/pdf/2005.09536), for cube complexes of nonpositive curvature without loops. The proof above replaces them by an argument about lists of steps.
* A short search found no earlier version for machines with switches.
