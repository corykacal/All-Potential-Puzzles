# Unwinding a play

**Take any machine whose parts move along tracks and whose rules concern one or two parts at a time. Every play can be turned into a shortest play of its kind by exchanging neighbouring steps and cancelling a step against its reverse. Nothing ever has to be put in. One short procedure finds that shortest play, decides whether two plays are of the same kind, and decides whether a closed play can be shrunk to nothing. It reads only the list of steps and the table of rules. A closed play that resists keeps resisting when it is repeated, and it can never be slid into its own reverse.**

All of this is checked in Lean, for any number of parts, any tracks and arbitrary rules, in [Unwind.lean](../../proofs/Unwind.lean). [UnwindBars.lean](../../proofs/UnwindBars.lean) connects it with the earlier files on straight bars.

The same question for [one loose body](one_body_review.md) has no procedure at all. The section on [the border](#where-the-border-runs) says where this changes.

## Try it by hand

Bars A and B each stand at place 0, 1 or 2. One post forbids only that both stand at 2. Write A+1 for "A goes up to 1" and A-0 for "A goes down to 0". Start with both bars at 0 and play

A+1 B+1 A+2 A-1 B+2 A-0 B-1 B-0.

Both bars are back. Can this play be shrunk to nothing, or does it go around the post?

Two steps of different bars may be exchanged when their bars are allowed together at all four combinations of the ends of the two steps. Here the only steps that disturb each other are A between 1 and 2 and B between 1 and 2. Two steps of the same bar are never exchanged.

Put the steps down in a row, from the last to the first. Look along the row from the left. Skip steps that may be exchanged with the new one. If you then meet the reverse of the new step, take it away and drop the new step. Otherwise put the new step at the left end.

| New step | Row afterwards |
| --- | --- |
| B-0 | B-0 |
| B-1 | B-1 B-0 |
| A-0 | A-0 B-1 B-0 |
| B+2 | A-0 B-0 |
| A-1 | A-1 A-0 B-0 |
| A+2 | A-0 B-0 |
| B+1 | A-0 |
| A+1 | nothing |

The step B+2 skips A-0 and meets B-1. The row ends empty, so the play can be shrunk to nothing.

Now move the post, so that it forbids only that both bars stand at 1. Play A+1 A+2 B+1 B+2 A-1 A-0 B-1 B-0. Every step of A now disturbs every step of B. Nothing cancels, and the row ends with all eight steps. This play goes around the post and no play of its kind is shorter.

## The model

A **part** has a track. A track consists of places joined by gaps. A straight bar has the places 0, 1, up to some number. Rings, branches and any other graph are allowed too. A pose is **legal** when each part stands at a place allowed for it and each pair of parts stands at a pair of places allowed for that pair. Apart from this the rules are arbitrary. A **step** moves one part across one gap, from a legal pose to a legal pose. A **play** is a list of steps.

Two plays from the same pose are of the same **kind** when a chain of the following changes leads from one to the other.

* Exchange two neighbouring steps of different parts when all four poses of the square are legal.
* Delete a step that is followed by its reverse, or insert such a pair.

For straight bars these are the deformations that `LoopsKept.lean` and `StepGraphs.lean` use. A closed play returns to its first pose. It **resists** when it is not of the same kind as no play.

Two gaps of different parts are **independent** when the two parts are allowed together at all four combinations of the ends. Otherwise they **disturb** each other. Gaps of one part always disturb each other.

## Why the rest of the pose does not matter

**Locality** (`corner_iff`). *Let a legal play make a step of part i and then a step of part j. The two steps can be exchanged exactly when their gaps are independent.*

The exchanged order passes through one new pose. There i still stands at its old place and j already at its new one. Every pair of parts other than i and j was seen in this position before. A pair without j was seen in the pose before the two steps, and a pair without i in the pose after them. So the new pose is legal exactly when the old place of i is allowed with the new place of j. The other three combinations of the ends have just been visited. $\square$

So an exchange of independent neighbours in a legal play is always legal (`Play.swap`), and so is a cancellation (`Play.cancel`). A list of gaps with directions carries everything.

## The shortest play of a kind

To **put a step in front** of a row, skip the steps that are independent of it. If the next one is its reverse, delete that one and forget the step. Otherwise place the step in front. To **unwind** a play, start with an empty row and put its steps in front, from the last to the first.

**Theorem 1.** *Unwind a legal play.*

1. *The row is a legal play with the same ends. It is reached by exchanges and cancellations alone, so no play on the way is longer than the one before* (`Play.unwind`).
2. *Two plays from one pose are of the same kind exactly when their rows differ by exchanges alone* (`same_kind`).
3. *The row is a shortest play of its kind* (`shortest`), *and the other shortest plays of that kind are found from it by exchanges alone* (`shortest_unique`).
4. *A closed play resists exactly when its row is not empty* (`shrinks_iff`).

**Proof.** Call a row tight when no step can reach its reverse through independent steps. Putting a step in front of a tight row gives a tight row. Three facts are needed, each up to exchanges.

* Exchanges in the row do not change the outcome of putting a step in front.
* Putting $s$ and then its reverse $\bar s$ in front of a tight row changes nothing. If $s$ was placed, then $\bar s$ removes it. If $s$ was cancelled, the row was $\bar s$ followed by a tight row $v$. In $v$ no $s$ can be reached by $\bar s$, since the row was tight. So $\bar s$ is placed in front of $v$ and the row is back.
* Putting two independent steps in front gives the same row in either order, because neither stands in the way of the other.

The first fact handles a change further back in the play, the other two handle a cancellation and an exchange at the front. So every change in the definition of kind alters the final row by exchanges alone. This is part 2, and part 1 follows from locality. The row is never longer than the play. So in a shortest play nothing cancels, and the play is its own row. This gives parts 3 and 4. $\square$

## The quick version and its cost

Keep one stack of marks for every gap of every part. A step puts an up or down mark on the stack of its own gap and a blank mark on the stack of every gap that it disturbs. But if the top of its own stack shows the opposite direction, take one mark off each of these stacks instead.

**Theorem 2** (`stacks_kind`, `same_pile`, `empty_pile`). *Two plays from one pose are of the same kind exactly when they leave the same stacks. A closed play resists exactly when some stack is not empty.*

So the stacks are a normal form without any choice of order. They may be filled from either end of the play. A shortest play can be read back from them, by repeatedly taking a step whose mark is on top of its stack.

Let a play have $L$ steps, and let the machine have $N$ gaps in all.

* Unwinding with the row takes at most $L(L-1)/2$ comparisons (`work_le`).
* Once it is known which gaps disturb each other, the stacks need one look and at most $N$ changes per step, so at most about $LN$ operations in all. For a fixed machine this is linear in the length.
* **The number of parts alone is not enough.** Let two bars have the places $0,\dots,n$. Bar A goes up $n$ times, bar B goes up $n$ times, and A goes down $n$ times. These are $L=3n$ steps with two parts. The play visits none of the $n(n-1)$ pairs $(x,y)$ with $x<n$ and $0<y<n$. If all of them are allowed, the shortest play of this kind has $n$ steps. If just $(x,y)$ is forbidden, it has $n+2(x+1)$ steps. So every procedure that learns the rules by asking about single pairs has to ask about each of them, which is at least $L^2/10$ questions for $n\ge10$. Here $N=2n$, so both bounds above are right up to a constant factor.
* **For straight bars the number of parts is enough once the rules have been prepared.** Between two moments a straight bar visits all places of an interval. For every gap $g$ of a bar $i$, every other bar $j$ and every place $y$ write down the first place of $j$, at or above $y$, that is forbidden with $i$ at one end of $g$. With $P$ places in all this takes about $P^2$ operations, once for the machine. Now a new step of $i$ across $g$ cancels exactly when the last remaining step of $i$ is its reverse and every other bar $j$ passes this test: if $j$ still has steps after that one, let $[y,z]$ be the interval they visit, and the first forbidden place at or above $y$ has to lie above $z$. Indeed these steps cross exactly the gaps of $[y,z]$, and all of them are independent of $g$ exactly when no place of $[y,z]$ is forbidden with an end of $g$. Store for each remaining step the lowest and highest place among the last 1, 2, 4 and so on places. Then the interval is found in about $\log L$ operations. A play of $L$ steps with $n$ bars takes about $Ln\log L$ operations.

## Counting patterns

Here is a way to see that a play resists without unwinding it. Take the play around the post from above. Count the pairs "a step of A between 0 and 1, later a step of B between 0 and 1". Each pair counts $+1$ when both steps go the same way and $-1$ when they go opposite ways. The result is $1-1+1=1$. This number never changes under exchanges and cancellations. Two rounds of the play have count 2, and the play backwards has count $-1$.

In general a **pattern** is a list of gaps in which no gap can reach an equal one through independent gaps. Its count in a play adds up all ways to find the pattern among the steps, up to exchanges of independent gaps, each with the product of its directions.

**Theorem 3** (`counts_kind`). *Two plays from one pose are of the same kind exactly when all their pattern counts agree.*

**Proof.** A way that uses only one step of a cancelling pair has a partner with the opposite sign. A way that uses both would need the same gap twice in a row, which patterns exclude. So cancelling changes no count, and exchanging clearly changes none. For the converse compare one play with the other one backwards. It is enough to show that a closed list of steps with all counts zero unwinds to nothing. Suppose that something is left. Join equal neighbours to runs, up to exchanges. This gives gaps $g_1,\dots,g_k$ with numbers $e_1,\dots,e_k$ of steps counted with direction. None of these is zero, and no gap in the list can reach an equal one. The list $g_1,\dots,g_k$ is itself a pattern. It is as long as the number of runs, so it can only be found by taking one step from each run. Its count is $e_1e_2\cdots e_k\ne0$. $\square$

## Repeating and reversing

Sliding the start of a closed play means to make the first step at the end instead. The first pose moves along with it.

**Theorem 4.** *Let $w$ be a closed play that resists.*

1. *$w$ repeated $n\ge1$ times resists* (`repeat_shrinks`).
2. *$w$ cannot be turned into its own reverse by deforming it and sliding its start. The same holds for $m$ rounds of $w$ and $n$ rounds of the reverse, unless $m=n=0$* (`never_reverses`).
3. *$m$ rounds cannot be turned into $n\ne m$ rounds in this way* (`rounds_fixed`).
4. *If $n\ge1$ rounds of two closed plays from one pose are of the same kind, the two plays are* (`one_root`).

**Proof.** The count of a pattern $t$ in two plays made in a row is the sum, over all ways to split $t$ into a first part $t_1$ and a second part $t_2$, of the count of $t_1$ in the first play times the count of $t_2$ in the second. Choose a shortest nonempty pattern $t$ whose count $c$ in $w$ is not zero. Every shorter nonempty pattern has count zero in $w$, so only the splits with an empty part matter. Hence $n$ rounds have count $nc$ and the reverse has count $-c$. If sliding the start along the steps $v$ turns $w$ into $w'$, then $w$ followed by $v$ is of the kind of $v$ followed by $w'$, and the count of $v$ enters on both sides alike. So $w$ and $w'$ have the same count of $t$. This excludes $nc=0$, $mc=-nc$ and $mc=nc$ in the cases named. Part 4 is the same argument for the shortest pattern on which the two plays differ. $\square$

So no machine of this kind can play the plan with three rooms of [one loose part](../../handoff/universal-research/o_movers/research/one_body.md), where one lap around a room resists and two laps shrink.

**Six steps never resist.** A closed play of straight bars with at most six steps can be shrunk to nothing, and the play around one post shows that eight steps can resist. Each bar that moves uses an even number of steps. With one bar the play cancels. With two bars it runs in a flat grid, and a closed curve of length at most six has no grid point inside. With three bars each uses one gap, and for two-place parts with rules on pairs [LoopsKept.lean](../../proofs/LoopsKept.lean) `no_loops` says that nothing resists.

## Where the border runs

| Machine | Can a closed play be shrunk? |
| --- | --- |
| Parts on tracks, rules on one or two parts | One procedure for all machines and all plays, with the cost above |
| One plate that slides in a plane, two straight bars, rules on pairs | No procedure, already for one fixed machine ([planar part](planar_part.md)) |
| Parts with two places, rules on three parts | No procedure, already for one fixed machine |
| One loose body in a room | No procedure, already for one fixed body and room (`one_body`) |

The last row in full. There are one connected polyhedral body, one connected polyhedral room and finitely many closed polygonal motions of the body in it, such that no algorithm decides, for a list of these motions made one after the other, whether the whole motion can be shrunk to standing still. This follows from `one_body`, since every finite presentation of a group is realized there and some presentation has an unsolvable word problem by Novikov and Boone. One body touches only fixed walls, so its rules concern one part at a time, but this part has six coordinates. The first row needs both of its conditions: one coordinate for each part, and rules on at most two parts.

The third row rests on [Schnider and Weber, Lemma 2.5](https://arxiv.org/abs/2307.03446). Every finite complex is up to homotopy the space of solutions of some list of clauses with three literals, with a square or cube filled exactly when all its corners are solutions. Apply this to a complex whose group has an unsolvable word problem.

In the first row every group of closed plays is a subgroup of one of the groups of letters above. In the last three rows every finitely presented group occurs.

## Reproduce

* `python -B lab/unwind.py` prints the worked example.
* `python -B -m unittest lab.test_unwind` runs the tests. They list all plays up to six or eight steps on 90 small machines, join two plays when one change in the definition of kind leads from one to the other, and use only the legality of full poses. The resulting classes and their least lengths agree with the stacks and with `unwind` on every play. On 25 machines with a hole they do the same for all closed plays up to eight steps with a free start, and no class of resisting plays contains a play together with its reverse. The version with prepared rules is compared with both on long random plays.
* `Unwind.lean` stands alone. `UnwindBars.lean` needs `PairGates.lean`, `StepGraphs.lean` and `Unwind.lean` in front of it, in this order.

## Limits

* Parts move one at a time in whole steps. For continuous and simultaneous motion the [guide limit](guide_limit.md) gives the comparison with such grids.
* Both plays have to start in the same pose. Theorem 4 treats moving the start, but the procedure does not decide whether two given closed plays turn into each other when the start may slide. No quick procedure can do that for all machines. Two plays without steps, at two poses, slide into each other exactly when one pose can be reached from the other (`rest_slides`), and reaching a pose is PSPACE-complete already for bars with three places (`three_position_hardness`).
* On a ring with four gaps the two ways around are different kinds here. A definition that fills every square of legal poses would identify them. For straight bars there is no difference, and `bars_kind` proves that both definitions agree.
* Of the statements about cost only `work_le` is checked in Lean. The counts for the stacks and for prepared rules and the lower bound are the written arguments above.

## Known results used or repeated here

The letters with the relation "independent" generate a group in which only independent letters commute, a right-angled Artin group. The setting of plays adds little to the theory of these groups: locality, which makes every exchange and cancellation of the group legal for the play, and the cost in terms of gaps.

* The word problem in these groups takes linear time for a fixed group, by [Wrathall](https://doi.org/10.1016/S0747-7171(88)80024-5). [Crisp, Godelle and Wiest](https://arxiv.org/abs/0802.1771) describe the stacks and read a normal form from them in Section 2. They also solve the conjugacy problem in linear time. That reduced words are unique up to exchanges is their Lemma 1, which they take from Servatius.
* The [guide limit](guide_limit.md) labels steps in the same way and embeds the group of closed plays in such a group. Earlier [Ghrist and Peterson, Theorem 5.7](https://www2.math.upenn.edu/~ghrist/preprints/statecpx.pdf), did this for the state complexes of their reconfigurable systems. Neither source treats shortest plays or procedures.
* Pattern counts are the coefficients of the map that sends a letter $g$ to $1+X_g$, here with $X_g^2=0$. [Wade, Lemma 4.7 and Corollary 4.8](https://arxiv.org/abs/1109.1722), proves that the map without the last relation is injective on these groups, by the same longest monomial, and attributes the map to Droms. Parts 1 to 3 of Theorem 4 also follow from a two-sided order on these groups. It exists because they are residually torsion-free nilpotent, a theorem of Droms quoted in [When is a TRAAG orderable?](https://arxiv.org/abs/2410.19086).
