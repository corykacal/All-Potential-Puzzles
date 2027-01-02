# Many hands

**Let several parts of a puzzle move at the same time. If every rule concerns one or two parts, then among all plays of one kind a single play has both the fewest steps and the fewest rounds. Unwind any play of the kind and then make every step as early as possible. The number of rounds is the greatest number of steps of which each has to wait for the one before. Extra steps never save a round inside a kind, whatever the number of hands. Between different kinds they can. The smallest machine where this happens for two hands has two bars with 3 and 6 places. Where contacts block only corners there is nothing to choose: make every helpful step at once.**

The statements about one kind and about corners with unlimited hands are checked in Lean in [ManyHands.lean](../../proofs/ManyHands.lean), which follows [Unwind.lean](../../proofs/Unwind.lean). The smallest machine rests on a complete search. The other statements have written proofs below.

## Try it by hand

Draw a short track with the places 0, 1, 2 and a long track with the places 0 to 5. Put a coin on each, both at 0. Two pairs of places are blocked:

* short coin at 1 while the long coin is at 3,
* short coin at 0 while the long coin is at 5.

Bring the short coin to 1 and the long coin to 5.

Alone you need six steps. The long coin goes to 4, the short coin to 1, the long coin to 5. No two of these steps can be made at once. With two hands you can finish in five rounds, but only with eight steps.

| Round | Short coin | Long coin |
| --- | --- | --- |
| 1 | 0 to 1 | 0 to 1 |
| 2 | 1 to 2 | 1 to 2 |
| 3 | rests | 2 to 3 |
| 4 | rests | 3 to 4 |
| 5 | 2 to 1 | 4 to 5 |

## Definitions

The machine is the one of [Unwinding a play](../universal/unwind.md). Each part has a track of places joined by gaps, and arbitrary rules say where one part may be and which pairs of places two parts may hold together. A letter names a part, a gap of its track and a direction. Two letters **disturb** each other unless they belong to different parts that are allowed together at all four combinations of the ends. Two plays are of the same **kind** when they differ by exchanges of neighboring steps that do not disturb each other and by steps that are undone at once.

A **round** moves some parts by one step each, where every two of these steps can be made in either order from the present pose. With $h$ hands a round has at most $h$ steps. A **chain** in a play is a list of its steps, in the order of the play, of which each disturbs the next.

## One kind of play

**Theorem 1 (Lean).** *Let $w$ be a legal play from $p$ to $q$.*

1. *(`round_iff`, `round_any_order`) A list of steps from $p$ is a round exactly when it is a legal play and no two of its letters disturb each other. The steps of a round can be made in every order, and all poses in between are legal.*
2. *(`quickest`) Unwind $w$ and put each step into the earliest round that it can reach by exchanges. The result `quick M w` is legal, leads from $p$ to $q$ and is of the kind of $w$. No play of this kind has fewer steps, and no play of this kind in rounds has fewer rounds.*
3. *(`greedy_rule`) Each round of this play makes exactly those steps of the rest of the shortest play that can be brought to its front by exchanges.*
4. *(`rounds_are_chains`) The number of rounds is the length of the longest chain in any shortest play of the kind.*
5. *(`extra_steps_never_help`) Every play in rounds can be turned into a shortest play of its kind by leaving out steps. The number of rounds stays and no round gets larger.*
6. *(`with_hands`) With $h\ge1$ hands the kind needs at most $(n+(h-1)D)/h$ rounds, where $n$ is its least number of steps and $D$ its least number of rounds with unlimited hands. A play with the fewest steps achieves this.*

The Lean statements of parts 2, 5 and 6, where `Crew M p R q` says that the list `R` of rounds is a legal play from `p` to `q`, `R.join` is its list of steps, `M.Deform p` means "of the same kind" and `Thin S R` says that `S` comes from `R` by leaving out steps inside the rounds:

```
theorem quickest (h : M.Play p w q) :
    Crew M p (quick M w) q ∧ M.Deform p w (quick M w).join ∧
      (∀ v, M.Deform p w v → (quick M w).join.length ≤ v.length) ∧
      ∀ S t, Crew M p S t → M.Deform p w S.join → (quick M w).length ≤ S.length

theorem extra_steps_never_help (h : Crew M p R q) :
    ∃ S, Crew M p S q ∧ Thin S R ∧ M.Deform p R.join S.join ∧
      ∀ v, M.Deform p R.join v → S.join.length ≤ v.length

theorem with_hands (k : M.Play p w q) (h : Nat) :
    ∃ S, Crew M p S q ∧ S.join = (quick M w).join ∧ (∀ s, s ∈ S → s.length ≤ h + 1) ∧
      (h + 1) * S.length ≤ (quick M w).join.length + h * (quick M w).length
```

**Proof.** Part 1 is locality (`corner_iff` in `Unwind.lean`): whether two steps can be exchanged depends on their letters alone. Any order of a round is then reached by legal exchanges.

Exchanges keep every chain, because two neighbors of a chain disturb each other and are never exchanged. A round contains at most one step of a chain. So a play needs at least as many rounds as its longest chain.

When unwinding cancels a step against its reverse, both are left out and the others stay. So the unwound play is, up to exchanges, what remains of the play after leaving out steps. This is part 5. It also shows that a longest chain of the unwound play occurs in every play of the kind.

In the play built in part 2 each step of a later round is disturbed by a step of the round before, since otherwise it would have gone into an earlier round. Starting from a step of the last round and going back we find a chain with one step in each round. This gives parts 2 and 4. For part 3 take a step of the rest that is not in the next round. It sits in some later round, a step of the round before that one disturbs it, and so it cannot come to the front.

For part 6 cut a round with $k$ steps into $\lceil k/h\rceil\le(k+h-1)/h$ rounds and add up. $\square$

The bound in part 6 is slightly better than $n/h+D$. It is attained for all $h$, $D$ and $m\ge0$: take $D$ groups of $mh+1$ bars with two places, where no bar may go up before all bars of the group before are up. Each group takes $m+1$ rounds of its own. Here $n=D(mh+1)$, and the bound is $D(m+1)$.

**Any busy play is good enough.** Play the steps of a shortest play in any order, but never let a hand rest while another step of it could join the round. Then the bound of part 6 holds as well. Indeed in a round with fewer than $h$ steps every step that can come first is made, so the longest chain of the rest gets shorter. There are $N\le D$ such rounds, each with at least one step, and the full ones number at most $(n-N)/h$. Since no play of this kind beats $D$ or $n/h$, a busy play takes at most $2-1/h$ times the best number of rounds. For two people this is at most half as long again. This is Graham's argument for [machines in a workshop](https://ia801900.us.archive.org/27/items/bstj45-9-1563/bstj45-9-1563_text.pdf).

## No order is best for every number of hands

Write a play as one list of steps and cut it from the left into rounds, taking steps into the current round as long as it has room and nothing disturbs. Part 2 gives one list that is best for one hand and for unlimited hands. In between this fails.

**Theorem 2.** *There is a machine of 12 two-place bars, each moved once, in which no list of steps is best both for two and for three hands.*

**Proof.** Name the steps $a,b,c,d$, then $u,v,m_1,m_2,m_3$, then $w,t_1,t_2$. Let $u$ and $v$ wait for $a$ and $b$, each $m_i$ for $a,b,c,d$, let $w$ wait for everything before it except $v$, and let $t_1,t_2$ wait for the first nine.

Two hands need six rounds: $ab,\ cd,\ m_1m_2,\ m_3u,\ vw,\ t_1t_2$. Every play with six rounds has two steps in each. Nine steps come before $t_1$ and $t_2$, so these two form round 6, and $w$ comes in the first five rounds. Eight steps come before $w$, so $w$ is in round 5 together with the one step left, which is $v$. So $v$ is the ninth or tenth step.

Three hands need four rounds: $abc,\ duv,\ m_1m_2m_3,\ wt_1t_2$. Every play with four rounds has three steps in each. Round 1 consists of three of $a,b,c,d$. Then only the fourth of them and $u,v$ can follow, so they form round 2, and $v$ is the fifth or sixth step at the latest. $\square$

Instead of a fixed order one can use a list of priorities: each round takes the first $h$ steps of the list that can be made now. For two and three hands the list $a,b,c,d,m_1,m_2,m_3,u,v,w,t_1,t_2$ serves both in this example. For three and four hands lists fail too.

**Theorem 3.** *There is a machine of 12 two-place bars, each moved once, in which no list of priorities is best both for three and for four hands.*

**Proof.** Let $a,b,c,d,e$ wait for nothing, $P$ for $a,b,c$, three steps $Q$ for $a,b,d,e$, and three steps $R$ for all of $a,\dots,e$. Three hands need four rounds, $abc,\ deP$ and then the other six. All rounds are full, so round 1 has three of the five first steps, and round 2 contains at least one further step. Only $P$ can be made that early, so round 1 is $abc$. Four hands need three rounds, $abde,\ cQQQ,\ PRRR$. Again all rounds are full. Round 2 has the fifth of the first steps and three others, and only $P$ and the $Q$ come into question, so round 1 is $abde$. At the start only the five first steps can be made. A list that serves both has $c$ among the first three of them and not among the first four. $\square$

In all orders of at most eight steps one list of steps is best for every number of hands at once, by a complete search. Whether 12 is the least number of steps is open, and so is whether some machine has no common list of priorities for two and three hands.

## Waiting lists as machines

**Theorem 4.** *Every finite list of steps with any rules of the form "this step waits for that one", as long as they do not run in a circle, is the unique kind of play of a machine with two-place bars. Conversely every solvable puzzle with two-place bars and rules on pairs is such a waiting list, one step for each bar whose place differs. The least number of rounds with $h$ hands over all plays is the same on both sides, for each $h$.*

**Proof.** Take one bar for each step, and block bar $i$ at 0 together with bar $j$ at 1 if step $j$ waits for step $i$. All bars start at 0 and end at 1. The legal poses between them are exactly the sets of steps that can have been made. The converse is Theorem 5 below, since with two places every blocked pair is a corner. There is one kind because every piece of such a machine is contractible ([three positions](three_positions.md)). $\square$

So puzzles with two places per bar are the same problem as planning unit jobs with precedence on $h$ equal machines, and the results about that problem apply word for word. This holds for the machines with corner contacts in the next section too, if the number of places counts toward the size of the input.

| Hands | Finding the fewest rounds |
| --- | --- |
| Unlimited | Easy. It is the longest chain, found in one pass through steps and contacts. |
| Two | Polynomial time, by the method of [Coffman and Graham](https://en.wikipedia.org/wiki/Coffman%E2%80%93Graham_algorithm) from 1972. Fujii and coauthors had a first method in 1969. |
| Three, or any other fixed number | Open. This is the question for three machines in the book of Garey and Johnson, [still open in general](https://arxiv.org/abs/2208.02664). A fast method for three-handed puzzles with two places per bar exists exactly when one exists there. |
| Number of hands given with the puzzle | NP-complete (Ullman 1975), even for the question of three rounds (Lenstra and Rinnooy Kan 1978). Both are quoted from [Nederlof, Swennenhuis and Węgrzycki](https://arxiv.org/abs/2208.02664). |

So for two positions per bar and unlimited hands the question "is there a play with at most $r$ rounds?" is easy. For bars with three positions and arbitrary rules on pairs it is PSPACE-hard, because with $r$ equal to the number of all poses it asks whether the goal can be reached at all, which is [PSPACE-complete](three_positions.md).

## Corner contacts: all helpful steps at once

A contact is a **corner** if it blocks bar $i$ at or beyond a place together with bar $j$ at or beyond a place. A step is helpful if it brings its bar nearer to its goal.

**Theorem 5.** *Let straight bars have only corner contacts, and let $t$ be reachable from $s$.*

1. *(Lean, `corners_middle`, `together_cube`) All helpful steps that are legal now can be made in one round.*
2. *(Lean, `together_fastest`) If some play with $k$ rounds leads from $s$ to $t$, with any steps and any detours, then $k$ rounds of all helpful steps lead to $t$.*
3. *For each number of hands some play with the fewest rounds also has the fewest steps, which is $\sum_i|s_i-t_i|$. With unlimited hands every play with the fewest steps has the fewest rounds, once each step is made as early as possible.*
4. *The least number of rounds with unlimited hands is the longest chain of waits. Each bar makes its steps in order. If a contact blocks $i$ at or beyond $a$ together with $j$ at or beyond $b$, and on the way from $s$ to $t$ bar $i$ enters its side and bar $j$ leaves its side, then the step of $i$ that enters waits for the step of $j$ that leaves. There are no other waits.*

```
theorem together_fastest (all : List I) (full : ∀ i, i ∈ all) (K : Middle L) :
    ∀ {k : Nat} {p : I → Int}, Lasts L k p t → after L t k p = t ∧ Lasts L k p (after L t k p)
```

Here `L` is the set of legal poses, `Middle L` says that it contains the median of each three of its poses, `Lasts L k p t` says that some play of `k` rounds leads from `p` to `t`, and `after L t k p` is the pose after `k` rounds of all helpful steps.

**Proof.** The median of three legal poses, taken bar by bar, is legal. Call $p_i$ the pose $p$ with only bar $i$ moved one step toward $t$.

Part 1. Let $m$ be legal and arise from $p$ by some of these steps, and let $p_i$ be legal. The median of $m$, $p_i$ and $t$ is $m$ with the step of bar $i$ added. So all these steps can be added one by one in every order.

Part 2. Let $p'$ be the pose after all helpful steps, and let $p=q_0,q_1,\dots,q_k=t$ be the poses after the rounds of any play. Replace each $q$ by its median with $p'$ and $t$. Rounds stay rounds, because all poses inside a round are legal and a bar that moves one place moves its median by at most one place. The last pose stays $t$. The pose $q_1$ becomes $p'$: a bar that made its helpful step stands where $p'$ has it, and every other bar is pushed to $p'$ since $p'$ lies between it and $t$. So $k-1$ rounds lead from $p'$ to $t$. Repeat.

Part 3. Taking medians with $s$ and $t$ turns a play into one in which no bar ever moves away from its goal. No round gets more steps, and the number of rounds stays. The rest follows from part 4, since all plays with the fewest steps obey the same waits.

Part 4. In a play without detours the bars obey these waits, because otherwise both bars would be in the blocked corner. Conversely let $p$ be a pose on the way that obeys them, and suppose that it meets the corner of $i$ and $j$. A bar that is inside its side at $p$ is inside at $s$ or at $t$. If bar $i$ were inside at both, $j$ would be outside at both and so at $p$. The same holds with the bars exchanged. So one of them enters and the other leaves, and at $p$ the first has entered before the second has left, against the wait. So the legal plays without detours are exactly the orders that obey the waits. $\square$

**A rule for two players.** In a puzzle with corner contacts let each player make any helpful step, at the same time as the other whenever there are two. All such steps go together, nobody can spoil the solution, and the team takes at most half again as many rounds as the best team. Finding the best play for two hands is the puzzle that remains.

## Different kinds of solution

With a contact that blocks a middle place there can be several kinds, and then the fewest steps and the fewest rounds can belong to different solutions. Compare the fewest rounds $T$ among the solutions with the fewest steps with the fewest rounds $R$ among all solutions, both with $h$ hands.

**Theorem 6 (complete search).** *Take straight bars with any rules on one and two bars, and two hands. If the product of the numbers of places is less than 18, then $T=R$ for every start and goal. With product 18 this fails only for two bars with 3 and 6 places, where the worst case is $T=6$, $R=5$. The machine at the top is an example.*

In the example the shortest solution is forced. The short coin has to wait at 0 until the long one has passed 3, and has to leave 0 before the long one enters 5. Five rounds are needed since the long coin makes five steps.

**Theorem 7.** *For $h\ge2$ hands always $T<hR$. If $T\ne R$ and the bars are straight, then $T\le hR-2$. No constant smaller than $h$ bounds the ratio $T/R$.*

**Proof.** Let $n$ be the fewest steps. A solution with $R$ rounds has at most $hR$ steps, and $T\le n$, since one can make one step per round. If the quickest solution has $n$ steps, then $T=R<hR$. Otherwise it has more steps, so $T\le n<hR$. On straight bars all plays from $s$ to $t$ have numbers of steps of the same parity, so then $n\le hR-2$.

For the last claim take bars $1,\dots,h$ with the places $-1,0,\dots,k+1$, where $k\ge4h$. For $i<j$ bar $i$ at $x$ and bar $j$ at $y$ are allowed together if $y=-1$, or $x=k+1$, or $x-y\in\{0,1\}$, or $x-y\ge3$. All bars start at 0 and have to reach $k$.

*Shortest solutions.* Moving the bars $1,2,\dots,h$ in turn by one place, $k$ times over, is legal. So the fewest steps are $hk$, and in such a play no bar ever leaves $0,\dots,k$. The difference $x-y$ of two bars starts at 0, changes by one at a time and is never 2, so it is always 0 or 1. A round that moves two bars passes three different values of their difference. So every round moves one bar, and $T=hk$.

*The detour.* Move bars $h,h-1,\dots,2$ down to $-1$, one after the other. A pair $i<j$ stays legal since $j$ goes first. Then move all bars up, each one place per round, where bar $i$ starts $4(i-1)$ rounds after bar 1. Bar $h$ stops at $k$, the others at $k+1$. Until bar $j$ starts, its pairs with lower bars are legal because $y=-1$. When it starts, each bar $i<j$ is at 3 or higher. From then on the difference is at least 4 between rounds and at least 3 within a round, until bar $i$ stands at $k+1$, where everything is allowed. Bar $h$ arrives last, after $4(h-1)+k+1$ rounds. At the end move the bars $h-1,\dots,1$ down to $k$, one after the other. This takes $R\le(h-1)+(4h-4+k+1)+(h-1)=k+6h-5$ rounds. So $T/R\ge hk/(k+6h-5)$, which tends to $h$. $\square$

With two bars and $k=20$ the exact numbers are 40 rounds against 24, and with three bars and $k=8$ they are 24 against 18.

## Reproduce

* `python -B lab/many_hands.py` prints the examples. `python -B -m unittest lab.test_many_hands` floods poses and rounds, testing every pose inside every round. It compares the results with Theorem 1 on 120 random plays and with Theorem 5 on 150 random machines, also for two hands. It checks the smallest example, the machines of Theorem 7, both lists of Theorems 2 and 3 and the translation of Theorem 4.
* The search of Theorem 6 is [many_hands_search.cpp](../../lab/many_hands_search.cpp). Run it with `2 1` and the numbers of places `2 9`, `3 5`, `4 4`, `4 2 2`, `3 3 2` and `3 6`. It tries all rules, all starts and all goals. Machines with fewer places are contained in these, by blocking a place altogether. Bars with two places only are covered by Theorem 5.
* The search for a common list of steps runs through all 2800472 orders on eight labeled steps in which earlier labels are never above later ones, and through all smaller ones.
* `ManyHands.lean` needs `Unwind.lean` in front of it.

## Limits

* All steps of a round take the same time, and a part crosses one gap per round. A hand may change to another part without loss of time.
* Steps that have to be made at the same moment, such as two parts that only move as a group, are not rounds here, because each step of a round must be possible alone.
* Lean covers Theorem 1 and parts 1 and 2 of Theorem 5. Part 2 of that theorem speaks of unlimited hands.
* The statement about three hands says only that two questions are equally hard. It does not settle either.
* Whether $T=hR-2$ with $T\ne R$ ever occurs is open.

## Known results used or repeated here

* [Abrams and Ghrist, State complexes for metamorphic robots, Theorem 3](https://www2.math.upenn.edu/~ghrist/preprints/wafr2002.pdf), prove that each homotopy class of paths contains a unique normal cube path, which uses the largest cubes as early as possible, and that it takes the least time in its class. They give a method to reach it. This is the part of Theorem 1 about rounds, for their systems. The statement we read says nothing about the number of steps or about a limit on the hands.
* Normal cube paths come from Niblo and Reeves. [Ardila, Theorem 5](https://arxiv.org/abs/1912.10007), describes them on complexes of nonpositive curvature without holes: cross all walls that can be crossed at once, and repeat. He treats the least number of moves and the least time as separate problems. The work of Niblo and Reeves is quoted here from this survey.
* [Ghrist and Peterson](https://www2.math.upenn.edu/~ghrist/preprints/statecpx.pdf) study the complexes of reconfigurable systems and the spaces of their optimal paths.
* Putting letters into the earliest layer is the normal form of Cartier and Foata for words in which some letters commute. The bound in part 6 of Theorem 1 goes back to Graham in 1966 and Brent in 1974.
* What is added here: one play that is best for steps and rounds, and the thinning for every number of hands, both checked in Lean for parts on any tracks. Then the two lists that no order serves, the link between two-place puzzles and planning, and the exact comparison between kinds.
