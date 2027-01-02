# Bars that never end

**Let some bars of a puzzle be endless, like a screw that can advance forever. With one such bar, next to any finite number of ordinary parts, a method always decides whether a goal can be reached. With two it can be impossible: there are four straight bars, two short and two endless, and one goal, for which no method decides from which poses the goal can be reached. The two endless bars never touch each other. As long as endless bars do not touch each other, both numbers in this example are as small as possible. One endless bar is always decidable, and so is one short straight bar between any number of endless ones. Bars that are endless in both directions with a pattern that repeats everywhere do not count.**

Rules concern one part or two parts throughout, as in [pair gates](pair_gates_lean.md). Everything here is proved by hand, and [Lean](../../proofs/EndlessBars.lean) checks Theorem 1 up to Minsky's theorem. A program checks the constructions by listing poses.

## Something to try

**A screw that needs many trips.** A dial has three places 0, 1, 2 in a row. A bar $y$ has the places $0,\dots,h$ and a bar $x$ the places $0,\dots,2w$. At dial 0 the bar $y$ must be at 0 and $x$ may stand anywhere except at 3, 7, 11, ... At dial 2 the bar $y$ must be at $h$ and $x$ may stand anywhere except at 1, 5, 9, ... At dial 1 the bar $y$ is free and $x$ must be at an even place. Start with everything at 0 and bring $x$ to $2w$. Every trip of $y$ from end to end lets $x$ creep forward by two places. The only way takes $4w-2+(w-1)h$ steps.

**A play that follows an open problem.** Halve an even number and replace an odd number $n>1$ by $(3n+1)/2$. Nobody knows whether every start leads to 1. There is a machine with one dial of 58 places and two endless bars that touch only the dial, for which the goal "dial at H, both bars at 0" can be reached from the start "dial at A, first bar at $3n$, second bar at 0" exactly when $n$ leads to 1. The shortest plays for $n=1,\dots,9$ have 9, 48, 463, 122, 389, 572, 2559, 266 and 3029 steps.

## Words

A *machine* consists of parts. Each part stands at one place of its own track. A track is a connected graph, and a straight bar has a path as its track. For every two parts a *contact rule* says which places may occur together. A pose is legal when all rules hold. A step moves one part to a neighbouring place, and both poses must be legal. So every step can be undone.

A part is *short* if its track is finite. An *endless* bar has the places $0,1,2,\dots$ or all whole numbers. We describe a machine by a finite list, so its rules have to repeat. Let $x$ be an endless bar. Its rule with a short part says for each place of that part which places of $x$ are allowed, and this set repeats with some period from some place on. Such a bar has an *end* or some other *special spot*. A bar on all whole numbers whose rules repeat everywhere with one period has *no special spot*. In the main results two endless bars never touch.

A *two-counter program* has finitely many states. Two counters hold numbers $a,b\ge0$. Each state has at most one instruction. Either it adds one to a named counter and goes to a given state, or it looks at a named counter, goes to one given state if the counter is 0, and otherwise takes one away and goes to another given state. A state without an instruction stops. There is a fixed program, with states S and H, for which no method decides for all $n$ whether the run from $(S;n,0)$ reaches $(H;0,0)$. This is Minsky's theorem, where $n$ is a code of the input such as a power of 2. Clearing the counters before the stop takes two more states.

**Lemma 1.** Let H have no instruction. The configurations $c$ and $(H;0,0)$ are joined by computation steps, each made forward or backward, exactly when the run from $c$ reaches $(H;0,0)$.

*Proof.* Every configuration has at most one next one. By induction on the number of steps any two joined configurations have runs that meet. The run from $(H;0,0)$ stays there. ∎

So a machine in which all steps can be undone may still compute. Going back leads only to earlier configurations or to other configurations that lead to the same place.

## One dial with branches and two endless bars

**Theorem 1.** For every two-counter program there is a machine of one dial, whose track is a finite graph, and two endless bars with an end that touch only the dial. The configuration $(p;a,b)$ is the pose $(p,3a,3b)$. Two configurations can be reached from each other in the machine exactly when they are joined by computation steps forward and backward. If the run from $c$ reaches a stop, the shortest play to this stop has 7 steps for every change of a counter and 2 steps for every test that finds 0. So for a fixed machine of this kind and a fixed goal no method decides from which poses the goal can be reached.

*Proof.* The dial has a *rest place* for each state $p$, where both bars have to be at multiples of 3. Let an instruction change the first counter, and let $L$ be the state with the smaller count and $U$ the state with the larger one. So $L$ comes first for "add" and last for "take away". Put three places $m_1,m_2,m_3$ in a row between $L$ and $U$. At all three the second bar has to be at a multiple of 3. The first bar may stand at $x\equiv0,1$ at $m_1$, at $x\equiv1,2$ at $m_2$ and at $x\equiv2,0$ with $x>0$ at $m_3$, all modulo 3. For a test that finds 0 put one place between $p$ and the next state, where the first bar has to be at 0 and the second at a multiple of 3. Exchange the bars for instructions on the second counter.

At a rest place no bar can move. At $m_1,m_2,m_3$ with the second bar at $3b$ the legal poses are, for each $a\ge0$, the six poses
$$(m_1,3a),\ (m_1,3a+1),\ (m_2,3a+1),\ (m_2,3a+2),\ (m_3,3a+2),\ (m_3,3a+3).$$
Each can go only to its neighbours in this row, except that the first also touches $L$ with count $a$ and the last touches $U$ with count $a+1$. So the bar moves while the dial waits at a middle place, and the remainder modulo 3 tells which way it has moved. At a test place nothing but the dial can move. So the graph of all poses is the graph of all configurations, with each change cut into 7 steps and each successful test into 2. (If such a test leads back to its own state, its place is a dead end.) Lemma 1 gives the last statement. For the length let the run from $c$ stop. A round trip in the piece of $c$ would be a run that repeats, as shown in the proof of Theorem 5, and by the proof of Lemma 1 the run from $c$ would enter it and never stop. So the piece is a tree and there is only one play without detours. ∎

*In Lean.* `reach_iff` states for any number of counters, with one endless bar for each, that a stopped configuration can be reached on the bars exactly when the run stops there. `machine_iff` is the statement about any two configurations. Lean does not check the number of steps, and Minsky's theorem is cited and not part of the file.

Since steps can be undone, start and goal can be exchanged. So there is also a fixed start for which no method decides which poses can be reached.

**One branch point is enough.** The dial may be a star whose arms have two places. Give every state and every transition of the program a name $0,1,\dots,N-1$, the states first. A bar that carries the name $\nu$ and the count $a$ stands at $2Na+2\nu$. At the centre both bars stand at even places. So the bars remember the state, and $(p;a,b)$ is the pose in which both carry the name $p$. An arm serves one exchange of names on one bar while the other bar carries one given name. At its first place the moving bar has to carry one of the two names, at its second place it may run between them. A transition $e$ from $p$ to $p'\ne p$ that concerns the first bar uses three arms:

1. the first bar goes from $p$ to $e$ while the second carries $p$,
2. the second bar goes from $p$ to $p'$ while the first carries $e$, or stands exactly at $2e$ if the transition is a test for 0,
3. the first bar goes from $e$ to $p'$ while the second carries $p'$.

For "add" the third arm leads from $e$ at count $a$ to $p'$ at count $a+1$. For "take away" the first arm leads from $p$ at count $a$ to $e$ at count $a-1$. The names of transitions are larger than those of states, so the ranges in which the bar runs do not touch each other. The pair of names $(e,p)$ or $(e,p')$ fits no other arm than those of $e$. So again every play follows the computation.

## Four straight bars

**Theorem 2.** For every two-counter program there is a machine of four straight bars $u,v,x,y$. The bars $u$ and $v$ are short and $x$ and $y$ are endless with an end. The bars $x$ and $y$ do not touch. It follows the program as in Theorem 1. So for a fixed machine of four straight bars and a fixed goal no method decides from which poses the goal can be reached.

*Idea.* The bar $x$ is a counter and at the same time the latch of the [three-bar machine](relay_bars.md#three-bars). While $x$ stands at a multiple of 4, the ruler $u$ is held at the state and $v$ is free. At $x\equiv2$ the ruler $v$ is held at the transition and $u$ is free. Going on to the next multiple of 4 adds one to the count, going back does not.

*Construction.* Counts are $x=4a$ and $y=2b$. The *kind* of $b$ is "zero" for $b=0$ and otherwise $b$ modulo 4. Write $\kappa^+$ for the next kind: zero and 0 are followed by 1, then come 2, 3 and 0. An extended state is $s=(p,\kappa)$.

The ruler $u$ has five stretches in the order $L$, $c_1$, $M$, $c_2$, $R$, where $c_1$ and $c_2$ are single places. Each extended state has a block of three places k, r, k' in this order. The blocks of kinds zero and 0 lie in $L$, those of kinds 1 and 3 in $M$ and those of kind 2 in $R$. One gap place separates two blocks of the same stretch. The ruler $v$ has one block of three places K, r, K' for each edge $e$ of the following list, and gap places between them. An edge has sets $N_1(e)$ and $N_3(e)$ of extended states, and some edges have a label.

| Instruction at $p$ | Edges | $N_1$ | $N_3$ | Label |
| --- | --- | --- | --- | --- |
| add to $a$, go to $p'$ | one for each $\kappa$ | $(p,\kappa)$ | $(p',\kappa)$ | |
| take from $a$, go to $p'$ | one for each $\kappa$ | $(p',\kappa)$ | $(p,\kappa)$ | |
| $a=0$, go to $p'$ | one for each $\kappa$ | $(p,\kappa),(p',\kappa)$ | | |
| add to $b$, go to $p'$ | one for each $\kappa$ | $(p,\kappa),(p',\kappa^+)$ | | $(\kappa,\kappa^+)$ |
| take from $b$, go to $p'$ | one for each $\lambda$ | $(p,\lambda^+),(p',\lambda)$ | | $(\lambda,\lambda^+)$ |
| $b=0$, go to $p'$ | one | $(p,\text{zero}),(p',\text{zero})$ | | |

The contact rules are these.

* *$x$ with $u$ and $v$.* If $x\equiv0$ modulo 4, then $u$ is in a block. If $x\equiv1$, then $u$ is at a k and $v$ at a K. If $x\equiv2$, then $v$ is in a block. If $x\equiv3$, then $u$ is at a k' and $v$ at a K'. The place K of an edge for "$a=0$" is allowed at $x=1$ but not at $5,9,\dots$
* *$u$ with $v$.* The place k of $s$ meets K of $e$ only if $s\in N_1(e)$. The place k' of $s$ meets K' of $e$ only if $s\in N_3(e)$. Everything else is allowed.
* *$y$ with $u$.* For $y=2b$ the ruler $u$ may be in $L$ if $b\equiv0$ modulo 4, in $M$ if $b$ is odd, in $R$ if $b\equiv2$, at $c_1$ if $b\not\equiv2$ and at $c_2$ if $b\not\equiv0$. For odd $y$ only $c_1$ is allowed if $y\equiv\pm1$ modulo 8, and only $c_2$ if $y\equiv\pm3$.
* *$y$ with $v$.* Even $y$ are always allowed. At $y=2b+1$ only the places r of edges with the label (kind of $b$, kind of $b+1$) are allowed.

*Proof.* Look at the legal poses for each remainder of $x$.

*Stations.* Let $x=4a$. Then $u$ is in the block of some $s$, so $y$ is an even number $2b$ that fits the stretch of $s$, and $y$ cannot move. If $u$ is at r, the whole ruler $v$ is free. If $u$ is at k or k', it can step to r. So the poses with given $s,a,b$ are connected. Call them the station $[s;a,b]$. It is *true* if $\kappa$ is the kind of $b$.

*Desks.* Let $x=4a+2$. Then $v$ is in the block of some $e$. For $y=2b$ the ruler $u$ may be in a connected stretch, $L c_1$ or $c_1Mc_2$ or $c_2R$, and it is free there while $v$ is at r. So these poses form a connected set, the desk $[e;a,b]$. For $y=2b+1$ the ruler $u$ is at $c_1$ or $c_2$ and $v$ is at r. Neither can move. This one pose joins the desks $[e;a,b]$ and $[e;a,b+1]$, and it is legal exactly if $e$ has the label (kind of $b$, kind of $b+1$).

*Doors.* Let $x=4a+1$. Then $u$ is at k of $s$ and $v$ at K of $e$ with $s\in N_1(e)$, and neither can move. The pose joins the station $[s;a,b]$ and the desk $[e;a,b]$. For edges of "$a=0$" it is legal only for $a=0$. Let $x=4a+3$. Then in the same way the pose joins the desk $[e;a,b]$ and the station $[s;a+1,b]$ with $s\in N_3(e)$.

Start at a true station $[(p,\kappa);a,b]$ and go to a desk of $e$. We check that $e$ leads only to the true station that the program prescribes.

* *Edges of the first counter.* They have no label, so $b$ and $\kappa$ stay. The doors of an edge for "add" join $(p,\kappa)$ at count $a$ with $(p',\kappa)$ at count $a+1$ and nothing else. "Take from $a$" is the same with the roles exchanged, and count 0 has no door at $x=-1$. The edge for "$a=0$" joins the two stations with $a=0$.
* *Edges with label $(\kappa,\kappa^+)$.* The set $N_1$ has the states $(q,\kappa)$ and $(q',\kappa^+)$. Let $b$ have kind $\kappa$. Since $\kappa\ne\kappa^+$, the label allows a passage from $b$ to $b+1$, none from $b$ to $b-1$ and none from $b+1$ to $b+2$. The kinds $\kappa$ and $\kappa^+$ lie in different stretches, and $b$ fits only one of them. So at $b$ the only door leads to $(q,\kappa)$, and at $b+1$ the only door leads to $(q',\kappa^+)$. Both stations are true. This is one step of the program, forward or backward. Coming from $(q',\kappa^+)$ at count $b+1$ there are two cases. If the kind of $b$ is $\kappa$, it is the same passage. If it is not, which happens only for $\kappa^+=1$, the desk is a dead end.
* *The edge for "$b=0$"* joins two stations with $b=0$.

Conversely every step of the program has its edge. So the true stations and the desks between them form the graph of configurations, with every step cut into pieces. Apply Lemma 1. ∎

For $n$ states $u$ has $20n-1$ places. The program for halving and tripling above has 14 states, and its machine has rulers with 279 and 327 places.

## One straight bar in the middle is always easy

**Theorem 3.** Let a machine contain one short straight bar $D$, and let the other parts fall into groups such that parts of different groups do not touch. Whether one pose can be reached from another depends only on what each group can do together with $D$ alone, by the procedure below. If all groups are finite, the procedure takes a number of operations proportional to the number of places of $D$ times the sum, not the product, of the numbers of poses and steps that $D$ has with each group. If each group contains at most one endless bar with a special spot, reachability is decidable.

Endless bars without special spot may belong to any group, with rules as in Theorem 4(b).

*Procedure.* Let $(q;g_1,\dots,g_k)$ be a pose, where $q$ is the place of $D$ and $g_i$ tells the places of group $i$. For a range $[\alpha,\beta]$ of places of $D$ that contains $q$ let $C_i$ be the connected piece of $(q,g_i)$ among the legal poses of $D$ and group $i$ with $D$ in this range. Begin with the range $[q,q]$. If in every $C_i$ there is a pose with $D$ at $\alpha$ from which $D$ may step down to $\alpha-1$, replace $\alpha$ by $\alpha-1$. Do the same at the upper end. Stop when neither is possible. The *name* of the pose is the final range with the final pieces $C_1,\dots,C_k$.

**Claim.** Two poses can be reached from each other exactly when they have the same name.

*Lemma 2 (climbers).* Let $f$ and $g$ be finite walks on the whole numbers from $\alpha$ to $\beta>\alpha$ with steps $\pm1$ that stay in $[\alpha,\beta]$. Then two climbers who walk on $f$ and $g$, each forward and backward at will, can go from the start to the end so that they are always at the same height.

*Proof.* Take all pairs $(i,j)$ with $f(i)=g(j)$, and join $(i,j)$ with $(i\pm1,j\pm1)$ if that is such a pair as well. If $f$ has $u$ neighbours above and $d$ below at $i$, and $g$ has $u'$ and $d'$ at $j$, the pair has $uu'+dd'$ neighbours. Inside both walks $d=2-u$ and $d'=2-u'$, and the number is even. If $i=0$ and $j$ is inside, then $u=1$, $d=0$ and $u'=2$, and the number is 2. The other cases with one end are the same. Only the common start and the common end have exactly one neighbour. A finite piece has an even number of members with an odd number of neighbours, so these two lie in the same piece. ∎

For more walks apply the lemma to the first two, take the common height as a new walk from $\alpha$ to $\beta$, and go on with the third.

*Proof of the claim.* (A) *At every stage all poses with $D$ at $\alpha$ or at $\beta$ and with each $g_i$ in $C_i$ can be reached from the given pose.* At the range $[q,q]$ the bar $D$ stands still and the groups move independently. Now let $\alpha$ be replaced by $\alpha-1$, and let $C_i'$ be the new pieces. Each $C_i$ contains poses with $D$ at both ends of the old range, and so does $C_i'$ for the new one. By assumption we can go to a pose with $D$ at $\alpha$ in which $D$ may step down for every group, and then it does step down. Let $P$ and $P'$ be two poses with $D$ at $\alpha-1$ and all groups in $C_i'$. In each $C_i'$ there is a walk from the place of $P$ to some pose $T_i$ with $D$ at $\beta$. Leave out the steps in which $D$ stands still. The heights of $D$ then form walks as in Lemma 2. Let $D$ climb as the climbers do, and let each group make its own steps while $D$ waits. This is a legal play, since groups do not touch each other. So $P$ and $T$ can be reached from each other, and so can $T$ and $P'$. The same argument with $T$ and $\alpha-1$ exchanged joins all poses with $D$ at $\beta$.

(B) *When the procedure stops, no play leaves the range or a piece.* The first step out of the range would start from a pose with $D$ at $\alpha$, say, and each $g_i$ in $C_i$, and it would be allowed for every group. Then the range could have been enlarged.

If two poses have the same name, both reach a common pose by (A). Now let $s'$ be reachable from $s$. By (A) and (B) the final range of each is exactly the set of places that $D$ takes in all poses reachable from it, so the ranges agree. By (B) the play from $s$ to $s'$ stays in the range, so each group of $s'$ lies in the piece $C_i$ of $s$. The names agree. ∎

*Cost.* The range grows fewer times than $D$ has places, and each time the pieces are found by one search in each group. For groups with one endless bar we need two questions: whether two poses are in one piece, and whether a piece contains a pose from which $D$ may step out. The first is answered by Theorem 4. For the second add one more place $\ast$ to the dial of that group, at which the endless bar is free, and join it by a step to every pose from which $D$ may step out. The piece contains such a pose exactly when $(\ast,0)$ can be reached. Here the other short parts of the group are forgotten at $\ast$, and added bars without special spot are free there. This is no longer a machine with rules on pairs, but the proof of Theorem 4 uses only that the legal poses and steps repeat, so it applies again.

**Corollary.** Consider four straight bars, two short ones $u,v$ and two endless ones $x,y$ that do not touch. Undecidable machines exist if all five other pairs may touch. If one of the pairs $ux$, $uy$, $vx$, $vy$ does not touch, reachability is decidable.

*Proof.* If $y$ does not touch $v$, take $D=u$ with the groups $\{y\}$ and $\{v,x\}$. The other cases are the same. ∎

We do not know what happens if only $u$ and $v$ do not touch. The star in the section above shows that Theorem 3 fails if the track of $D$ may have a branch point with many arms. A ring as the track is not covered.

## One bar with an end

**Theorem 4.** (a) Let a machine consist of short parts with $m$ poses in all and one endless bar $x$ with the places $0,1,2,\dots$ whose rules all repeat with the common period $P$ from place $t$ on. Let two poses have $x$ at places at most $X$, where $X\ge t$. If one can be reached from the other, this is possible with $x$ never above $X+(m-1)P$ and with fewer than $m(X+(m-1)P+1)$ steps.

(b) Reachability stays decidable if any number of endless bars without special spot are added. They may touch each other and all other parts, as long as each rule repeats everywhere when such a bar is shifted by its period, and rules with $x$ also repeat in $x$ from some place on.

(c) With short parts and $k$ endless bars without special spot only, let $F$ be the number of poses up to shifts by the periods. Reachability is then a question about one system of linear equations over the whole numbers, with at most $kF$ unknown multiples and $k$ equations.

*Proof.* (a) For $z\ge t$ and $h\ge0$ call two poses of the short parts $h$-equivalent at $z$ if they are legal with $x=z$ and a play joins them in which $x$ starts and ends at $z$ and stays between $z$ and $z+hP$. A shift by $P$ shows that this is the same relation $E_h$ at $z$ and at $z+P$. A play between $z$ and $z+(h+1)P$ consists of parts between $z$ and $z+P$ and excursions above $z+P$ that start and end there. Such an excursion can be replaced exactly by a pair in $E_h$. So $E_{h+1}$ is determined by $E_h$, always in the same way. If $E_{h+1}=E_h$, nothing changes from then on. Every change joins classes of a set with at most $m$ members, so there are at most $m-1$ changes, and $E_{m-1}$ contains all later relations. Take $z=X$ and replace every excursion of a play above $X$ by one that stays below $X+(m-1)P$. At most $m(X+(m-1)P+1)$ poses have $x$ in this range, and a shortest play visits none twice. If $x$ runs over all whole numbers and the rules repeat on each side, possibly in two ways, treat both sides in this way. This only replaces $X+(m-1)P$ by such a bound on each side.

(b) Let $\Lambda\cong\mathbb Z^k$ be the group of shifts of the added bars by multiples of their periods. A pose is $(f,z,\lambda)$, where $f$ comes from a finite set (the poses of the short parts and the remainders of the added bars), $z$ is the place of $x$ and $\lambda\in\Lambda$. Shifts by $\Lambda$ are symmetries. Let $S_h$ be the set of all $(f,f',\lambda)$ such that a play leads from $(f,z,0)$ to $(f',z,\lambda)$ with $x$ between $z$ and $z+hP$. As in (a), $S_{h+1}$ is determined by $S_h$ always in the same way, and $S_h\subseteq S_{h+1}$. For each $f$ the $\lambda$ with $(f,f,\lambda)\in S_h$ form a subgroup of $\Lambda$. The set $S_h$ is known from its classes, from these subgroups and from one $\lambda$ for each equivalent pair. Classes can be joined only finitely often, and every increasing sequence of subgroups of $\mathbb Z^k$ stops. So $S_{h+1}=S_h$ for some $h$, and then nothing changes any more. Each $S_h$ can be computed: it concerns a finite graph whose arcs carry shifts, and (c) treats such graphs. So we find $S=S_h$ at $z=X$. The plays of the whole machine are then described by the finite graph of the levels up to $X$ with arcs for generators of $S$ added at level $X$, and (c) applies.

(c) Take the finite graph of poses up to shifts. Every step is an arc with a shift in $\mathbb Z^k$, and the reversed step has the opposite shift. Choose a spanning tree in each piece and let $\pi(f)$ be the sum of the shifts on the way from the root. Every arc outside the tree closes a round trip and gives one vector. Let $H$ be the group spanned by these vectors. All round trips from the root have shifts in $H$, and every element of $H$ occurs, since round trips can be joined and reversed. So $(f',\lambda')$ can be reached from $(f,\lambda)$ exactly when both lie in one piece and $\lambda'-\lambda-\pi(f')+\pi(f)\in H$. For the count first shrink every set of poses that is connected by steps with shift 0 to one point. The remaining arcs are steps of endless bars, and each of the $F$ poses has at most one upward step for each of the $k$ bars. So $H$ has at most $kF$ generators, and integer elimination decides the question in time polynomial in $kF$. ∎

So the number that counts is the number of endless bars with a special spot. One is always decidable, whatever short parts and free bars are added. Two are not, already with two short straight bars.

For (a) the theory of counters gives a similar bound. [Chistikov, Czerwiński, Hofman, Pilipczuk and Wehar](https://arxiv.org/abs/1510.05460) prove that a machine with $n$ states and one counter needs at most $14n^2+n\max$ steps, also if steps cannot be undone. Here the remainder modulo $P$ would be part of the state, and $n=mP$. Steps that can be undone make the proof short and give $m^2P$ in place of $14m^2P^2$.

## Loops

[Unwinding](../universal/unwind.md) decides for every single closed play whether it can be shrunk to nothing. The theorem allows any tracks and any rules on pairs, and the procedure asks only about places that occur in the play. So it works for endless bars too. Questions about all closed plays are different.

**Theorem 5.** There is a fixed machine of one dial and two endless bars, as in Theorem 1, and a list of start poses $s_0,s_1,s_2,\dots$ with the following properties. The group of closed plays from $s_n$ is trivial or it is a free group with infinitely many generators. No method decides which. In particular no method decides whether there is a closed play from $s_n$ that cannot be shrunk, or whether the group has a finite set of generators. No method decides whether two closed plays slide into each other if the start may slide as well.

*Proof.* We first need a program as in Minsky's theorem in which no run from a start configuration repeats a configuration. Take a program with undecidable stops, add a third counter that grows by one at each step, and simulate the three counters by two in Minsky's way, with the number $2^a3^b5^c$ in one counter and the other at 0 at the beginning of each round. Each round is finite and $c$ grows from one beginning to the next. A run that repeats a configuration would repeat the beginning of some round, which is impossible. At a stop clear both counters and go to H.

Build the machine of Theorem 1 and let the rest place H allow only the pose with both bars at 0. Add three places $l_1,l_2,l_3$ to the dial in a row behind H. The second bar has to be at 0 there. The first bar is free at $l_1$ and $l_3$ and has to be at a multiple of 3 at $l_2$.

No two different parts can move at once around a filled square. Indeed at a rest place no bar moves, and at any other place at most one bar does. If the dial moves between two places, no bar can move at both of them by the same step. This holds for the places $m_i$ by the list in the proof of Theorem 1, and for $l_1,l_2$ and $l_2,l_3$ since the first bar cannot move at $l_2$. So the space of the machine is a graph. Without the new places the piece of a start pose is the cut up graph of a piece of configurations. Each configuration has at most one next one. A round trip without repetition in such a graph has as many edges as configurations, and each edge leads from a configuration to its next one. So each configuration has its next one on the trip, and the trip is a run that repeats. By the proof of Lemma 1 the run from the start meets this run, and then it repeats as well. This was excluded. So the piece is a tree, and the group is trivial if H is not reached. If H is reached, the infinite ladder behind it is joined to a tree by one edge. Its rungs at $0,3,6,\dots$ give infinitely many independent closed plays.

For the last claim take the two closed plays without any step at $s_n$ and at the goal. They slide into each other exactly when the goal can be reached. ∎

So each closed play can be judged by looking at it, but nobody can say in general whether a machine with two endless bars has one that matters. With finite bars there are finitely many poses, so reachability is decidable, and one can test a finite list of closed plays that generate all others.

## What it means for real parts

An endless bar stands for a screw that advances without limit, a tape that is unrolled, or a turning ring whose full turns are counted by something else. No real part is endless. What survives is a statement about growth.

* *There is no safe length.* Take the machine of Theorem 1 or 2 with its undecidable goal. No computable function of the start pose bounds the length of a shortest play, and none bounds how long the bars must be made so that the goal can be reached. Otherwise one could search all poses up to the bound.
* *A small dial is enough for long plays.* If the bars have $\ell$ places each and the other parts have $m$ poses, a shortest play has fewer than $m\ell^2$ steps. The dial with three places at the beginning comes close. With $h=\ell-1$ and $w=\lfloor(\ell-1)/2\rfloor$ it needs about $\ell^2/2$ steps, while $m=3$ stays fixed. So already for a fixed dial the length of plays can grow like the square of the length of the bars, and never faster.

*Proof for the dial with three places.* At dial 0 the bar $x$ can move in the ranges $0..2$, $4..6$ and so on, at dial 2 in $2..4$, $6..8$ and so on. At dial 1 it cannot move. So $x$ has to cross $w$ ranges of two steps, and between two of them the dial takes two steps and $y$ crosses its whole track. All other poses are dead ends. ∎

*The smallest cases.* Over all contacts between a straight dial with $m$ places and two bars with $\ell$ places each, the longest shortest play has the following length.

| | $\ell=2$ | $\ell=3$ | $\ell=4$ |
| --- | --- | --- | --- |
| $m=2$ | 3 | 8 | 11 |
| $m=3$ | 6 | 12 | 16 |

For $m=3$ and $\ell=4$ one longest play starts at $(1;3,0)$ and ends at $(1;3,2)$. Number the places of the bars from 0. The first bar may be at 0, 1, 2, 3 at dial 0, at 0, 3 at dial 1 and at 0 at dial 2. The second may be at 0, 3 at dial 0, at 0, 2, 3 at dial 1 and at 0, 1, 2 at dial 2.

## Reproduce

~~~sh
python -B lab/test_endless_bars.py
~~~

The checker knows the machines only through their contact rules and lists poses step by step. The Lean file needs no other file. For Theorem 1 the checker compares the reachable rest poses and their distances with the configurations for 120 random programs, with both counters cut off, and for the program of halving and tripling. It does the same without distances for 25 programs on the star and 50 programs on four straight bars, and it checks that $v$ is free at each station. Theorem 3 is compared with complete lists of pieces for 400 random machines with up to three other parts, some of them on trees and rings. For Theorem 4 it compares 300 random machines with one endless bar below the stated height and far above it, and 120 random machines with two bars without special spot. It repeats the small search except for $m=3$, $\ell=4$, which `longest_play(3, 4)` in `lab/endless_bars.py` does in about a minute.

## Limits

One part moves at a time in whole steps. The machines of Theorems 1 and 2 are small only in the number of bars. We give no undecidable machine with a short list of places. Contacts between two endless bars that depend on the difference of their places are not treated. Two bars without special spot and with such a contact have a difference that behaves like a bar with a special spot. Open are also two endless bars whose dial runs on a ring, the star with three arms, and two short bars that do not touch. Nothing has been built or played.

## Prior work

That two counters compute everything is due to Minsky (1961, and Sections 11 and 14 of his book of 1967). The details of the instructions matter, as [Dudenhefner](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSCD.2022.16) explains: for a slightly poorer set of instructions stopping is decidable. In ours both outcomes of a test name their next state. [Morita (1996)](https://ftp.math.utah.edu/pub/tex/bib/idx/tcs1995/168/2/303-320.html) showed that two counters are still universal if the program itself can be run backward. We do not need this, since Lemma 1 works for every program. Lemma 2 is the [mountain climbing problem](https://en.wikipedia.org/wiki/Mountain_climbing_problem) of Homma (1952) and Whittaker (1966) with the usual proof. Our use is for walks in several graphs at once. Reachability in graphs that repeat in several directions is a standard question about linear equations over whole numbers, and (c) is the undirected case. We did not find the count of bars or Theorem 3 in a short search, and we claim no priority.
