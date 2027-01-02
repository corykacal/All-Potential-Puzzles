# What a take-apart box can be

**A finite puzzle whose parts can be taken away is a box of loose solids exactly when its moves are reversible and it obeys one law: what is possible stays possible when parts are sent away.** Nothing else is forced. Here one part is taken away at a time.

Status: this note is a written proof without a second reading. In [TakeApart.lean](../../proofs/TakeApart.lean) Lean accepts that the law is necessary, and that every puzzle that obeys it is a list of rules about hidden bars with the same number of moves. The step from rules about pairs of parts to cubes is [PairSolids.lean](../../proofs/PairSolids.lean), also accepted. The final theorem that joins these pieces is not in Lean yet.

## The puzzle

A **puzzle with removals** has a finite set $V$ of parts and a finite set $X$ of positions.

* Each position $x$ says which parts are still there.
* For a part $v$ and a position $x$ there is the position $x-v$, in which $v$ has been sent away and nothing else has changed. If $v$ is not there, then $x-v=x$. The parts that are there in $x-v$ are those of $x$ without $v$. The order does not matter: $(x-v)-w=(x-w)-v$.
* There are moves between positions. A move may change many parts at once.

Sending a part away is a comparison and not a move. Whether the part can really leave is told by the moves.

**The law of removal.** If $x\to y$ is a move, then $x-v\to y-v$ is a move or $x-v=y-v$.

For each set $S$ of parts this gives the graph of positions in which exactly $S$ is there, and for $T\subseteq S$ a map from the graph of $S$ to the graph of $T$. So a puzzle with removals is a family of graphs, one for each set of remaining parts, with maps between them that fit together, and with moves between the graphs when parts leave. The maps need not be onto: a position of the remaining parts may be impossible to extend. They need not be one to one: what is left may have forgotten something.

**Settings are a special case.** Give every part finitely many places and the state gone. Let $R$ be a set of settings and $T$ a symmetric set of transitions between settings in $R$. Take $X=R$. The law says that $R$ stays legal and $T$ stays allowed when any set of parts is sent away. Both halves are needed. With places two steps apart the middle can forbid a transition between two legal settings.

**One at a time.** A move takes parts one at a time if it either leaves all the same parts there, or is $x\to x-v$ or its reverse.

## The box

A box has visible parts, one for each $v\in V$, and hidden parts that never leave. Every part has a set of displacements that it may take, and for two different parts some relative displacements are forbidden. This is how solids behave. A visible part at an outside place can be put aside. Then it is gone and no rule mentions it. A step moves one part by one unit. An arrangement says where each part is, or that it is gone.

The box **is** the puzzle if there is a reading of its arrangements by positions such that

1. every position is the reading of an arrangement,
2. a part is there in the reading exactly when it is in the box and not at an outside place,
3. if $v$ is taken out of an arrangement, the reading changes from $x$ to $x-v$,
4. for all arrangements $a,b$ and every $k$ there is a play from $a$ to $b$ in which the reading changes exactly $k$ times if and only if the puzzle has a solution with $k$ moves from the reading of $a$ to the reading of $b$.

With $k=0$ condition 4 says that hidden information never blocks anything that the reading does not show.

**Theorem.** A finite puzzle with removals is such a box exactly when every move can be reversed, the law of removal holds, and parts are taken one at a time. The box can be chosen such that visible parts move along one axis only and every hidden part is a straight bar with at most three places along one of the two other axes. Moving groups of parts at once then reaches nothing new, and a group step changes the reading by at most one move.

## The law is necessary

Let a box be the puzzle. Let $x\to y$ be a move. By 1 and 4 there is a play from some $a$ with reading $x$ to some $b$ with reading $y$ with one change of the reading. Steps can be reversed, so the move can be reversed. Take $v$ out of every arrangement of this play. A rule about two parts that are there is not disturbed by the absence of a third, so all arrangements stay legal. Each step is still a step, or nothing happens if $v$ itself moved. By 3 a step that did not change the reading still does not change it. So we get a play from $a-v$ to $b-v$ with at most one change of the reading, and by 4 the law holds.

If one part is moved at a time, a step that changes the set of parts that are there moves just one part $v$ to or from an outside place. Let $b$ be the arrangement with $v$ at the outside place or gone. Then $v$ is not there in its reading $y$, so $y=y-v$ is the reading of $b-v=a-v$, which is $x-v$. So parts are taken one at a time.

The first part of the argument holds for boxes of every kind, also with group moves, turning or strings. It only needs that the motion is reversible and that taking a part out disturbs nothing.

## The construction

It has two stages. First we write the puzzle with rules of the form "at least one of these things is true". Then each rule becomes a small chain of bars.

### Stage 1: the puzzle as a list of rules

For a set $S$ of parts write $x|S$ for the position $x$ with all parts outside $S$ sent away. A visible part has the places home, door and outside, in this order on a line. It is there if it is at home or at the door. The hidden main parts are

* a pointer $g$ with the places 0, 1, 2 on a line,
* for every position $x\in X$ two switches $a_x$ and $b_x$ with the places 0 and 1.

The switches $a$ are one notebook and the switches $b$ are another. The pointer says which notebook counts. With $g=0$ or $1$ it is the first, with $g=2$ the second. If the notebook that counts has the switch of $x$ on and the set of parts that are there is $S$, the box reads $x|S$.

The rules, where each line holds for all $x\ne x'$ in $X$, all $v\ne w$ in $V$ and all sets $U$ of parts as indicated:

1. $g=2$ or some $a_x$ is on. $g=0$ or some $b_x$ is on.
2. $a_x$ is off or $a_{x'}$ is off. The same for $b$.
3. If $v$ is not there in $x$: $a_x$ is off or $v$ is not there. The same for $b$.
4. For all $y,y'\in X$ and all $U$ for which $y|U$ and $y'|U$ are neither equal nor joined by a move: $g\ne1$, or $a_y$ is off, or $b_{y'}$ is off, or some part of $U$ is not there.
5. $v$ is not at the door or $g=0$.
6. $v$ is not at the door or $w$ is not at the door.
7. For all $y\in X$ and all $U$ that do not contain $v$, for which there is no move from $y|(U+v)$ to $y|U$: $v$ is not at the door, or $a_y$ is off, or some part of $U$ is not there.

**Every rule only says where a visible part is not.** So no rule is broken by sending parts away. This is the law of removal in the language of rules.

**What the rules with a set say.** Let $S$ be the set of parts that are there, $g=1$, $a_y$ and $b_{y'}$ on. Rule 4 with $U=S$ says that $y|S$ and $y'|S$ are equal or joined. Conversely, if they are, then the same holds for every $U\subseteq S$ by the law of removal, and for $U\not\subseteq S$ some part of $U$ is not there. So the whole list 4 says exactly this. In the same way the list 7 says: if $v$ is at the door and $a_y$ is on, there is a move from $y|S$ to $y|(S-v)$. Here the law gives for $U+v\subseteq S$ a move or equality, and equality is impossible because $v$ is there on one side only.

**Nothing wrong can happen.** Consider a step of one main part, or of several at once, such that in every rule one and the same choice is true before and after. (For one part this is automatic, because no rule has two choices about one part.)

* Suppose that $g$ stays within $\{0,1\}$ or stays at 2. By rule 1 some switch of the notebook that counts stays on, and by rule 2 it is the only one. So the noted position does not change.
* Suppose that $g$ goes between 1 and 2. By rule 1 both notebooks keep their noted positions $y,y'$. By rule 5 no part is at the door before or after, so the set $S$ stays the same. By rule 4 the reading stays the same or makes a move.
* Suppose that $v$ passes between door and outside. By rule 5 we have $g=0$ before and after. By rule 6 no other part passes. By rule 7 the reading makes the move $y|S\to y|(S-v)$ or its reverse.

So one step is no move or one move of the puzzle.

**Everything possible can be done.** Let $C(S,y)$ be the arrangement in which the parts of $S$ are at home and the others are gone, $g=0$, $a_y$ is on and all other switches are off. Here all parts of $S$ must be there in $y$.

*Every arrangement can be brought to some $C(S,y)$ without a change of the reading.* If $g=2$ and $b_y$ is on, switch all $a$ off one by one, then $a_y$ on, then $g$ to 1 and to 0. Rule 4 holds because both notebooks say $y$. Rule 3 holds because it holds for $b_y$. If $g=1$ move it to 0. Then switch all $b$ off. Parts at the door go home, parts outside are put aside.

*From $C(S,y)$ to $C(S,y')$ when $y|S$ and $y'|S$ are equal or joined by a move.* Put $b_{y'}$ on, move $g$ to 1 and then to 2. Now proceed as above. The reading changes at the step of $g$ from 1 to 2 if $y|S\ne y'|S$, and at no other time.

*From $C(S,y)$ to $C(S-v,y)$ when $y|S\to y|(S-v)$ is a move.* Move $v$ to the door and out. The reading changes once.

Since $x|S=x$ when $S$ is the set of parts that are there in $x$, every $C(S,y)$ can be brought to $C(S,y|S)$ without a change of the reading. So any two arrangements with the same reading are joined, and every solution can be played between any two arrangements that show its ends.

### Stage 2: a rule becomes a chain of bars

Take a rule with the choices $1,\dots,k$. Each choice asks one main part to be at one of some places. The rule gets a selector $s\in\{0,1\}$ and two chains. A chain has hidden bars $t_1,\dots,t_k$ with the places $-1,0,1$ and hidden bars $u_1,\dots,u_{k-1}$ with the places $0,1$.

* If $s$ points to a chain, then $t_1\ne0$ in this chain.
* If $t_j=-1$, then choice $j$ is true.
* If $t_j=1$, then $u_j=1$. The last bar $t_k$ has no place 1.
* If $u_j=1$, then $t_{j+1}\ne0$.

So the chain to which $s$ points is at $1,1,\dots,1,-1$ up to some bar $t_j$, and this $j$ is a true choice. Each of these conditions is about one of the bars $t$ and one part that is not such a bar. The bars $t$ slide along the third axis. The bars $u$, the selectors, the pointer and the switches slide along the first axis, and the visible parts along the second. So all rules are about two parts on different axes. For two such parts the relative displacement tells both places. So every rule is one about relative displacements.

*A chain that is not needed can be pulled back.* Bring $t_1,u_1,t_2,u_2,\dots$ to 0 in this order. Nothing stands in the way: $t_j$ may go to 0 because $u_{j-1}=0$, and then $u_j$ may go to 0 because $t_j=0$. In the same way, backwards, it can be brought to any true choice $j$: first $t_j=-1$, then $u_{j-1}=1$, $t_{j-1}=1$, and so on down to $t_1$.

*So all settings of the bars over one setting of the main parts are joined, and they can be brought to any true choice.* Set the free chain to this choice, turn $s$, and pull the other chain back. If the wrong chain is then in use, do it once more.

*A step of one main part is possible as soon as the rules allow it.* Before and after the step one choice is true in both cases. Bring all chains to such choices and make the step.

*Groups.* The parts of a group move along one axis. If they are bars $t$, no main part moves. If they are not, then no $t$ moves. Look at the selector after the step. The chain to which it points shows a choice that is true after the step, and it was true before, because this $t_j=-1$ stood there before. So every rule keeps a true choice, as assumed in stage 1.

This proves the theorem. $\square$

## Seeing the places directly

In the construction the visible parts only stand at home or leave, and hidden bars remember the rest. If the puzzle is given by settings in which one part at a time takes a step between its places, the visible parts can show their places themselves, and there is just one hidden gadget for every rule.

**Theorem (settings).** Every part has a finite graph of places and some exit places, from which it can go to the state gone. Let $R$ be a set of settings and $T$ a symmetric set of steps of single parts between settings in $R$. There is a box with one visible part for each part, which moves on its own graph with two points put on every edge, whose visible places show exactly the settings in $R$ and whose visible steps are exactly those in $T$, if and only if $R$ and $T$ are closed under removal.

*Proof.* A setting that is not in $R$ stays outside $R$ when gone parts are put to any places. So "not in $R$" is a list of rules "not all of these parts stand at these places", one for each illegal setting. Put two points $ab$ and $ba$ on every edge between $a$ and $b$, and let $ab$ read as $a$ and $ba$ as $b$. For every step of $v$ between $a$ and $b$ that is not in $T$ there is one more rule: $v$ is not at $ab$ or $ba$, or one of the other parts is not at its place. By closure the rules forbid exactly what they should. Then use stage 2. The only visible changes of the reading are the steps from $ab$ to $ba$. $\square$

## What "gone" excludes

In a closed box a part can be pushed to an "out place". It can still be in the way there, and it can still be a tool. Every finite reversible puzzle is a closed box ([PlatesOnRods.lean](../../proofs/PlatesOnRods.lean), [UniversalPuzzle.lean](../../proofs/UniversalPuzzle.lean)). If the part is really gone, only the puzzles that obey the law are left.

**The smallest example has two parts.** Each is in or out. Either may go out while the other is in, but one of them must always be in. A closed box does this with one rod for the rule "one of the two is in". No open box does it. With $q$ still there $p$ can leave, so by the law $p$ can also leave when $q$ is gone.

With one part there is no such example among the puzzles that can be played: in, out, and a step between them that is there or not. All of them are also open boxes.

In everyday words: in an open box no part is ever needed as a tool. Everything that can be done with its help can be done without it.

## Limits

* Taking several parts off in one and the same step, or taking one off while others change, obeys the same law. The construction above does not do it. It would need visible parts that hold each other.
* The number of bars follows the number of positions and the number of sets of parts. It is not meant to be built as it is.
* The comparison of the law with the out-sets: the sets of parts that can leave from a position are closed under union. This follows from the law.
