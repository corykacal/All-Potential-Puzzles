# Second reading of [two gates on one bridge](curvature_rule.md)

**Verdict: RIGHT AFTER REPAIRS. Theorems 2, 4 and 7, Lemmas 5 and 6 and Propositions 3, 8 and 9 hold as stated. One cited theorem is about simplicial maps and needs a triangulation first, and a few words are missing. All repairs are short and complete in section 4.**

**New result: seven is the least number of switches for a double crossing. A rule without a Borromean corner on five or six switches never has one.** The proof needs no search, and a program confirms its last step. See section 5. Whether five or six switches allow a hidden loop for some other reason stays open.

## 1. The statements in my own words

A *rule* is a set of allowed settings of $n$ two-position switches. Its complex has a cube wherever all corners of a cube are allowed settings. A *wall* of switch $i$ is a connected sheet that cuts steps of switch $i$ in the middle. Two walls cross where both switches can be changed together. They touch at a setting where each can be changed but not both.

A *machine* has finitely many parts. Each part sits at a vertex of its own finite graph and moves along one edge at a time. Only pairs of positions of two different parts are forbidden. Each switch is read from one part. The machine is *exact* when its poses show exactly the allowed settings, the poses over each setting are connected by steps that keep the setting, and every allowed change of one switch can be made from some pose. It *hides a loop* when some closed play is not contractible although its reading is.

* **Theorem 2.** Suppose that no three switches ever show exactly seven of eight settings, and that every component of the complex is simply connected. Give each switch a two-position part and one hidden part. The places of the hidden part are the regions between the walls of this switch and the walls themselves. Forbid a pair of places when they have no common point in the complex, and tie each switch to its own hidden part. This machine is exact and the reading is a homotopy equivalence. Its poses are the pairs of a cube and a corner of it.
* **Proposition 3.** If all parts of an exact machine have two positions, the rule is closed under majority. Hence each switch has at most one wall in each component.
* **Theorem 4.** Lift everything to the universal cover. Suppose that a wall $H$ is crossed by two translates of a wall $K$ under powers of one deck transformation $z$, one power negative and one positive, and is not crossed by $K$ itself. Then no exact machine is free of hidden loops.
* **Theorem 7.** There is a rule on seven switches with 38 settings, without a seven-of-eight block, for which this happens with the powers $-1$ and $1$.

## 2. What I checked

| Step | Result | Reason |
|---|---|---|
| Reading map is a homotopy equivalence when no loop is hidden | Right | Exactness lifts every walk, so the components match and the map is onto for loops. Both universal covers are contractible. |
| Theorem 2, hidden parts show one cube | Right, repair R1 | After the cubical subdivision a region and a wall are intersections of half spaces. No wall of the subdivision separates two cubes in all $n$ places. |
| Theorem 2, number of positions | Right | Switch $i$ has $w_i+\kappa$ regions. |
| Theorem 2, last step | Right, repair R2 | The cells of $\lvert P\rvert$ are the triples $d\subseteq a\subseteq b$ of cubes. Over an inner point of $d$ the fiber is star shaped around the vertex $d$. |
| Fewer parts, no hidden part, one bar per wall | Right | For the short machine the fiber over $d$ consists of the cubes $c\supseteq d$ whose further directions are switches with two or more walls. The same lines shrink it. |
| Proposition 3 | Right, can be sharpened (R6) | Two of the three majority indices coincide for any two parts. |
| (L1), (L2) | Right, repair R4 | The square spanned at the common vertex uses only pairs already seen. |
| Lemma 5 | Right, repair R3 | See section 3. |
| Lemma 6 | Right | The vertices over one side of a wall are connected by steps that do not lie over it. |
| Chain between $H$ and $K$ | Right | A wall between two neighbors of the chain is disjoint from all others and separates them in order, so it could be added. |
| Theorem 4, steps 1 to 4 | Right, repair R5 | See section 3. |
| Special rules have no double crossing | Right | The proof of Theorem 4 works in $\tilde X$ with walls of $X(R)$ as labels. |
| Theorem 7 | Right | Rebuilt with my own program from the picture of the board. |
| Proposition 8 and the ring of seven squares | Right | The fiber over an inner point of $c$ is the graph spanned by the $y$ with $c\subseteq F(y)$. |
| Proposition 9 | Right | The reflected line has a fixed vertex because no element exchanges the sides of a wall. |
| Scope | Right | Theorem 4 is claimed only for motion in steps. |

I did not check Theorem 1 again, since Lean accepts it, and I did not read the constructor line by line. Its tests pass.

## 3. Where I expected trouble

**Finiteness.** The machine and the rule are finite, so $\lvert P\rvert$ and $X(R)$ are finite complexes. This gives CAT(0) covers and finitely many walls between two vertices. Theorem 1.4 of Haglund needs neither finite dimension nor local finiteness.

**Walls crossed by their own translates.** They do not occur. A translate has the same label, in $\tilde P$ a part with an edge of its track and in $\tilde X$ a switch. Two directions of a square never have the same label.

**An element that exchanges the sides of a wall.** It does not exist. A deck transformation keeps the pose, hence also the end of the track edge at which a vertex lies. All steps of one wall have the same end on the same side, because the other side of a square moves another part. This is also the hypothesis of Haglund's theorem, which asks that no power of $z$ exchanges the sides of a wall.

**Circular and branching tracks.** The proof never uses the order of positions on a track. It uses that a vertex has at most one step with a given label. This fails only for an edge from a position to itself (R4).

**Lemma 5.** The delicate point is the new axis after the push across $V$. Let $C$ be the hull of $\lambda$ and $C'$ its copy on the other side of $V$. A wall other than $V$ has a vertex $p$ of $C$ and its partner $p'$ on the same side. So the walls that cross $\lambda$ and $\lambda'$ are the same, and $C'$ lies in the hull of $\lambda'$. The claim of the lemma, used for $\lambda'$, shows that every vertex of that hull is next to $V$. So the argument runs backward and the hull equals $C'$. The path $\lambda'$ is an axis because $zV=V$.

**Theorem 4, sign of the powers.** The condition $a<0<b$ is used in step 1 only, to exclude that the axis crosses $U_q$. In step 3 the case $m=1$ needs no extra word, since then $\alpha_1$ would be small and not small.

**Steps and continuous motion.** A label is an edge of a track, and (L2) is a statement about single steps. For continuous motion both fail as they stand. The note says so.

## 4. Repairs, ready to paste

**R1, the Helly property.** The reference given, [Hagen, Remark 2.4](https://arxiv.org/pdf/2005.09536), is about walls that cross in pairs. It only adds in one sentence, without proof, that the same holds for convex subcomplexes, which is what the text needs. A proof takes three lines. Put it after the list of facts about CAT(0) complexes:

> The statement on convex subcomplexes follows from medians. Any three vertices $a,b,c$ have a vertex $m$ that lies on shortest paths between each two of them. If $a\in B\cap C$, $b\in A\cap C$ and $c\in A\cap B$ for convex $A,B,C$, then $m$ lies in all three. For more sets $A_1,\dots,A_k$ replace them by $A_1\cap A_k,\dots,A_{k-1}\cap A_k$, which meet in pairs by the case of three, and use induction.

**R2, contractible fibers.** Theorem 5.1 in Barmak's paper is about simplicial maps between finite simplicial complexes. The reading map is linear on cubes. Replace the last sentence of the proof of Theorem 2 by:

> Number the positions of every track and cut each product of edges into simplices by increasing chains. Reading the switches is then a simplicial map between finite simplicial complexes. Such a map is a homotopy equivalence when the preimage of every point is contractible, by [Cohen's theorem as stated in Barmak, Theorem 5.1](https://mate.dm.uba.ar/~jbarmak/thmafinal.pdf#page=7).

To make this correct, number the two positions of a switch with off before on and number the places of the hidden parts in any order. The reading then forgets coordinates, and forgetting coordinates maps chains to chains.

**R3, hypothesis of the axis.** In the proof of Lemma 5 replace the first two sentences by:

> No power of $z$ other than 1 fixes a vertex, and no power exchanges the two sides of a wall. By [Haglund, Theorem 1.4](https://arxiv.org/pdf/0705.3386) there is an *axis* $\lambda$ of $z$.

**R4, tracks.** Add to the definition of a machine:

> No edge of a track leads from a position to itself. A track need not be connected. To connect it, add a position that collides with every position of some other part.

The second part is needed for Theorem 2 with several pieces, where the hidden part has one tree for each piece.

**R5, exclusive labels are different.** After (L2) add:

> Exclusive labels are different by (L1).

This is used when $z^{-a}H$ is said to lie on one side of $U_1$, when $z^aK$ is said to lie on one side of $U_m$, and when $A$ is compared with $z^cB$. Otherwise the two walls could be equal.

**R6, Proposition 3 as an equivalence.** The condition on walls follows from majority, and majority is also sufficient. Replace the proposition by:

> **Proposition 3.** An exact machine for $R$ all of whose parts have two positions exists exactly when $R$ is closed under majority. Then the $n$ switches alone are such a machine, and every switch has at most one wall in each piece of $X(R)$.

and add to the proof:

> Conversely let $R$ be closed under majority. Let two switches collide at a pair of values that no setting in $R$ has. We show that a setting $v$ without collision is in $R$. More generally, for every set $S$ of switches some setting of $R$ agrees with $v$ on $S$. This holds for $|S|\le2$. For larger $S$ leave out one of three switches of $S$ at a time. The majority of the three settings found agrees with $v$ on $S$.

This last argument is the theorem of Baker and Pixley for two values.

**R7, fewer switches.** The paragraph on fewer switches covers only two added gates over a base with four switches. Theorem 11 replaces it, see section 5.

## 5. Seven switches are needed

**Theorem 11.** A rule without a Borromean corner that has a double crossing has at least seven switches.

The proof is written out in [the note](curvature_rule.md#seven-switches-are-needed). Its idea is this. Take the double crossing with the closest powers and, for these, the walls $H$ and $K$ with the fewest walls between them. Then $H$ and $K$ touch (Lemma 10). The walls between $H$ and $zH$ all cross the walls between $K$ and $zK$. Each of the two sets uses at least two switches other than those of $H$ and $K$. This gives six switches, and with exactly six the two sets bound a board of three by three places. From one corner of this board a path has to lead back to the opposite corner on which both gates can be open, but never together. On four switches seven-of-eight blocks close every such path.

Two more uses of Lemma 10:

* It gives a shorter proof of Theorem 4. In the cover of the machine choose $H$ and $K$ with the fewest walls between them. They touch, and a translate of $K$ crosses $H$. This contradicts (L2), so the chain of walls and steps 3 and 4 are not needed. I checked the longer proof as well, and both are right.
* It gives a quick test. A rule with a double crossing has two walls that touch in one place and cross in another. On five switches only 81 classes of connected rules without a Borromean corner have such walls. The program lists them. A separate search through all connected rules on five switches, not filed here, found the same 81.

## 6. The example rebuilt

My program starts from the three rows of the board, the five places of the bridge and the two walks of the gates, and nothing else.

* There are 38 settings. Among the 560 blocks of eight none has exactly seven allowed settings.
* Removing free faces leaves a single closed walk with ten settings. So the complex has the homotopy type of a circle.
* Squares alone determine, up to sign, an integer for each step that counts turns. Following one wall of gate $x$ from $A$ to $C$ gives this table. The walls of gate $y$ are numbered by turns.

| Place | $A$ | 01101 | $B$ | 10101 | 10100 | 10000 | 10010 | 11010 | $D$ | 01011 | $C$ |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Wall of gate $y$ beside it | 1 | none | 0 | 0 | 0 | 0 | 0 | 0 | 0 | none | −1 |
| Meeting | crosses | | touches | touches | touches | touches | touches | touches | touches | | crosses |

So walls $1$ and $-1$ cross, wall $0$ runs along and only touches.

## Reproduce

~~~console
python -B lab/curvature_rule_review.py
python -B lab/curvature_rule_review.py --five
python -B lab/test_curvature_rule_review.py
~~~

The program prints the settings, the closed walk, the table and the search for the path back in Theorem 11, which ends after five partial paths. With `--five` it also prints the 81 classes on five switches.

## 7. What stays unproved

* Whether a rule on five or six switches can force a hidden loop without a Borromean corner and without a double crossing. No cause of this kind is known. If no two walls cross in one place and touch in another, this is the open question on special rules.
* The case of continuous motion.
* Theorem 11 and the sharper Proposition 3 come from this reading and have had no second reading themselves.
