# How simple can the parts of a take-apart puzzle be?

A puzzle in which every part comes out by one straight pull is easy to draw, to print and to explain. What can such a puzzle ask for, and what needs a part that first shifts and then leaves?

**With straight pulls along the six axis directions, connected parts can follow every order of at most three levels, and some order of four levels they can never follow.** With one direction the limit is one level. No finite number of directions is enough for all orders. In the plane one level is the limit for any finite number of directions.

An order says for every part which other parts have to be gone before it. It has k levels if the longest chain "a before b before c ..." has k parts.

## The model

A part is a connected set of unit cubes. Parts do not share cubes. Some cubes can belong to a fixed frame, which never leaves. In a **straight pull** one part slides from its home place in one of the six axis directions until it is far away. All other parts that are still there stay at home.

Say that q is **ahead** of p in direction d if some cube of p meets a cube of q when p slides in direction d, which means that the two cubes lie on one line and the cube of q comes later. Write B(p,d) for the set of parts ahead of p in direction d. The pull is free exactly when no part of B(p,d) is present and no frame cube is ahead. So the rule for p is:

> p can leave when, for one of the six directions d, the frame is not ahead and all of B(p,d) is gone.

The **shadow** of a part along an axis is its picture on the plane across that axis. Two parts have a common point in their shadows exactly when one of them is ahead of the other, in one or the other direction. The shadow of a connected part is connected. This last fact is where all limits below come from.

Two simple consequences. A part has at most six **keys**, where a key is a smallest set of parts whose absence lets it go. And q is ahead of p in direction d exactly when p is ahead of q in the opposite direction, so opposite directions are not independent.

## One direction

**Theorem 1.** Let all parts leave in the same direction, and let it be possible to take out all of them. Then the sets that can be gone are the down-sets of a partial order, and

* if p comes directly after q in the order, their shadows meet,
* if the shadows of p and q meet, then p and q are comparable in the order.

Conversely let a partial order and a shadow for every part be given with these two properties. Then flat plates of thickness one with these shadows, one in front of the other, have exactly the down-sets of this order as the sets that can be gone.

*Proof.* Let $p\to q$ mean that q is ahead of p. Since everything can be taken out one at a time, the order in which the parts leave has no arrow to a later part, so the arrows have no circle and their closure is a partial order. A part can leave when the parts it points to are gone, so the sets that can be gone are the sets closed under arrows, which are the down-sets. If shadows meet, there is an arrow one way or the other. If p comes directly after q, the chain of arrows from p to q cannot have a part in between, so it is one arrow. For the converse number the parts so that earlier parts in the order have larger numbers, and put the plate of p at depth equal to its number. Then q is ahead of p exactly when the shadows meet and q has the larger number, which is exactly when the shadows meet and q is before p in the order. All direct neighbours in the order are among these pairs, so the closed sets are the down-sets. $\square$

So the question is which patterns of meeting and missing the shadows can have. Call a graph on the parts a **middle graph** of an order if it joins all direct neighbours and joins only comparable parts.

| Parts, all pulled in one direction | An order is possible exactly when it has a middle graph that is |
| --- | --- |
| any sets of cubes, connected or not | anything, so every order is possible |
| connected solids in space | the meeting pattern of connected regions in the plane (a string graph) |
| rectangular blocks in space | the meeting pattern of rectangles with sides along the axes |
| connected flat parts in the plane | the meeting pattern of intervals on a line (an interval graph) |
| straight bars of width one in the plane, across the direction | the same as the line above |

The last two lines say that hooks and bays do not help in the plane. If everything can come out, straight bars of width one do the same job as any connected outlines. Rival and Urrutia describe the orders for convex figures in the plane as planar truncated lattices.

**The smallest order that flat parts cannot follow** has four parts: two parts that both have to wait for two others. Its only middle graph is a circle of four, and four intervals cannot meet in a circle. Among the 1, 2, 5, 16, 63, 318 orders on one to six parts, 1, 2, 5, 15, 53, 221 are possible for flat parts, and all are possible for blocks in space (computed).

**An order that connected solids cannot follow in one direction.** Take five parts $v_1,\dots,v_5$ and ten parts $e_{ij}$, one for each pair, where $e_{ij}$ has to wait for $v_i$ and $v_j$ and for nothing else. All comparable pairs are direct neighbours, so there is only one middle graph. The shadows would be five disjoint connected regions, and ten disjoint connected regions of which each joins two of the five. Shrinking gives a drawing of the complete graph on five points in the plane without crossings, which does not exist. So this order on 15 parts with two levels is impossible. No claim is made that 15 is least.

**Blocks never lock in one axis direction.** Of the blocks that are still there, the one whose front face is furthest ahead has nothing ahead of it. So for rectangular blocks and an axis direction there is never a circle of blocking parts. In a slanted direction there can be one. Three cubes of side 2 with lowest corners $(0,0,0)$, $(2,-1,-1)$, $(1,1,-2)$ block each other in a circle in the direction $(1,1,1)$. Three is least, because two convex bodies never block each other in both ways.

## Six directions

**Theorem 2.** Connected solids in a connected frame, with straight pulls along the axes, can follow every order with at most three levels. Three directions are enough, and the frame closes the other three.

*Construction.* Number the n parts $0,\dots,n-1$. Parts of the third level leave in direction x, parts of the second in direction y, parts of the first in direction z. Put $y_i=2n-1-i$.

* A part $p$ of the third level is an upright rod of two cubes $(0,p,1)$ and $(0,p,2)$.
* A part $q$ of the second level is a comb. Its bar is $x=n+1+q$, $0\le y\le n-1$, $z=0$. It has a tooth $(n+1+q,p,1)$ for every $p$ of the third level that waits for it.
* A part $i$ of the first level is an angle with teeth. Its bar at $z=3$ runs along $x=i+1$ from $y=0$ to $y_i$ and then along $y=y_i$ to $x=2n$. It has a tooth $(i+1,p,2)$ for every $p$ of the third level that waits for it, and a tooth of three cubes $(n+1+q,y_i,0..2)$ for every $q$ of the second level that waits for it.

The bars of the first level are angles that lie inside each other, so they do not cross, and nothing is above them. Ahead of $q$ in direction y are exactly the long teeth of the parts it waits for. Ahead of $p$ in direction x are exactly the teeth at heights 1 and 2. The frame has three walls behind everything and a few lugs that close x and y for the first level, x and z for the second and y and z for the third. $\square$

**Theorem 3.** There is a finite order with four levels that no connected solids with straight pulls along the axes can follow, with or without a frame, also if the frame has any shape.

*Proof.* Let connected solids follow an order, so the sets that can be gone are its down-sets. For a part p let D(p) be the set of all parts before it. D(p) can be gone while p is there, and then p can leave. So p has a direction d(p) with B(p,d(p)) inside D(p) and no frame ahead. If q comes directly before p, then D(p) without q is also a down-set and p cannot leave yet, so q is in B(p,d(p)).

(a) *Opposite directions.* Let q be directly before p. Then q is ahead of p in direction d(p), so p is ahead of q in the opposite direction. If d(q) were opposite to d(p), then p would be in D(q), which is impossible.

(b) *Same direction.* Let $v_1,\dots,v_5$ have one common direction d, and let $e_{ij}$ have the same direction, such that $e_{ij}$ comes directly after $v_i$ and $v_j$ and no other two of these 15 parts are comparable. If two shadows along d meet, one of the two parts is ahead of the other in direction d, so they are comparable. Direct neighbours have shadows that meet. So the shadows form the forbidden drawing from above.

It remains to find a finite order with four levels in which, for every way to give each part one of six directions, there are two levels and 15 parts as in (b) such that all $v_i$ have the same direction, all $e_{ij}$ have the same direction, and these two directions lie on the same axis. Equal directions contradict (b) and opposite directions contradict (a).

Start with the order $P_0$ that consists of six separate copies of the 15 parts, one for each pair of levels $i<j$ out of four, with the $v$ on level i and the $e$ on level j. Given $P$ and a level k, build $P'$ like this. Let m be the number of parts of $P$ on level k. Take $N=6m$ new parts for level k. For every way f to send the m old parts to different new parts take one copy of $P$ and glue its level k to the new parts along f. All other parts of the copies stay separate. Whatever directions the N new parts get, m of them have the same one, so some copy of $P$ has one direction on all of level k.

Gluing changes nothing inside a copy. A chain goes up through the levels, so it visits level k at most once, and only there it can pass from one copy to another. So a chain between two parts of one copy stays in this copy, and its parts compare in $P'$ as they do in $P$.

Do this for the four levels one after the other. In the result every choice of directions leaves a copy of $P_0$ in which each of the four levels has one direction. There are three axes, so two of the four levels have directions on the same axis, and the copy of the 15 parts for these two levels is what we need. $\square$

**Any finite number of directions.** The same proof works for connected solids in space and any r directions, also slanted ones and also for continuous shapes, because shadows along any direction are connected and the drawing argument holds in every plane. With r pairwise different lines of motion an order with r+1 levels is enough. So no finite list of directions serves all orders by straight pulls.

**Theorem 3b (in the plane).** For connected flat parts and any finite number of directions, some order with two levels is impossible.

*Proof.* Glue as above, now for two levels, starting from separate copies of one bad two-level order for every pair (direction of the lower level, direction of the upper level). So it is enough to find a bad order for each pair. For equal directions take the order with four parts from above. For opposite directions take two comparable parts. For two directions on different lines we may assume, after a linear change of the plane, that the upper level leaves to the right and the lower level leaves upwards. Take n parts on each level. There are $2^{n^2}$ ways to say which upper part p waits for which lower part a. We show that far fewer can occur.

Two lower parts are never above each other, so their shadows $X_a$ on the horizontal line are disjoint intervals. In the same way the shadows $Y_p$ of the upper parts on the vertical line are disjoint intervals. No p is above an a in a common column, because a leaves first. And p waits for a exactly when a is to the right of p in some common row.

Fix the order in which the ends of all intervals $X_a,X_p$ and of all intervals $Y_a,Y_p$ lie on their lines. If $Y_a$ and $Y_p$ are disjoint, p does not wait for a. If they meet and $X_a$ and $X_p$ are disjoint, p waits for a exactly when $X_a$ is on the right. So only pairs are open for which both meet. For each p at most two of the disjoint intervals $X_a$ meet $X_p$ without lying inside it. If $X_a$ lies inside $X_p$, every column of a contains a point of p, and it is below a. So the lowest row of a is not below $Y_p$, and since $Y_a$ meets $Y_p$ this row belongs to $Y_p$. This happens for only one p, because the $Y_p$ are disjoint. So at most 3n pairs are open, and at most $(8n)^{8n}\cdot 2^{3n}$ patterns occur. For $n=100$ this is less than $2^{n^2}$. $\square$

**What was known.** Rival and Urrutia study convex figures that each leave in one fixed direction. In the plane they describe the orders for one direction and show that some order has no representation with any number of directions ([Representing orders on the plane by translating convex figures](https://www.matem.unam.mx/~urrutia/online_papers/RepOrdTraConv.pdf), 1988, Theorems 1 and 3). In space every order has a representation by convex figures if every figure may have its own direction, and not every order has one with a single direction ([Representing orders by moving figures in space](https://doi.org/10.1016/0012-365X(92)90295-Q), 1992, read only in the zbMATH review). In their papers the parts are convex and the directions are free. No earlier result was found for connected parts that need not be convex, for the six axis directions in space, or for the number of levels as the exact limit.

## Nobody has to put a part back

Let a puzzle be any system in which every motion can be reversed and every motion stays possible when parts are missing. Call a play **honest** if no part that is gone comes back.

**Theorem 4.** If a play with parts going out and coming back has at some time the set S gone, and U is the set of all parts that were gone at some time up to then, then U, which contains S, is gone after some honest play. So whatever part you want to free, you never need to put another one back.

*Proof.* Play the same motions, but leave every part outside that once went out. At each time the parts present are a subset of those present in the given play, so every motion is legal. $\square$

The stronger sentence "then S itself can be gone after an honest play" is false. A coin lies in a box under a lid. Take out the lid, take out the coin and put the lid back. Now only the coin is gone. Without putting back the coin is never gone alone.

**Theorem 5.** With putting back allowed, the sets that can be gone are exactly the subsets of the largest set that can be gone without putting back, and each of them can be gone with all other parts at home.

*Proof.* Let T be the largest honest set, which exists because honest sets are closed under union. By Theorem 4 no part outside T is ever gone. If S is inside T, play an honest play that ends with T gone. Then run it backwards without the parts of S. At the end all parts outside S are at home. $\square$
