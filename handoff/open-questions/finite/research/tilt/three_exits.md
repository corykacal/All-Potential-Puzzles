# Do three tilts per step suffice when every pad has three exits?

*Working version. The finite range below is computed and complete. The general statement is still open.*

**No small counterexample exists.** Every directed graph on at most seven pads with at most three exits and at most three entrances per pad has a maze in which each step costs exactly three tilts, and so does every graph on eight pads with exactly three exits and three entrances everywhere. The search behind this uses two kinds of route. The second kind, a detour inside one plane, is what makes the last few stubborn graphs work.

The game is the [known-pad experiment](tilt_three.md#statement-and-cost): one bead, full slides, marked pads, and a correct first return under every possible wrong command. Four tilts always suffice by [the degree note](tilt_degree.md).

## The smallest stubborn example

Five pads in a circle, with a step from pad $i$ to pads $i+1$, $i+2$ and $i+3$. If all pads differ on all three axes, each step must use each axis once, and no such layout exists (`computed`). Put one pair of pads in a common plane and route that one step as $Y,X,Y$ inside the plane. Then a layout with 968 open cells works for all fifteen steps.

## When a list of routes is a correct maze

Each step $i\to j$ gets a route of three straight runs $P_i\to A\to B\to P_j$, where consecutive runs use different axes. Scale the coordinates by 12, open the cells of every run, and open one extra cell, a cap, behind the start of the second and third run.

**Route table conditions.**

1. The line that carries a middle run carries no other run.
2. A line through a pad carries only launches from that pad or only arrivals at that pad. At most one launch leaves a pad in each signed direction. All arrivals at a pad on one line travel in the same direction.
3. At each bend the line in the unused third direction carries no run.

**Lemma (`written`).** Under these conditions the other pads reachable from $P_i$ without an intermediate pad stop are exactly the targets of the routes from $i$, under arbitrary commands, and each has exactly one shortest word, of length three. Removing routes keeps the conditions.

*Proof.* Runs that are not on a common line meet only in flight, because a perpendicular run crosses a line at a multiple of 12 and a cap is one cell off that grid. From $P_i$ an arrival line leads to the outermost cap of that line and back. A launch leads to its first bend $A$. At $A$ the launch line leads back to $P_i$ or across it to the opposite launch bend, which is another route of $i$. The unused line is closed. The middle line leads to $B$, or to the cap behind $A$ and then to $B$. At $B$ the middle line leads to that cap and back. The unused line is closed. The last line leads to $P_j$ in the travel direction. In the other direction it leads to the outermost cap of the common arrival line, whose only exit ends at $P_j$. So every play that reaches another pad follows one route of $i$, and three commands suffice only without detours. The conditions only forbid coincidences, so a sublist satisfies them too. $\square$

## The two kinds of route

* **Straight route.** Order $(U,V,W)$ with three different axes. Each run changes one coordinate from its source value to its target value.
* **In-plane route.** Order $(U,V,U)$. The pads agree in the third coordinate. The first run goes to a free height $h$ on the axis $U$, the second changes $V$, the third comes back from $h$ to the target.

**Combinatorial core for straight routes.** Suppose different pads differ on every axis. The conditions hold for straight routes if and only if there are an arrival axis $a(v)$ and an arrival sign for every pad and a linear order of the pads on every axis such that

* every predecessor of $v$ lies on the same side of $v$ in the order of axis $a(v)$,
* the launch axis of $i\to j$ is neither $a(i)$ nor $a(j)$, and
* no launch axis is used three times at one pad, and if $i\to j$ and $i\to k$ share the launch axis then $i$ lies strictly between $j$ and $k$ on it.

(This is the case where a pad has one arrival axis, which three launches force.) No condition on reciprocal arcs is left, because the launch of $j\to i$ avoids $a(j)$.

**What an in-plane route buys.** Let $i\to j$ be in plane with $U=a(j)\ne a(i)$. Its height $h$ is free, so it needs no order condition on its arrival. It can leave in either direction of $U$ when $i$ is on the arrival side of $j$, so it also needs no straddle. The price is one equal coordinate.

## Computed range

`computed`: for each graph below a program found coordinates and routes, and a second program opened the cells and slid the bead cell by cell from every pad, comparing the whole first-return relation, the lengths and the number of shortest words.

| Graphs, at most three exits and entrances | Number up to renaming | Straight routes alone suffice |
|---|---:|---|
| All on at most 6 pads | reduced to the arc-maximal ones | all except 15 maximal graphs |
| Exactly three exits and entrances, 7 pads | 415 | all except one |
| All on 7 pads | reduced to 5,458 arc-maximal ones | all except 13 |
| Exactly three exits and entrances, 8 pads | 19,041 | all except 13 |

The lists are complete: the sizes of the isomorphism classes add up to an independent count of labeled graphs (44, 7,570 and 1,975,560 for the regular graphs on 5, 6 and 7 pads).

## Ideas for the general statement (`draft`)

A general proof needs $O(\sqrt n)$ side length as well. The following steps look promising.

1. Split the pads into three classes, the arrival axes, with as few arcs inside classes as possible. Then at most two arcs at each pad stay inside its class, so the arrival signs exist with two levels.
2. At a pad of class $X$ with exits into classes that are not all equal, one in-plane route and two straight routes always fit without any straddle. Example: exits into $Y,Y,Z$ launch on $Y$ in plane, on $Z$, and on $Y$ toward its natural side.
3. If all three exits go to one other class, two in-plane routes and one straight route fit.
4. What is left is to keep the sets of pads with an equal coordinate small. An in-plane route between classes $X$ and $Y$ can share $Z$, which costs no order condition but can form long chains, or share the source's arrival coordinate $X$, which adds one order condition between the source and the next pads of class $X$.

## Reproduction, scope and limits

Programs: [three_exits.py](../../lab/three_exits.py) finds routes, [three_exits_list.cpp](../../lab/three_exits_list.cpp) and [three_exits_degrees.py](../../lab/three_exits_degrees.py) list the graphs, [three_exits_check.cpp](../../lab/three_exits_check.cpp) slides the bead, and [test_three_exits.py](../../lab/test_three_exits.py) repeats the range through six pads and the regular graphs on seven in seconds. The lists for all graphs on seven pads and for eight pads were run once and are not part of the test. Known source, ideal slides, no tolerance or trial.
