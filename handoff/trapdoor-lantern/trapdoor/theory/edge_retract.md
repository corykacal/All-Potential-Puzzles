# When stopping between stations gains nothing

**Trapdoor.** Two pairs of plates cross. At each crossing a round pin runs in a slot maze. Push several plates at once, leave them between stations, rattle them in their guides. If the walls survive the rounding of their corners and the play stays below the bound in Theorem 2, the clicks you make, in the order you make them, solve the station maze one plate and one station at a time. So the computed minimum is the minimum of the object. The bound is sharp. The current plates have about a fifth of the play it allows.

**Lantern.** Wheels and bars block each other, and a marble drops from wheel to wheel when two pockets nearly line up. Resting wheels between stations opens no new route while the drop tolerance $d$ is below $2a-1$, for any number of wheels. Here $a$ is the contact half-width in stations. The earlier working condition for four wheels, $3d<2a-1$, is three times stricter than routes need. It answers another question, whether the object can save a *hand move*. There it is sharp for $a\le4/5$. For wider contacts it is not enough, and $4d<a$ is needed too.

Everything here concerns ideal rigid parts. Nothing has been printed.

## Part A. Pins in slot mazes

### The model

Plates $i$ slide along $x$ and plates $j$ along $y$. Stations are $p$ apart. Two plates *cross* when one carries a maze and the other a pin that runs in it. All other pairs ignore each other. The maze $G_{ij}$ is a set of open lanes between neighboring cells of a finite square grid. A cell with a lane is *open*. Edges that are not lanes and cells without lanes are *closed*. The slot consists of all points within $R$ of a lane, after which its wall corners are rounded with radius $s$ (`soften` in the CAD, a morphological closing). The pin is a disk of radius $r\le R$. Touching is allowed. End stops keep each plate less than half a pitch beyond its last station.

**Play.** The nominal position of the pin in the maze is $(x_i,y_j)$. Its true position differs by an error $e_{ij}$ with $|e_{ij}|\le(\varepsilon_x,\varepsilon_y)$ in the two directions. Errors may change at any time and differ between crossings. This covers sideways play, small yaw and tilt, and misplaced pins.

**Station graph.** A state gives every plate a station so that every pin is in an open cell. A step moves one plate by one station along a lane that is open in every maze this plate takes part in.

**Counting a real motion.** Fix a catch range $h<p/2$. A plate makes a *click* when it comes within $h$ of a station other than the last one it was within $h$ of. Going half way and back makes none. A *push* is a stretch of time in which only one plate moves, in one direction.

### Lemma 1. A rounded corner is a thicker pin

*Let $O$ be the set of points farther than $R+s$ from every lane. The pin fits exactly where its center is at least $r+s$ from $O$.* So rounding by $s$ has the same effect as adding $s$ to both $R$ and $r$. The clearance $c=R-r$ stays the same.

*Proof.* Growing the slot by $s$ gives $\{\operatorname{dist}(\cdot,G)\le R+s\}$, the complement of $O$. Shrinking that by $s$ leaves the points at least $s$ from $O$. A disk of radius $r$ about $z$ lies among them if and only if $\operatorname{dist}(z,O)\ge r+s$. One direction is the triangle inequality. For the other, if some $w\in O$ is nearer than $r+s$, the point of the disk nearest to $w$ is nearer than $s$ to $O$, or is $w$ itself. ∎

### Theorem 1. Any outline at all

Let $F_{ij}$ be the set of legal pin centers, any closed set that contains the lanes. (If the pin is not round, a center is legal when it is so at some allowed angle.) The **wall graph** $W_{ij}$ consists of the centers of all squares of four cells and, for every closed edge, the piece of its perpendicular bisector of length $p$ centered on the edge. Only the part inside the travel range counts.

*Suppose no allowed error takes a nominal position on $W_{ij}$ to a legal center. Then there is $H<p/2$ such that for every catch range $h\in[H,p/2)$ the clicks of any motion between states, in the order in which they happen, are a walk in the station graph. Conversely every walk can be carried out.*

*Proof.* **Half way.** At one crossing, consider the nominal positions that have $x$ or $y$ exactly half way between two stations and that some allowed error makes legal. They form a compact set. None has both coordinates half way, as that is the center of four cells. So there is $H<p/2$, the same for all crossings, such that whenever a plate is half way, every plate it crosses is within $H$ of a station. Moreover, if $x_i=(k+\tfrac12)p$ and the crossing plate is within $H$ of station $q$, the lane from $(k,q)$ to $(k+1,q)$ is open. Otherwise the position would lie on the bisector of a closed edge.

**Passages.** Between two clicks of its own a plate travels at least $p-2h$, so there are finitely many. For a click from $k$ to $k\pm1$ at time $T$, let $\tau$ be the last earlier moment at which the plate was half way between them. Call $[\tau,T)$ the *passage* of the click. After $\tau$ the plate stays on the side of its new station and comes within $h$ of it only at $T$. So throughout the passage it is farther than $h$ from every station. Passages of two crossing plates never overlap. If they did, one would begin during the other. At that moment one plate is half way and the other is not within $h$ of a station, which is impossible.

**The record is a walk.** Take a click of plate $i$ with passage $[\tau,T)$ and a plate $j$ that crosses it. At $\tau$ plate $j$ is within $h$ of a station $q$, the last one recorded for it. No click of $j$ falls in $(\tau,T]$, because its passage would overlap. So when $i$ clicks, $j$ is still recorded at $q$, and the lane that $i$ needs in their maze is open. This holds for every plate crossing $i$, so the step is legal. Clicks at the same instant belong to plates that do not cross, and may be put in any order. By induction the record is a walk, and it ends where the motion ends.

Conversely, a step keeps every pin on an open lane, which is legal without any play. ∎

**What follows.**

- *Reachability* between states is the same for the object and the graph.
- *Clicks.* The fewest clicks of any motion, with any number of hands, equals the breadth-first minimum.
- *Slides.* Let the motion be a series of pushes. Charge each click to the push in which its passage begins. That push moves the same plate in the same direction. Only plates that do not cross it can click in between, so the clicks charged to one push amount to one slide. The fewest pushes equals the fewest slides.
- *A generous goal.* If the marble already falls when every plate is within $h$ of home, nothing changes. Every plate is then recorded at home.

Nothing is claimed about total travel, which can be shorter off the stations. See [the travel note](../../repo_ref/research/crossbar_travel.md).

### Theorem 2. The bound for round pins

Put $\rho=r+s$ and $w=p/2-R-s$, which is half the thinnest wall less the rounding radius. Write $(t)_+=\max(0,t)$. *If*

$$ w>0 \qquad\text{and}\qquad (\varepsilon_x-w)_+^2+(\varepsilon_y-w)_+^2<\rho^2 , $$

*then Theorem 1 applies to every choice of mazes.* For equal play $\varepsilon$ in both directions this reads $R+s<p/2$ and

$$ \varepsilon \;<\; \frac p2-R-s+\frac{r+s}{\sqrt2}. $$

For play in one direction only it reads $R+s<p/2$ and $\varepsilon<p/2-c$. With no play at all the second part is automatic and $H=c$. In general $H$ is the larger of $R+s+\varepsilon_y-\sqrt{\rho^2-(\varepsilon_x-w)_+^2}$ and the same with $x$ and $y$ exchanged.

*Proof.* Let $m$ be the center of four cells. Points less than $w$ from $m$ in both coordinates are farther than $R+s$ from every grid line, so they lie in $O$. By Lemma 1 every center closer than $\rho$ to the square $m+[-w,w]^2$ is illegal. Let $\mu$ be the midpoint of a closed edge along $x$. No lane meets the open rectangle around $\mu$ that is $p$ wide and $2p$ high, so $\mu+(-w,w)\times(-\tfrac p2-w,\tfrac p2+w)$ lies in $O$. A point of the bisector piece is $\mu+(0,\eta)$ with $|\eta|\le p/2$. An allowed error leaves it within $\sqrt{(\varepsilon_x-w)_+^2+(\varepsilon_y-w)_+^2}<\rho$ of that rectangle, so it is still illegal. The same holds for $m$ and its square.

For $H$, let the pin be half way in $x$ and nominally $\eta\in[0,p/2]$ above station $q$. To be legal beside the square above it needs $|\eta+e_y-\tfrac p2|\ge w+\kappa$ with $\kappa=\sqrt{\rho^2-(\varepsilon_x-w)_+^2}$. The condition says $\varepsilon_y<w+\kappa$, so the expression inside is negative and $\eta\le\tfrac p2-w-\kappa+\varepsilon_y$. ∎

### Theorem 3. Nothing weaker works

**(a) Thin walls.** If $R+s\ge p/2$, take two parallel lanes two steps long, side by side, joined at one end. Every point between them is within $p/2$ of a lane. So a pin with $r+s\le p$ passes straight through the middle of the wall (for a larger pin take longer lanes). That is one click where the maze asks for three. Without the joint it is a new connection.

**(b) The pinwheel.** Let $w>0$ and let the play condition fail. Cross two plates $x_1,x_2$ with two plates $y_1,y_2$ and give each crossing two lanes that meet at a right angle:

| Crossing | Bend at $(x,y)$ | Lanes go to |
|---|---|---|
| $x_1,y_1$ | (0,0) | (1,0) and (0,1) |
| $x_1,y_2$ | (1,0) | (0,0) and (1,1) |
| $x_2,y_1$ | (0,1) | (0,0) and (1,1) |
| $x_2,y_2$ | (1,1) | (0,1) and (1,0) |

Start at $x=(1,0)$, $y=(0,1)$. The goal is $x=(0,1)$, $y=(1,0)$. Plate $x_1$ waits for $y_2$, which waits for $x_2$, which waits for $y_1$, which waits for $x_1$. The start has no legal step at all. Yet the object gets through with sideways play alone. All four plates go half way together, $x_1,x_2$ shifted sideways by $\mp\varepsilon_y$ and $y_1,y_2$ by $\mp\varepsilon_x$, and every pin cuts its own corner. For example, with $p=20$, $R+s=6$ and $r+s=5$, play of 7 along $x$ and 8 along $y$ is exactly enough.

*Proof of (b).* Reduce the play until equality holds. Then $\varepsilon_x,\varepsilon_y\le w+\rho=p/2-c$. Move symmetrically, $x_1=p-X$, $x_2=X$, $y_1=Y$, $y_2=p-Y$, with side shifts $-a,a$ for $x_1,x_2$ and $-b,b$ for $y_1,y_2$. Mirror each maze onto the standard bend, whose lanes run from $0$ along the positive axes. Then the four pins occupy only two places, $S=(p-X-b,\;Y-a)$ and $T=(X-b,\;p-Y-a)$. Any two places arise this way, with $b=\tfrac12(p-S_x-T_x)$, $a=\tfrac12(p-S_y-T_y)$ and suitable $X$, $Y$. Put $m=(\tfrac p2-\varepsilon_x,\tfrac p2-\varepsilon_y)$, which is nonnegative. We must take $S$ from $(p,0)$ to $(0,p)$ and $T$ the other way. The shifts stay allowed as long as $2m\le S+T\le(p,p)$ in both coordinates.

In the standard bend a center with coordinates between $0$ and $p$ is legal if it is at least $\rho$ from the quadrant $Q=\{x,y\ge R+s\}$. Indeed, if $x\ge R+s$ this forces $y\le c$, within the clearance of the lane. Likewise with $x$ and $y$ exchanged. If both are below $R+s$, take any point of $O$. With both coordinates in $(0,p]$ it lies in $Q$. With both positive and one above $p$ it is more than $p-R-s>R+s\ge\rho$ away. Otherwise it is more than $R+s\ge\rho$ away.

The vector from $m$ to its nearest point of $Q$ is $n=((\varepsilon_x-w)_+,(\varepsilon_y-w)_+)$, of length $\rho$. As $Q$ is convex, the whole line through $m$ at right angles to $n$ stays at least $\rho$ from $Q$. Let $S$ and $T$ leave $m$ along this line in opposite directions at equal speed until $S$ meets the $x$ axis or $T$ the $y$ axis. Then slide $S$ to $(2m_x,0)$ and $T$ to $(0,2m_y)$. Each moves left, down or along its own axis, so none comes nearer to $Q$, and $S+T=2m$ throughout. Last, run $S$ along its lane to $(p,0)$ and $T$ to $(0,p)$. Backward this is the first half of the motion. With $S$ and $T$ exchanged it is the second half. ∎

**(c) Fewer plates need less.** This concerns reachability only, with errors that change continuously and vanish at both ends. If a single $x$ plate crosses everything, read each $y_j$ from its pin. Then only errors along $x$ remain, and $w>0$ with $c+\varepsilon_x<p/2$ is enough. This too is sharp. Give $y_1$ the lanes $(0,0)(1,0)$, $(1,0)(1,1)$, $(1,1)(0,1)$ and $y_2$ the single lane $(0,0)(0,1)$. In the graph $x$ can never move, so neither can $y_1$. With $\varepsilon_x=p/2-c$, set $x$ half way, shift $y_1$'s pin to the far side and $y_2$'s back to the near side, move $y_1$, and return. With one pin alone $w>0$ is enough. Two plates each way need the full Theorem 2.

### What is reused and what is new

At pitch $p$ this is not the setting of [the retraction note](../../repo_ref/research/crossbar_retract.md). There a forbidden pair removes a station. Here a closed edge removes none and can leave both of its cells legal.

**At half the pitch it is.** Use stations $p/2$ apart, so that cells, edge midpoints and four-cell centers all become stations. Forbid the centers, the midpoints of closed edges and the closed cells. Edges leading off the board count as closed. Put each pivot a small distance $\eta$ from the old half-way line, not in the middle of the new interval. Choose these collision sets.

- For a center $m$, all $z$ that stay within less than $\rho$ of $m+[-w,w]^2$ under every allowed error.
- For the midpoint of a closed edge, the same with the rectangle from the proof of Theorem 2, cut to less than $p/2$ from the edge line.
- For a closed cell, the open square of side $p$ around it.

No legal pose lies in any of them. For a closed cell this holds because all points less than $p/2+w$ from it in both coordinates lie in $O$. The sets are convex. They stay within half a pitch of their address because $w+\rho=p/2-c$. For small $\eta$ they contain their pivot boxes, which is the play condition once more. So the retraction theorem shrinks everything outside them onto the poses with all pins on lanes. Reachability could be quoted from there. It also shows that a closed tour of the object deforms into a tour along the lanes, through poses that need not all be legal.

New here are Lemma 1, the treatment of play, the count of clicks and slides, the sharp bound with its counterexamples, and Theorem 1, which needs neither convexity nor round shapes. Recording a walk by catch ranges comes from the travel note.

### What it means for the printed Trapdoor

| Lengths in mm | 5 mm pin | 4 mm pin | Current plates |
|---|---:|---:|---:|
| Pitch $p$, slot half-width $R$, rounding $s$ | 8, 2.9, 0.7 | 8, 2.4, 0.7 | 9.5, 2.4, 0.8 |
| Rounding must stay below $p/2-R$ | 1.1 | 1.6 | 2.35 |
| Play allowed, both directions at once | 2.66 | 2.81 | 3.53 |
| Clearance $c$, equal to $H$ without play | 0.4 | 0.4 | 0.4 |

**Real play is at most 0.55 mm.** Measured on the current solids (`tools/play.js`), a plate moves 0.30 mm sideways and turns by at most 0.50 degrees. Read its position on the line through its pins or maze centers. Its pins and mazes lie between the ends of its guides, so none of them moves sideways by more than that 0.30. Turning the maze plate shifts a pin along the slide by at most $0.0087\times14.25=0.12$ mm, at the edge of a maze. Tilt of both plates adds at most 0.12. The 8 mm version had the same sideways play and turned by 0.52 degrees, which gives no more. With 0.55 mm of play $H$ is 0.95 mm in all three columns. So clicks may be counted with any catch range from there up to half a pitch.

**Wide holes count.** The current plates widen the slot at the start and home cells so that the pin heads pass. The formula does not cover that, but Theorem 1 does. The test program cuts the plates at two heights and checks the wall graph directly. In the sample layouts of all four levels every open lane is clear by 0.39 mm, and the walls hold with up to **2.66 mm** of play both ways. With 0.55 mm $H$ is 0.99 mm. End stops let a plate go 0.35 mm past its last station, which the check allows for. Run it on every new layout.

**About the rule in `check.py`.** It compares $c+0.293\,r$ with $p/2$. Without play that decides nothing. For $p=8$, $r=0.5$, $c=3.7$ it gives $3.85<4$, and the slots are 8.4 mm wide, so there are no walls. What matters is $R+s<p/2$. The comparison becomes the sharp one for equal play once $\varepsilon$ is added on the left and $r$ is replaced by $r+s$.

## Part B. Wheels, bars and a falling marble

### The model

Wheel $i=0,\dots,K-1$ has an angle $\theta_i$ on a circle of $n$ stations. Bar $j$ has a height $b_j$ between 0 and its last stop. A wheel *touches* station $w$ when $|\theta_i-w|<a$ on the circle. A bar touches height $\beta$ when $|b_j-\beta|<a'$. Both half-widths lie in $(1/2,1]$. Tables list forbidden pairs of a wheel station and a bar height. A pose is legal when no forbidden pair is touched by both parts.

Pocket $i$ points to $P_i=\theta_i+p_i$ with $p_i$ an integer. The exit stands at the fixed integer bearing $P_K$. A marble on floor $f$ falls at once when $|P_f-P_{f+1}|\le d_f$ on the circle. It blocks nothing. A *hand move* turns or slides one part in one direction by any amount. The station model has the same rules with all parts at stations and $d=0$. Its graph joins legal states that differ by one step of one part.

### Lemma 2. Motions stay among touched stations

*(a) Let any number of parts move at once, starting from a station state. All combinations of touched stations along the way are legal and lie in one connected piece of the station graph.*

*(b) Fix a pivot $u\in(1-a,a)$. Round a wheel down if its fractional part is at most $u$ and up otherwise. Round bars at $1/2$. Then a series of hand moves becomes a walk in the station graph, and each hand move becomes at most one hand move of the same part in the same direction.*

*Proof.* A wheel at fraction $\varphi$ strictly between stations $k$ and $k+1$ touches $k$ if $\varphi<a$ and $k+1$ if $\varphi>1-a$. So it touches one or both of them and nothing else. At a station it touches only that one. Bars behave alike. A pose is legal exactly when every combination of touched stations is legal. Any two combinations touched at the same moment are joined by single steps through others touched at that moment. Touching is an open condition, so a combination touched now is also touched shortly before and after. Hence the connected piece never changes. That is (a).

For (b), rounding always picks a touched station, and at $\varphi=u$ both neighbors are touched. So the rounded state is always legal and changes by single steps. It follows a moving part in the same direction. Nothing here notices that the wheel closes up, because rounding commutes with a full turn. ∎

### Theorem 4. Routes

*Let $d_f<2a-1$ for every drop between wheels and $d_{K-1}<a$ for the exit. For any number of wheels and any number of hands, the marble can be brought out of the object from a station state if and only if it can in the station model.*

*Proof.* A step between legal states can be carried out, because the moving part touches only its two stations on the way. So a solution in stations also works in the object, where the marble is never higher. Now take a solution of the object and the moment when the marble falls from wheel $f$ to wheel $f+1$. The two bearings differ by at most $d_f$. They round to different integers only for pivots in an arc of length at most $d_f$ modulo 1. The window $(1-a,a)$ is longer, so some pivot rounds them together. By Lemma 2 this aligned state belongs to the connected piece of the start. For the exit, the aligned station is touched because $d_{K-1}<a$. So the piece contains an alignment for every floor. Steps are reversible and do not depend on the marble, so visit the alignments in order. ∎

**Sharp.** Confine wheel 0 to station 0 and wheel 1 to station 1. At stations they never line up. Turned toward each other they stand at $1-a$ and $a$, which is $2a-1$ apart. With an exit one station from the only station of the last wheel, $d_{K-1}=a$ lets the marble out.

### Theorem 5. Hand moves

*If*

$$ \sum_{f<K-1} d_f+\big(d_{K-1}-(1-a)\big)_+<2a-1 , $$

*the fewest hand moves are the same for the object and the station model.* For equal tolerances this means $(K-1)d<2a-1$ **and** $Kd<a$.

*Proof.* Use one pivot for the whole motion. Each drop between wheels spoils at most $d_f$ of the window. The exit drop spoils only pivots between $1-a$ and $d_{K-1}$, or the mirror image of that. Some pivot survives, and with it every drop of the object happens at an aligned station state. In the rounded walk the marble is therefore never on a higher floor than in the object. So it is out within the same number of hand moves. Conversely a solution in stations is one of the object. ∎

**Sharp for every $K\ge2$ and every mix of tolerances.** Take $n\ge5$ and one bar with two heights, starting down. All $p_i$ are 0. Wheel 0 starts at $-1$. It may always be at $-1$, and at 0 only with the bar up. A *middle* wheel starts at 2. It may be at 0, 1 or 2 with the bar down and only at 0 or 1 with the bar up.

*First board.* Wheels $1,\dots,K-2$ are middle wheels. Wheel $K-1$ starts at 2 and may use 1 and 2. The exit is at 2.

- In stations the first drop needs the bar up and wheels 0 and 1 at station 0. By then the middle wheels, the bar and wheel 0 have all moved, $K$ hand moves. The marble is at station 0, which the last wheel never visits. So a middle wheel, having just turned down to 0, must turn up again. That is one more. Then either the last wheel goes to 1 and back to 2, or the marble joins it at 2, for which wheel 0 must go back and the bar come down. That is two more. The minimum is $K+3$. (For $K=2$ there is no solution.)
- In the object, let $\sum_{f<K-1}d_f\ge2a-1$. Spread the wheels from $1-a$ for wheel 0 to $a$ for the last one, with gaps at most $d_f$. Turn wheel 0 last, after raising the bar. The marble falls through all of them at once. Turn the last wheel to 2. That is $K+2$.

*Second board.* All wheels after wheel 0 are middle wheels and the exit is at 1. Stations need $K+2$, by the same count. If $\sum_{f<K}d_f\ge a$ the object spreads its wheels from $1-a$ up to $d_{K-1}$ short of the exit and needs $K+1$.

If the condition of the theorem fails, one of these two boards beats the stations. ∎

**Four wheels.** The bound for equal tolerances is the smaller of $(2a-1)/3$ and $a/4$. It grows from $1/6$ at $a=3/4$ to $1/5$ at $a=4/5$ and $1/4$ at $a=1$. Beyond $a=4/5$ the second part rules. At $a=8/9$ and $d=2/9$ we have $3d=6/9<2a-1=7/9$, yet the second board takes 5 hand moves where stations need 6.

### Beyond the bound, search the lattice

*Let $a$ and all $d_f$ be multiples of $1/q$. Then a search over wheel angles in $\tfrac1q\mathbb Z$ and bar heights at stations gives the exact minimum of the object.*

*Proof.* At every moment replace each wheel angle by the multiple of $1/q$ just below it, or itself. Every contact limit and every drop limit compares one angle, or the difference of two, with a multiple of $1/q$, so each survives. Round bars at $1/2$ as in Lemma 2. Each hand move becomes at most one. Conversely, two neighboring legal lattice angles have a free gap between them, because a forbidden interval has lattice ends and is longer than $1/q$. ∎

[offstation.js](offstation.js) does this search. Savings can only grow with $d$.

### What it means for the lantern

One station is 60 degrees and contact ends at 45, so $a=3/4$. A bar click is 8 mm and contact ends at 5.25 mm, so $a'=0.66$, above the needed $1/2$ by 1.25 mm. On the solids of one board contact still begins at 45.00 degrees with a bar 5 mm off its stop. The lantern thread measured on the solids of one board that a 16.0 mm marble is through 9.5 degrees before a click, and through the exit 11.5 degrees before it.

- **Routes are safe** while the marble cannot fall 30 degrees early between wheels or 45 at the exit.
- **The hand-move minimum is guaranteed** while the three drops between wheels use less than 30 degrees together and the exit at most 15. The 16.0 mm marble uses 28.5. A 15.6 mm marble falls 11 degrees early and uses 33, which the theorem does not cover.
- **The actual boards are safe anyway.** With 15 degrees allowed at every drop, the exact search finds the station minimum for all 16 layouts in `lantern/final/logic/layouts`, all 16 in `lantern/variant_c/layouts` and the 86 boards in `lantern/final/logic/wip/pool2.jsonl`. That covers every smaller tolerance. Keep this search in the generator, because other boards in the same format do fail at 15 degrees.
- If printed contacts let go $e$ stations early, use $a-e$ for $a$.

## How sure is each part

**Proved above.** Lemmas 1 and 2, Theorems 1 to 5, the lattice search.

**Also checked by program.** The proofs do not rest on these runs.

- Random plates with random mazes, all poses at once on a grid of boxes that errs toward legal. For play just below the bound the boxes join exactly the states that the graph joins, and give the same fewest clicks and slides wherever those were compared (all runs with 13 boxes to a pitch). This held for 235 mechanisms of 2×2 plates on 3×3 cells in the long run, and for a few of sizes 1×3, 3×1 and 2×3 in the short one.
- The pinwheel replayed in exact fractions for 300 random shapes at the bound.
- Both boards of Theorem 5 on and below the bound for two to four wheels. Random two-wheel boards with $a=3/4$ save nothing at $d=5/16$, first save hand moves at $3/8$ and first open routes at $1/2$, as predicted.
- In the real rim-and-tooth format a random search found two boards with three wheels (of 993) and one with four (of 176) that save a hand move at $d=1/4$. For three wheels that is exactly where the bound ends. One of each is in the tests.

**Not covered, or weaker than it looks.**

- Parts are rigid and pins stay in their slots. Bending, lifting a plate out and broken walls are outside. So is anything else that touches, such as jaws and springs.
- Friction, or a pin pressing on a rounded corner, can drag a second plate along. That plate's clicks are counted, but a push that moves two plates is not one push here. The same holds for a wheel that drags its neighbor.
- The marble falls completely and at once. In the CAD it starts to sink 30 degrees early and can be pinched half way. That blocks moves and opens none, but it can feel like a jam.
- The bound treats play as a box in $x$ and $y$. Real play is linked between crossings, so a given box may tolerate more. The pinwheel uses sideways play of all four plates and nothing else.
- Theorem 2 is for slots of one width. With wide holes use the outline check.
- The boards that show Theorem 5 sharp use free rule tables. For four wheels the real-format board above holds at the bound $d=1/6$ and fails at $1/4$. No real-format board that fails at $1/6$ is known, so generated lanterns may have more room than the theorem promises.
- Clicks and travel of the lantern are not compared, only hand moves.
- No Lean proof yet.

## Reproduce

Run from `trapdoor/theory` with Python (numpy, scipy, shapely, manifold3d) and Node. The first command takes about 2 minutes, the second about 4. The rest take seconds. `tools/` holds the measurements on the CAD solids and the random lantern search, `results/` their output.

~~~console
python3 -B -m unittest test_edge_retract
python3 -B test_edge_retract.py --long
python3 -B test_edge_retract.py --solids 9.5 ../cad/layouts/medium.json ../cad/asm/h0.stl ../cad/asm/h1.stl ../cad/asm/v0.stl ../cad/asm/v1.stl
node offstation.js ../../lantern/final/logic/layouts/*.json --d 1/4
node tools/play.js
node tools/contact.js ../../lantern/final/logic/layouts/seed10_easy.json
~~~
