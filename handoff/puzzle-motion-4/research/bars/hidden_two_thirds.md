# Two hidden bars for every three switches

**A lock on $k\ge3$ plain switches, each with just two positions, that forbids only "all off" needs exactly $\lceil2k/3\rceil$ hidden bars. Longer travel of the hidden bars does not help.** All parts slide on straight tracks and collide only in pairs. Three switches need two hidden bars, four need three, and six need four. If the switches themselves may have up to four positions, [no hidden bar is needed](or_bars.md). The words stud, setting and exact are those of [two fit, three never do](two_fit.md#bars-studs-and-exact-machines).

## Try three switches

Two hidden bars stand at P, E or N, in this order from the bottom. Think of E as pressing a button.

* The two bars cannot both stand at E.
* Switch 1 off keeps the first bar away from N. Switch 2 off keeps the second bar away from N.
* Switch 3 off keeps both bars away from P.

With all switches off both bars would have to stand at E. With any switch on, one bar can leave E and the other may press. Put two coins at E and N with only switch 2 on. To reach "only switch 1 on", turn on switch 1, move the first coin up to N, bring the second coin down to E and turn off switch 2.

## Two teams

Put $g=\lfloor k/3\rfloor$ and $m=k-g=\lceil2k/3\rceil$. Divide $m$ hidden bars into two teams of $\lceil m/2\rceil$ and $\lfloor m/2\rfloor$ bars. Number the bars inside each team. A team is an [arrow chain](or_bars.md#the-arrow-chain) with extra positions. From the bottom, a bar has

$$\text{P (only for the first } g \text{ bars of each team)},\quad \text{E},\quad \text{the off positions S, L, R it has in a chain of its team},\quad \text{N}.$$

The collisions are as follows.

1. Inside a team the chain rules hold. Bar $i$ at R collides with bar $i+1$ at L and with bar $i+2$ at S.
2. E on a bar of one team collides with E on every bar of the other.
3. Each hidden bar has its own switch, which blocks N on it while off.
4. Each of $g$ further switches blocks P on one bar of each team while off. Switch number $j$ of this kind belongs to bar $j$ of both teams.

There are $m+g=k$ switches, and no bar has more than six positions.

**Theorem.** This machine is exact for "at least one of $k$ switches is on".

**Proof.** *All off is impossible.* Then nobody is at N or P. A team with nobody at E would be an arrow chain with all bars off, which cannot be. A team of one bar has no chain position at all. So both teams have a bar at E, a collision.

*Every switch can be turned on at every legal pose*, because on blocks nothing. So conditions (1) and (3) of exactness hold once every allowed setting has a pose.

*Each setting has a pose, and its poses are connected.* Two facts hold while the other team has nobody at E.

(i) A team can be brought to E completely. First take the lowest numbered bar standing at S, L or R. No bar before it is at R, so it can step down to E. Repeat. When nobody is at S, L or R, each bar at N can come down through them, one bar after another, and each bar at P can step up.

(ii) Suppose the setting allows some bar of a team to stand at N or P, and choose one such bar $b$ for this setting. From all at E the team can reach one fixed pose with nobody at E. Send $b$ to its place. Raise the bars after $b$ to L. Then raise the bars before $b$ to R, beginning next to $b$. While a bar passes S and L no earlier bar of its team is at R. When bar $i<b$ arrives at R, bar $i+1$ is $b$ itself or at R, and bar $i+2$ is $b$, at R, or at L, so nothing collides.

With a switch on, some team has such a bar. The pose of (ii) for this team, with the other team at E, is legal.

*Both teams have such a bar.* In any legal pose some team $X$ has nobody at E. Bring the other team $Y$ to E, then to its fixed pose. Now $Y$ has nobody at E, so $X$ can do the same. The result depends only on the setting.

*Only team $X$ has such a bar.* Then no switch of the last kind is on, so nobody is at P. Team $Y$ always has a bar at E, as in the first step, so $X$ never has one. Team $X$ then moves as an arrow chain in which just the bars whose own switch is on may stand at N. By the theorem on chains every setting of the chain is connected and all changes between allowed settings are available, so these poses of $X$ are connected. Team $Y$ can be brought to E by (i) without regard to $X$. $\square$

## Fewer hidden bars never work

**Theorem.** An exact machine for "at least one of $k$ switches is on", with $k\ge3$ two-position switches and $m$ hidden bars on straight tracks, has $3m\ge2k$.

**Proof.** Any combination of two switches occurs in an allowed setting, so switches do not collide with each other. A pose is legal when the hidden bars do not collide among themselves and no switch blocks a hidden bar.

*Intervals.* Let $Q_i$ be the hidden poses that are legal when only switch $i$ is on. Fix $i$ and take two other switches $l,l'$. A step of a switch leaves the hidden bars in place. By exactness $Q_l$, the hidden poses with $l$ and $l'$ on, and $Q_{l'}$ form one connected set, all with $i$ off. So on each hidden bar $b$ the shortest interval $J_i(b)$ containing the positions of all $Q_l$ with $l\ne i$ has no position blocked by "$i$ off".

*Ends.* Take a pose in $Q_i$. Turning $i$ off is illegal, so some hidden bar $b$ is at a position blocked by "$i$ off". It lies outside $J_i(b)$, above or below. We say that $i$ **uses** that end of $b$. Every switch uses at least one end.

*No end is used twice.* If $i$ and $j$ use the upper end of $b$ at positions $p$ and $q$, then $q$ lies in $J_i(b)$, so $p>q$. By symmetry $q>p$.

Call a switch *single* if it uses only one end. A single switch using the upper end of $b$ has all of $Q_i$ above $J_i(b)$ on $b$, and likewise below. Call a bar *doubled* if both its ends are used by single switches.

*A doubled bar yields an unused end.* Let the single switches $i$ and $j$ use the lower and the upper end of $b$. Choose a third switch $l$ and a position $c$ of $b$ in $Q_l$. Then $c$ lies in $J_i(b)$ and in $J_j(b)$. On $b$ all of $Q_i$ is below $c$ and all of $Q_j$ above. They are joined through the poses with $i$ and $j$ on, so one of these has $b$ at $c$. It is not in $Q_j$, so turning $i$ off is illegal and some bar $d$ is at a position $q$ blocked by "$i$ off". Since $c$ lies in $J_i(b)$ we have $d\ne b$. Say $q$ is above $J_i(d)$. We claim that no switch uses the upper end of $d$. Switches $i$ and $j$ use only ends of $b$. Suppose another switch $e$ uses it at a position $a$. Then $a$ lies in $J_i(d)$, so $a<q$. The poses joining $Q_i$ to $Q_j$ all have $e$ off. On $d$ they form an interval which contains $q$ and meets $J_e(d)$. So nothing between $J_e(d)$ and $q$ is blocked by "$e$ off", but $a$ is.

*Different doubled bars yield different ends.* Let doubled bars $b$ and $b'$ both yield the upper end of $d$, through switches $i,i'$ and positions $q,q'$. The poses used for $b'$ have $i$ off, since $i$ uses only an end of $b$. On $d$ they form an interval which contains $q'$ and meets $J_i(d)$, and nothing in it is blocked by "$i$ off". As $q$ is blocked and lies above $J_i(d)$, we get $q'<q$. By symmetry $q<q'$.

*Count.* Let there be $s$ single switches, $D$ doubled bars and $U$ unused ends. We have shown $D\le U$. A bar that is not doubled has at most one end used by a single switch, so $s\le m+D$. All other switches use two ends or more. Therefore

$$2m\ \ge\ s+2(k-s)+U\ =\ 2k-s+U\ \ge\ 2k-m-D+U\ \ge\ 2k-m .\qquad\square$$

The proof uses the order of positions on a straight track. On a circle it fails, and so does the statement. A single hidden cam with three angles, each blocked by one switch while that switch is off, serves three switches.

## Try six switches

Six switches 1 to 6 are on or off. Four counters stand on four strips of four squares.

~~~text
 strip A   5  E  >  1
 strip B   6  E  <  2
 strip C   5  E  >  3
 strip D   6  E  <  4
~~~

A counter may stand on a number only while that switch is on, so a switch is locked while a counter stands on its number. A and B may not both stand on arrows. C and D may not both stand on arrows. A counter of A or B and a counter of C or D may not both stand on E. Move one counter by one square or turn one switch.

Start with only switch 1 on, A on 1, C on E, and B and D on their arrows. Finish with only switch 4 on. Six moves are enough, and there is just one way to do it. Turn on 4, D to 4, C to its arrow, B to E, A to its arrow, turn off 1. The [checker](../../lab/test_keep_one_in.py) confirms this.

## Reproduce

~~~console
python -B lab/pair_gates.py --press 3
python -B lab/pair_gates.py --press 6
python -B lab/test_pair_gates.py
~~~

The checker builds all poses for $k\le6$ from the studs and tests exactness directly. We ran the same test for $k\le9$. A SAT search found no machine for four switches with two hidden bars of at most four positions each, and found one with three hidden bars of 3, 3 and 4 positions, in agreement with the theorem.

## Scope

Both theorems are proved here by hand for every $k\ge3$. [Lean has checked both](pair_gates_lean.md), in the form of the theorem `least_hidden`. A second proof of the lower bound, which counts hosts and helpers, is in [keep one bar in](keep_one_in.md#hosts-and-helpers). The result counts hidden bars only. The least total travel is open, and so is the least number of hidden bars when they may have at most three positions. The argument needs switches with exactly two positions, since a switch with spare positions can take over the work of a hidden bar. It concerns rigid bars that collide in pairs on separate tracks. Without motion, one hidden variable with $k$ values already expresses this rule, and $k$ values are needed (after [Dechter 1990, Theorem 3](https://cdn.aaai.org/AAAI/1990/AAAI90-084.pdf)). The count here comes from also asking for connected hidden poses and every allowed move. It holds for hidden bars that each have their own fixed track. One cam with three angles replaces two bars for $k=3$, and [hidden pieces that ride across on switches or on each other](riding_pieces.md) need fewer. We searched work on constraints, mechanical computing and railway locking and found no earlier statement of the count. Nothing has been built.
