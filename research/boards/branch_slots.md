# How many ways back does an erased move need?

A display has four readings. The first button resets every reading to 0. The second resets every reading to 1. A reversible mechanism must remember which way it came. Suppose each button can have several alternative paths, and several positions can show the same reading. **Two paths per button never suffice**, however many extra positions we provide. Three paths need six positions. Four need only four. Giving two paths to one and three to the other needs twelve.

This is a visible-state version of a problem in the energy complexity of automata. [Kıyak and Say, Theorems 4–5](https://arxiv.org/pdf/2204.06025#page=11) already prove the sharp alphabet-size-plus-one bound for languages. Their equation (3) uses the same state copies and incoming capacities. [Lavado, Pighizzini and Prigioniero](https://air.unimi.it/bitstream/2434/422070/2/reversibleDCFSfinal.pdf#page=4) discuss the one-path obstruction and making copies of strongly connected components. Here we retain every named state, allow individual branch budgets and determine the exact worst cost of the copies, including all partial sums of the largest multiplicities. Historical priority of these refinements remains unverified.

## The contract

There are $n\ge1$ readings and $k\ge1$ directed commands. Each command $a$ is a partial function $f_a$ of the reading. Every reading $v$ gets a positive integer number $m_v$ of distinct physical seats. A seat has just one reading. The $b_a\ge1$ forward branches of command $a$ are partial injections on seats. At **every** seat over a reading where the command is defined exactly one branch works and takes the player to a seat with the right new reading. Otherwise no forward branch of that command works.

A path and its inverse form one rectangle in the [shared plate](../universal/lane_plate.md). At a seat the player may have to try more than one branch. The player can also move backward. We count completed forward commands for a directed task. A signed task includes the actual inverse branches and can admit shortcuts. Reverse possibilities can depend on the seat even when the reading agrees. This contract does not implement an irreversible lock or promise that a player unaware of the seat can select a successful branch on the first try.

## Exact test for one system

For each $a,w$ put $L_{aw}=\sum_{v:f_a(v)=w}m_v$. The necessary and sufficient inequalities are
$$L_{aw}\le b_a m_w.$$
Every arrival uses a distinct pair (branch, target seat). Conversely distribute all arrivals injectively among those pairs, separately for each command and target reading. This is the entire construction. Removing surplus legal branches from a variant with at least one allowed forward choice also yields such a system.

Start at all ones. Replace every count simultaneously by
$$m'_w=\max\left(1,\max_a\lceil L_{aw}/b_a\rceil\right).$$
The map is monotone. Its iterates increase weakly and stay below every feasible assignment. A finite assignment exists exactly when they stabilize, in which case they give the unique componentwise minimum. To test a fixed cost ceiling stop as soon as the sum exceeds it.

Unbounded feasibility is a rational linear program using $m_v\ge1$. A feasible real system has a rational solution, and clearing denominators gives integer counts. Equivalently a certificate of impossibility is an array of nonnegative integer weights $z_{aw}$ with
$$\sum_{a:v\in\operatorname{dom}f_a}z_{a,f_a(v)}\ge\sum_a b_a z_{av}$$
for every $v$, strict somewhere. Multiply by $m_v$ and sum to see the contradiction. Conversely apply Farkas' lemma to the capacity inequalities and $-m_v\le-1$. The multipliers on the latter are the nonnegative differences above, with positive sum. Clear denominators.

## Exact worst case with unequal widths

Sort the widths $b_1\le\dots\le b_k$. Put $r=\min(n,k)$ and $\rho=\sum_{i=1}^r 1/b_i$. Every table is feasible exactly when
$$\rho<1\qquad\text{or}\qquad\rho=1\ \text{and}\ r=n.$$
Whenever feasible universally, the largest minimum number of seats is the least integer $S\ge n$ with
$$n-r+\sum_{i=1}^r\lceil S/b_i\rceil\le S.$$
At the equality boundary $\rho=1,r=n$ this is the least common multiple of the $r$ widths.

**Proof.** Given current total $S$, select any $\ell$ output readings. For each selected $w$ with $m'_w>1$, choose one command attaining that maximum. Among those assigned to one command $a$ the input fibers are disjoint. Consequently their total increment over the baseline one is at most
$$\sum_{w\text{ assigned to }a}\left\lfloor(L_{aw}-1)/b_a\right\rfloor\le\left\lfloor(S-1)/b_a\right\rfloor.$$
At most $\min(\ell,k)$ commands contribute. The sum of the $\ell$ largest next counts is therefore bounded by
$$\ell+\sum_{i=1}^{\min(\ell,k)}\left\lfloor(S-1)/b_i\right\rfloor.$$

Make the first $r$ commands constant with distinct destinations. Extra commands can duplicate the first one since their widths are no smaller. This table attains every displayed upper bound simultaneously at every step. The bounds are increasing in $S$, so induction from all ones proves that its successive vectors weakly majorize those of every other table. This also proves the assertion for any fixed partial sum at the least solution.

For the constant table the total evolves by equality at $\ell=n$. Its iteration stabilizes exactly when bounded above by an integer satisfying the displayed scalar inequality, and attains the least such integer. Necessarily $S\ge n-r+\rho S$. For $\rho<1$ a sufficiently large integer works, since rounding contributes less than $r$. For $\rho=1$ we need $n=r$ and no rounding loss, exactly divisibility by every width. A common multiple has size at least $r$ because its quotients by the widths are positive integers summing to it.

## Equal widths

With $b$ branches per command, the universal minimum width is $\min(n,k+1)$. When $b\ge n$ no extra seats are needed. For $k<b<n$ the sharp maximum minimum is
$$n-k+k\left\lceil\frac{n-k}{b-k}\right\rceil.$$
Indeed the least scalar solution must satisfy equality by iteration. Write $t=\lceil S/b\rceil$ there. Then $S=n-k+kt$ and $t\ge(n-k)/(b-k)$. Taking the least such integer $t$ meets the scalar inequality and hence attains the minimum.

For a single win bit, two named states may have identical futures. The [minimal automaton result](branch_dfa.md) gives the exact threshold when only those futures must be preserved.

## Replay

For the opening puzzle the two constants attain the bound. At widths $(2,3)$ we need at least twelve seats since $S\ge2+5S/6$, and the vector $(6,4,1,1)$ works. For a boundary example take three constants on three states with widths $(2,3,6)$. Six seats suffice. A fourth state makes every finite size impossible if the commands remain constant.

Run `python -B lab/branch_slots.py` and `python -B -m unittest lab.test_branch_slots`. The [compiler](../../lab/branch_slots.py) returns the visible reading per seat, the actual reversible branches and [plate tracks](../../lab/lane_plate.py). For nonuniversal widths supply an explicit seat budget. The implementation uses the increasing counts, so failure within a budget alone cannot prove unbounded impossibility.

The [tests](../../lab/test_branch_slots.py) compare 729 two-command tables on three readings at each of three width vectors with direct enumeration through six seats. They exercise the unequal-width threshold on constant tables and recover physical branch readings from coordinates for two four-reading examples. No physical trial has been conducted.

## Formal boundary

[BranchSlots.lean](../../proofs/BranchSlots.lean) proves `works_iff` for valid tables, including explicit partial injections, their domain and inverse uniqueness. It proves least counts, the worst-case partial sums (`majorizes` and `majorizes_least`), the exact budget and width tests (`sharp_budget` and `sharp_width`), the boundary and equal-width formulas, and the twelve-seat example. The rational slope is compared by a common denominator. The linear dual, physical implementation, Python runtime and the semantics of observing reverse choices are separate arguments.
