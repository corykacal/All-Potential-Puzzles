# Two fixed moves for any finite permutation table

Give the [compiler](../../lab/power_tape.py) any list $h_0,\ldots,h_{n-1}$ of permutations of $d$ letters, $n,d\ge1$. It returns two moves $X,Y$. With moves written in **traversal order**, define

$$
D(t)=X^t Y^t (XY)^{-t},\qquad W(t)=D(t)^2,\qquad t_i=3i+5.
$$

**Finite table theorem.** Move $W(t_i)$ performs $h_i$ on two designated copies of the letters and fixes every other slot. The same copies work for all entries. The construction uses $2d(6n+5)^2$ slots with only $8n$ marked sites and $8t_i$ elementary moves per query. Equivalently use six unary scans when $(XY)^{-1}$ is a preset command. Every equation between words in the outputs, including inverses, holds precisely when it holds for the requested permutations.

Use any faithful action of a finite group, for example its action on itself by right multiplication. Thus every finite group and any ordered list of its elements can be read with **the same arithmetic progression of repeat counts**. Programs for different lists change the two moves. No per-entry constants are needed. The [cyclic line](power_line.md) reduces the number of sites to nearly linear in the list length while increasing the largest address. The [periodic layout](power_period.md) handles every nonnegative query index, using the table again from the beginning after each period.

The second pass through $D$ matters. The [three-scan obstruction](run_marker.md#why-three-passes-cannot-suffice) rules out even three consecutive equally spaced successes followed by a failure at the next such length. Some special tables, such as [all of the alternating group on five letters](power_simple.md), work in three scans if we choose other repeat counts. The unrestricted three-scan question with free choice of addresses and a finite host remains open here.

## How to operate it

Draw a square grid of side $m=6n+5$ with opposite edges identified. East $E$ increases the first coordinate. North $N$ increases the second. A site holds $2d$ slots labeled $(j,0),(j,1)$, with home at $(0,0)$ on the grid. At certain sites there is a fixed matching of the labels. Its permutation is called the lamp. Unpaired labels stay put.

* $X$ applies the lamp on the current site and steps east.
* $Y$ steps northwest by $N-E$ with the label unchanged.
* $(XY)^{-1}$ steps south and then applies the lamp there.

The player can follow a single token to evaluate one image. To observe a whole permutation keep distinct counters in all slots or run the token from every starting slot. Reset by reversing the commands and inverting each one. These are exact instructions for an ideal permutation puzzle, with no routing or manufacture assumptions.

For each cycle of $h_i$ list its letters in cycle order, writing both copies of each in order before going on to the next. On this doubled cycle put the two reflections

$$a_i:j\mapsto-j,\qquad b_i:j\mapsto1-j$$

modulo its doubled length. The steps $a_i,b_i$ together advance by one. Repeating them advances by two, precisely the desired action on both copies.

At $s=t_i$ place the matching $a_i$ at the four corners of the unit square with northeast corner $L_s=(s,1)$. Similarly place $b_i$ with northeast corner $R_s=(0,s)$. All these squares are disjoint. No other sites have lamps. In particular the controls have a compact description even when the actual permutation rows are large.

## Why every other site resets

For each labeled northeast corner $c$ define two fields. Put its label at $c,c-N$ in $P$ and at $c,c-E$ in $Q$. Use identity everywhere else. The lamp at $k$ is

$$
P(k)^{-1}P(k+E)=Q(k)^{-1}Q(k+N).
$$

Indeed the first product gives the two columns of each square, the second gives its two rows. The squares are disjoint and the labels are involutions. Thus $X$ and $XY$ telescope along east and north moves, respectively. Each of $X,Y,XY$ has order exactly $m$. At any site $k$, $D(t)$ returns to that site with action

$$
P(k)^{-1}P(k+tE)Q(k+tN)^{-1}Q(k).
$$

Count the two outer factors together when both come from the same square at its northeast corner. The following is the entire list of possible starting sites that see a given square.

| Where the label is read | $L_s$ | $R_s$ |
|---|---|---|
| Start | $(s,1),(s,0),(s-1,1)$ | $(0,s),(0,s-1),(-1,s)$ |
| East endpoint | $(s-t,1),(s-t,0)$ | $(-t,s),(-t,s-1)$ |
| North endpoint | $(s,1-t),(s-1,1-t)$ | $(0,s-t),(-1,s-t)$ |

**There is exactly one collision.** At home the east endpoint reads $a_i$ and the north endpoint reads $b_i$ for $s=t=t_i$. To check exhaustiveness use signed integer coordinates. They all lie between $-3n-2$ and $3n+2$, so reducing modulo $m$ creates no new equality.

The east endpoint in the right column and north endpoint in the left column occupy separate regions $x\le-5,y\ge4$ and $x\ge4,y\le-4$. The remaining entries lie on the two strips $y\in\{0,1\}$ and $x\in\{0,-1\}$. Inside the horizontal strip the initial positive coordinates $s,s-1$ are nonzero modulo three, and the east endpoint coordinates $s-t$ are zero modulo three. The vertical strip has the same separation. Within each entry the listed coordinate determines the source and the step of three prevents overlap. The strips can meet only at the indicated home visits since both differences must be divisible by three.

Every nonhome action is therefore identity or a single involution. At home the action is $a_i b_i$. Squaring gives the theorem. This proof works at every side $m>6n+4$.

## A distinction between finite and infinite tables

The infinite integer grid also works, with all addresses $5,8,11,\ldots$ present at once. For any group generated by a countable list let it act on itself. The same doubling construction works on finite cycles and on orbits indexed by the integers. No effective choice of representatives is required for this existence argument. The endpoint proof involves only finitely many readings per query and never uses a last square.

Two algebraic consequences follow in the free group on $X,Y$.

1. The $W(t_i)$ freely generate a subgroup with the **congruence extension property**. Test first on a free group with these generator names. Then repeat for any quotient by a normal subgroup $K$. The resulting evaluation into permutations kills the ambient normal closure of $K$, and its restriction to the subgroup kills exactly $K$.
2. For a **finite** prefix, every normal subgroup of finite index in that prefix subgroup is its intersection with a finite-index normal subgroup of the ambient free group. Use the finite quotient itself as the desired table. Even imposing a common order $m>6n+4$ on the three scan bases is possible here. For an infinite prefix the analogous statement fails. A two-element quotient can assign the generators a nonperiodic bit sequence, but every finite pair of controls has periodic outputs as a function of $i$.

Compare the [three-power substitution theorem](power_relations.md). It needs no final squaring at its Sidon addresses. Those addresses are more widely spaced. Using the square gives linear growth in the index, best possible in order for distinct positive addresses.

## Replay and scope

~~~python
from lab.power_tape import compile_tape
kit = compile_tape([(1,0,2), (0,2,1)])
assert kit.addresses == (5,8) and kit.slots == 1734
assert [kit.run(5, i) for i in range(6)] == [2,3,0,1,4,5]
assert all(kit.run(8, i) == i for i in range(6, kit.slots))
~~~

Run `python -B lab/test_power_tape.py`. The [checks](../../lab/test_power_tape.py) materialize the two permutations, independently exponentiate them, and compare the entire returned permutation on every slot. They check all 36 products of the permutations on three letters, replay individual moves on two complete smaller devices, and test the reflections through degree seven. A single pass can still move auxiliary counters in the 1,734-slot example.

## Formal scope

[TapeSupport.lean](../../proofs/TapeSupport.lean) checks the full collision table over the integers and on a torus. Its named `torus_collision` uses side $6n+6$. The integer theorem and `box_injective` also apply to the compiler's slightly smaller $6n+5$. [TapeAction.lean](../../proofs/TapeAction.lean) proves the endpoint formula, constructs two involutions giving the requested action on doubled cycles, and proves faithful multiplication of the isolated outputs. Its `Reflection.readout` assumes the correct labels at home and cancellation elsewhere. [TapeReadout.lean](../../proofs/TapeReadout.lean) discharges the endpoint and support hypotheses for the exact compiler side and addresses. Its theorem `simultaneous` proves the full finite table result. See [both schedules](power_period.md#what-lean-proves). Run `python -B lab/check_station.py` to audit the named conclusions.

Galvin (1995) proved that two permutations of an infinite set read any countable list of permutations through fixed words. [Hyde and coauthors](https://arxiv.org/abs/1803.01377) state this and the theory of universal sequences that grew from it. Here the set is finite and its size is counted. [Bartholdi and Erschler](https://arxiv.org/pdf/1403.5584#page=2) recall the classical use of shifts and commutators in embeddings. [Mikaelian](https://arxiv.org/pdf/2002.09433#page=1) already gives universal words on two letters for countable presentations. Our question concerns the full finite permutation action, two repetitions of a common three-power word, fixed linear addresses and restoration of every other slot. The [four-pass program](run_universal.md#universal-quotient-and-witnesses) allows additional fixed words between scans. We make no claim of historical priority or physical testing.
