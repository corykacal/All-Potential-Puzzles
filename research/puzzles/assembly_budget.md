# Eight plaques

Turn over eight jigsaw plaques. Three empty seats suffice. Now try to change a left-to-right solution into a right-to-left one by exchanging neighboring moves. **Five empty seats are enough on every proper subboard. The intact puzzle needs six.** This remains true even if you insert detours or try continuously changing the way the pieces move.

The resource is space on the board. Count how many plaques are out of their seats **at the same time**. A plaque can stay off the board as long as you like. The two sweeps demonstrate a loop of arrangements that appears with three vacancies and disappears with six. Several panels can carry overlapping lifetimes on one shared allowance.

## Play at a table

Lay out eight two-sided counters on a grid.

~~~text
1  3  5  7
2  4  6  8
~~~

Start with all light faces up and finish with all dark. Occupied seats sharing an edge must agree. Diagonal contact is free. One stroke lifts one counter or puts a lifted counter back into its own seat with either face up. You may turn a loose counter over. Count it as out from the instant it leaves until it returns.

1. With at most **three** out, find a 16-stroke solution.
2. Write down one solution that places the dark faces in ascending order, and another in descending order. Try to turn the first script into the second by swapping adjacent strokes on different seats. Every intermediate script must work. You can also insert a move and its immediate undo or delete such a pair. Try **five** vacancies.
3. To see why the puzzle is deceptive, omit any one seat entirely. It has no contacts and costs no vacancy. Restrict both scripts to the remaining numbers and try again.

**Answer for the first game.** Minus lifts a plaque, plus places it dark.

~~~text
-1 -2 -3 +1 -4 +2 -5 +3 -6 +4 -7 +5 -8 +6 +7 +8
~~~

Replace each number $i$ by $9-i$ for the opposing sweep. Before the first dark placement its seat and all its neighbors must be clear, requiring at least three vacancies. Both scripts attain the bound.

## Why five fails even with detours

Call columns 1 and 2 the left half. Whenever the board goes from zero dark plaques to one, add one if that plaque is in the left half. On the reverse change from one dark plaque to zero, subtract one if it was in the left half. Count every such crossing, including on retries. The ascending script scores one and the descending script zero.

A move and its undo cancel. Exchanging two strokes preserves the score unless the swap can change which half supplies the first or last dark plaque. That would require a position with no dark plaque from which a dark placement in either half is immediately possible. Any pair of candidate seats on opposite halves together with their neighbors occupies at least six different seats. For example 3 and 5 need 1, 3, 4, 5, 6 and 7. Checking the sixteen pairs gives minimum six. All must be clear at once.

Thus five vacancies cannot change the score. The closed walk made of the ascending sweep followed by the **undo** of the descending sweep has score one. Repeating it gives arbitrarily many distinct scores.

### Why six works

For a set $S$ of dark placements let $N[S]$ contain those seats and their neighbors. Write $b(S)=|N[S]|-|S|$. A shortest script lifts each light plaque once and places each dark plaque once. Given just the placement order, lift only the still-seated light plaques required immediately before each placement. The resulting script needs

$$
1+\max_{S\text{ nonempty prefix}} b(S)
$$

vacancies. Indeed right before completing a prefix $S$ every member of $N[S]$ must have been lifted and only $|S|-1$ have returned.

All shortest scripts with that placement order can be joined under the same allowance. Postpone each unnecessarily early lift toward its first required placement. Passing another lift is harmless. Passing a placement that does not require this lift only reduces the intermediate vacancy count. Reorder simultaneous requirements freely.

To exchange two successive placements, do every lift needed for **both** before placing either. If $V$ is the prefix through the pair, this costs $b(V)+2$ vacancies. This is necessary for consecutive physical placements and sufficient, since the lift rearrangements just proved connect either side to its usual script.

Consider all orders obtained by repeatedly selecting either end of the remaining list 1 through 8. Any prefix is the union of an initial segment and a final segment. Each segment has at most two exterior neighbors, so $b\le4$. These orders connect by swapping successive opposite-end picks and changing the final choice when only two seats remain. To see connectivity, move a right pick to the end of the left/right choice string past the left picks that follow it, then change it to left. Repeat. The last remaining seat takes no choice. The cost of every exchange is at most six.

If the editor may change just the order of placements and replan all lifts without exhibiting a legal exchange of physical strokes, **five** suffice by the same construction. Four fail because changing the first placement across the halves would require a prefix of two placements with $|N[V]|\ge6$, hence at least five vacancies before the second placement. The cheaper editor misses an actual obstruction.

### Every deletion passes

Delete the indicated seat, start with the remaining seven numbers ascending and swap the placements in positions $i,i+1$ for each digit $i$ in the corresponding row. Count positions from one. Use the paired lift rule above to perform each swap.

| Missing seat | Positions to swap |
|---:|---|
| 1 | 123214323543212654321 |
| 2 | 121321432543212654321 |
| 3 or 4 | 121321432154321654321 |

Each script ends in descending order and uses at most five vacancies. For seat $9-i$ reflect the script for $i$ through the board center and read the swaps backward. Deleting more seats preserves legality and turns a swap involving a deleted stroke into no change. This proves the claim for all 254 proper nonempty subboards.

## A rigid realization and its motion model

Use one plaque shape, with different faces marked light and dark. Lift straight up from a vertical peg, tip through a right angle about a diagonal to park it upright, then continue over the same diagonal and lower it to seat the other face. The new challenge is to fit **every combination of simultaneous permitted movements** and exclude cheaper shortcuts. Here is a nominal design in millimeters.

Use a 32 mm grid and thickness 1.2 mm. Center local coordinates at each seat. Define $f$ even, linear between the following points, and zero beyond 12.

| Distance from center in mm | 0 | 1 | 7 | 9 | 12 |
|---|---:|---:|---:|---:|---:|
| $f(s)$ in mm | 3 | 3 | −3 | −3 | 0 |

For sign $\sigma=+1$ on the light face and $-1$ on the dark face, the outer footprint is

$$
|x-\sigma f(y)|\le15,\qquad |y+\sigma f(x)|\le15.
$$

Extrude the light silhouette. Turning it over about $x=y$ exchanges $x,y$, giving precisely the dark silhouette. Use an off-center or centered keyed through-hole symmetric about that diagonal, for example a small isosceles triangle pointing along it with all vertices within 4 mm of the center. A matching vertical post with a little clearance locates the two faces. Use a 2 mm post height. Define registration by the exact seat and facing marks in the model.

**Contact.** At a horizontal seam like faces have a 2 mm horizontal gap at equal ordinate. Because $f$ has slope of magnitude at most one, the Euclidean distance is at least $2/\sqrt{2}$ mm, even at different ordinates. The vertical argument is identical. Opposite faces have an overlap of 4 mm at the appropriate positive or negative peak, well away from the central hole. For diagonal neighbors a distance below $2/\sqrt 2$ would require both coordinates of each candidate point to exceed $32-18-2/\sqrt2>12$ in magnitude. There the sides are flat and each coordinate gap is at least 2. More distant seats are clear.

**Tip clearance.** Raise the midplane to 32 mm before turning, enough to clear the post since even the bounding square has half-diagonal below 26 mm. Every section of the filled footprint perpendicular to the pivot diagonal is an interval meeting the diagonal. To check this write $x=s+v,y=s-v$. The first signed expression inside the absolute value is nondecreasing in $v$, the second nonincreasing. At $v=0$ both fit when $|s|\le15$, since $|f(s)|\le15-|s|$ there. Outside that range no $v$ satisfies both. Tipping to vertical scales $v$ toward zero in horizontal projection. Thus on each side of the turn the projected midplane lies inside the corresponding footprint. At vertical it lies inside **both**. The through-hole only removes material. Thickness enlarges either projection by at most 0.6 mm. Two such enlargements total 1.2 mm, less than the guaranteed separation.

### Why a continuous shortcut cannot erase the loop

Give each seat a coordinate in $[-1,1]$ from light through parked at zero to dark. At most $K$ coordinates may be off their endpoints. Nonzero adjacent signs must agree. The result $X_K$ is a cubical complex. Its vertices are the registered three-state boards. Edges are strokes, and squares are legal independent strokes in either order. A square is allowed only if all four corners respect the vacancy limit. Cubes of higher dimension work the same way. The lift and tip construction maps this entire space continuously into configurations of rigid plaques. The simultaneous motions are clear by the projection calculation.

Conversely allow arbitrary collision-free detours of the labeled plaques, with each plaque assigned to its own seat. The allowance still counts all plaques away from their two exact home poses. Choose small disjoint pose neighborhoods of those two poses for each plaque. At incompatible neighboring homes the solids overlap with positive volume, so the neighborhoods can be small enough that those incompatible near poses cannot coexist. On the rigid configuration space assign each coordinate its home sign times a continuous weight tapering from one at the home pose to zero at the neighborhood boundary, and zero elsewhere. For example use a linear falloff in a metric combining position and orientation.

This maps every affordable rigid motion continuously into $X_K$. Exact home poses stay endpoints. Choose the neighborhoods small enough that each prescribed arm of the lift and tip meets only its own home neighborhood. On $X_K$ the round trip retains every endpoint and either retains a coordinate's sign or sends it to zero. Straight interpolation back to the original coordinates stays in the same cube. This proves a retraction up to homotopy, compatible with all allowances.

The integer score above assigns opposite numbers to reversed edges and sums to zero on every square boundary. It therefore evaluates on continuous loops in $X_K$ through first homology. A continuous contraction in rigid pose space would project to a contraction there. Conversely the six-vacancy exchanges lift to a continuous deformation using the prescribed motions. The argument concerns peak unseated count with fixed endpoints. It allows simultaneous motion and arbitrary time. It gives no claim that every possible off-board motion is represented by the edge scripts.

## The entire small census

Use the [independent enumerator](../../lab/test_assembly_budget.py) with `py -3 -B lab/test_assembly_budget.py`. It enumerates ternary seat words, tests actual neighbor signs, joins by one lift in either direction and adds a square for every pair of lifts that can coexist. The table counts **all** legal registered boards, including components not reachable from the light start. The final column is the dimension of first homology over the two-element field.

| Vacancies | Boards | Edges | Components | Independent loops |
|---:|---:|---:|---:|---:|
| 0 | 2 | 0 | 2 | 0 |
| 1 | 18 | 16 | 2 | 0 |
| 2 | 90 | 128 | 18 | 0 |
| 3 | 282 | 560 | 9 | 7 |
| 4 | 584 | 1,520 | 13 | 9 |
| 5 | 824 | 2,728 | 1 | 37 |
| 6 | 916 | 3,448 | 1 | 0 |
| 7 | 932 | 3,632 | 1 | 0 |
| 8 | 933 | 3,648 | 1 | 0 |

The complete first-homology intervals of $X_K$ over this field are **six $[3,4)$, one $[3,6)$, eight $[4,5)$ and thirty-six $[5,6)$**. The two sweeps generate the unique class born at three that survives to five. Each proper subboard at five is connected and has zero first homology over this field. Only the explicit scripts prove the stronger deformation claim for the two particular sweeps.

To distinguish persistence from independent counts at each allowance, order edges by first appearance. Reduce the square boundaries with largest edge as pivot. For an earlier allowance $i$ and later allowance $j$, count the pivots through $j$ lying in the edge prefix for $i$. Their reduced columns span exactly the later boundaries supported on that prefix, since larger distinct pivots cannot cancel in a nonempty sum. Subtract this count from $E_i-V_i+C_i$ to obtain the rank of the image from $i$ to $j$. The tests compare every such rank with the displayed intervals and replay the swap scripts separately.

## Long rectangular panels

**Theorem.** Use $m$ rows and $n\ge4m+3$ columns. Order the plaques by columns, top to bottom. A sweep and its reverse placement order need $m+1$ vacancies. To connect the two by replanning lifts after each adjacent placement swap takes exactly $2m+1$. To connect the actual scripts by exchanges, even with detours, or deform the physical sweeps continuously takes exactly $2m+2$. The length condition is sufficient. The shorter eight-plaque example was proved separately.

**Upper bounds.** Any prefix of the column order has exterior boundary at most $m$. If the last column has $a$ selected rows, at most $m-a$ exterior neighbors occur in that column and $a$ in the next. The other end obeys the same estimate. The two-ended order argument therefore gives all three upper bounds.

**A stable direction test.** Call a selected set $V$ regular if $b(V)\le2m-1$. Call a column full if contained in $V$ and clear if disjoint from $N[V]$. Every other column contributes at least one exterior neighbor. Set

$$
t=2m(m-1)+1.
$$

A regular set of size $t+1$ contains at least two full columns. With at most one it would have size at most $m+(2m-1)(m-1)=t$. It has at least four clear columns. Otherwise its complement has size at most $m(2m-1+3)$, less than $mn-t-1$ under the length assumption.

All full columns must precede all clear columns or vice versa. A full, clear, full pattern or a clear, full, clear pattern forces two distinct exterior neighbors in each row, contradicting regularity. In the first pattern the central clear column cannot itself be an exterior neighbor, so the two witnesses really are distinct.

Assign a sign to a $t$-set $U$ by extending it by one seat to any regular $V$. Give it one for full columns on the left and zero for full columns on the right. Use zero when no such extension exists. The sign is well defined. Two extensions share at least one full column because removing the added seat destroys at most one. They share a clear column because one newly selected seat can spoil at most three of the other extension's clear columns.

**The count.** On entering exactly $t$ dark plaques from $t-1$, add the sign of the new set. Subtract it in the opposite direction. The two sweeps score one and zero since their next prefixes are regular. No play reaches this crossing with $m$ or fewer vacancies. A $t$-set just entered would then have $b\le m-1$. It must have both a full and a clear column, since otherwise its size or its complement is at most $m(m-1)$. Each row then contributes an exterior neighbor, a contradiction.

During a square exchange, only a square ranging from $t-1$ to $t+1$ dark plaques can compare different $t$-sets at these crossings. If $K\le2m+1$, its top set $V$ has $b(V)\le K-2$ because both placements must be possible from the lower corner. It is a common regular extension. Hence the scores agree. Squares changing just one dark coordinate, or with the same $t$-set at their top, cancel directly. This proves the lower bound against all deformations. For the cheaper placement editor with $K\le2m$, the prefix through both placements still has $b(V)\le K-1$, again regular. This proves the remaining lower bound.

## Overlapping lifetimes on one fixture

Request any finite list of positive-length rational intervals $[s_i,t_i)$ with $s_i\ge0$. Multiply by a common integer to make all endpoints integral and every width $w_i=t_i-s_i$ at least two. Use these scaled units. Put $C=\max_i w_i$.

Give panel $i$ height $m_i=w_i-1$ and length $4m_i+3$. Stack $C+s_i-w_i$ removable covers over it. All panels begin light and closed. A cover away from its seat uses one allowance unit, as does a plaque. A panel must have every cover off while any plaque is unseated. This is a declared access rule, implementable for hand trials with a stack of labeled sheets. Space the panels apart. Use global allowance $C+e$.

Open one panel, perform its sweep loop and close it again. The loop first fits at $e=s_i$ and contracts at $e=t_i$. Other panels cannot help. Project onto the selected panel, ignoring the covers and all other pieces. Whenever that panel moves its available vacancy count is at most $e+w_i-s_i$. Below zero only the seated state is possible. The direction count gives one on the selected loop and zero on all others, and gives zero on every earlier play below its birth threshold.

Consequently these loops and counts exhibit the requested intervals as a **direct summand of integral first homology**, compatible with increasing allowances. Include each surviving generator by its same loop and recover its coefficient by its count. At death use the explicit contraction and discard its count. There may be other loops. If variable accounting weights are acceptable, an eight-plaque panel can instead charge $w_i/3$ per unseated plaque and retain the same cover charge. The unweighted construction needs no fractional prices.

### The order of two loops is itself a puzzle

Use three eight-plaque panels A, B and C with zero, one and two covers respectively. Charge all pieces one unit. The three loops live at total allowances $[3,6)$, $[4,7)$ and $[5,8)$. At five vacancies, perform A's loop, then B's loop, then undo A's loop and undo B's loop. Every signed total is zero. **Can the whole performance shrink to standing still?** At five it cannot. At six it can, since both traversals of A can be contracted and the two B traversals then cancel. C still carries a separate loop.

In fact the surviving loops generate a **free group** that splits off the full fundamental group. Write $A_i$ and $B_i$ for total birth and death allowances, including covers. Each counting edge in panel $i$ needs at least $A_i$ units, by the proof excluding that crossing below birth. Also $B_i\le2A_i$. If two panels are still alive at allowance $K$, then

$$
K<\min(B_i,B_j)\le 2\min(A_i,A_j)\le A_i+A_j.
$$

Project onto the plaque coordinates with all panels together. Charge a panel its cover count whenever any of its plaques is away from home, plus the charge for the unseated plaques. This projection stays within the shared allowance. Its target is cubical because the corner where all moving plaques are out is the most expensive point of each cube.

Read one letter for each surviving panel's positive counting edge and its inverse for a negative one. Ignore all other edges. A square inside one panel reads the identity by the signed count. A square across two panels can never have counted edges in both, since the corner with both plaques out would need at least $A_i+A_j$ units. Each square therefore reads the identity as a word after cancellation. The edge reading defines a homomorphism on the fundamental group since square boundaries and immediate reversals generate the relations. Compose with the projection for arbitrary rigid detours. The chosen physical loops return their individual letters. Thus any reduced nonempty word of live loops survives. Raising the allowance deletes the letters of expired panels, while newly born letters could not have appeared earlier. The splitting preserves these changes as well.

The measured object here is the space of **arrangements** filtered by simultaneous vacancies. Its loop separates entire plays with fixed endpoints. [Slider Stack](../spaces/slider_stack.md) and the [continuous chamber](../universal/universal_sublevels.md) study spaces of timed plays filtered by total travel. [Assembly Memory](../tilt/assembly_memory.md) prices turning a handed-over ring by strokes. The three budget conventions support different conclusions.

## Precedents and limits

[GB2370001A](https://patents.google.com/patent/GB2370001A/en) describes identical tessellating interlocking pieces. The seated sign rule is the two-species Widom–Rowlinson lattice model. [Zocca, equation 6 and Theorem 3.1](https://arxiv.org/pdf/1701.09185#page=5) already gives the open-grid vacancy barrier of the shorter side plus one. [Ghrist and Peterson](https://www2.math.upenn.edu/~ghrist/preprints/statecpx.pdf) develop cubical state spaces for independent local motions. [Zomorodian and Carlsson](https://geometry.stanford.edu/paper/zc-cph-04/zc-cph-04.pdf) develop computation of persistent homology over fields. The proposed contribution combines the higher threshold for deforming sweeps, its local failures, overlapping intervals and a specific rigid-body realization. Priority is unestablished.

The outline and through-hole can be cut from flat sheet or printed flat without support. Before fabricating a full board, test a pair in both facings, diagonal tipping, keyed clearance, stiffness and the parked grip. The proposed thickness leaves a small simultaneous clearance margin. The proofs assume ideal rigid parts, exact endpoint registration and no extra interference from hands or holders. For the script challenge, park detached pieces beside the board. Upright support is needed only to demonstrate the prescribed continuous motions. No physical trial has been run.
