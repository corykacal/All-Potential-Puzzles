# hidden_three_b: progress (working file)

Uses the companion note's lemmas L1, L2 (hidden_three_progress.md). h(k) = least number of hidden bars with at most three places.

## Finding 1 (written sketch, brute force test pending): h(k) <= k + O(sqrt(k log k)), so h(k)/k -> 1
The guess 2k-4 fails for large k, and so does any bound (1+c)k.
Construction. G bipartite graph with sides C, L, edges coloured; colour i = star (c_i, S_i), S_i a set of >= 2 leaves of c_i, all edges coloured.
Two tokens A, B. Each token has an up/down bar for every c in C and every x in L. Inside a token up c and up x collide when cx is not an edge.
A flag in {A,B}. Flag = A forces: some c of A is up, some x of A is up (two OR locks with |C|+1 and |L|+1 inputs); same for B.
Switch i gets one three-place bar near, far, N: near collides with up c_i (A and B), far collides with up x in S_i (A and B), N needs switch i on.
All two-place bars are eliminated, so the number of hidden bars is k + 2h(|C|+1) + 2h(|L|+1) <= k + 4(|C|+|L|) - 8.
All off impossible: the flagged token has up c, up x, adjacent, so the colour of cx is jammed.
Connected for every nonempty Y: shrink to one flagged edge; same colour i: put the other token on c_i, x' ; colours i, j: token B on c_j, y with
 y not adjacent to c_i, x not adjacent to c_j. Needs S_i not inside N(c_j). OK if G has no 4-cycle and |S_i| >= 2 (projective plane: k ~ s^3/2, |C|+|L| ~ 2s^2),
 or random half-density G with |S_i| = 3 log n: k ~ n^2/(6 log n).
## Next: brute force check, lower bound k + c sqrt(k) (pairs of helper places), same idea for off positions f(k) ~ 2k in or_bars.
## Checked (computed)
lab/hidden_three_tokens.py builds the whole machine (count k + 4(|C|+|L|) - 8, all three-place bars) and tests exactness from the contact list. No fault for
plans with (k, hidden) = (3,15), (2,14). Plane of order 31: k = 15888 with 23824 hidden bars, ratio 1.50. So 2k-4 is false for large k.
Near place of the switch bar must touch the leaves or the centre, either works.
## Lower bound idea (written sketch): with L1/L2 of hidden_three and z helpers, k = O(z^3) by dominators of the implication graph, so h(k) >= k + c k^(1/3). Want sqrt.
## Finding 2 (written sketch, check running): h(k) <= k + O(sqrt k), no logarithm, no field needed
Points i=(x,y) in Z_q^2 are the switches, k=q^2 (or any subset). Three classes of lines: v_1=x, v_2=y, v_3=x+y. Six registers U_1,U_2,U_3,T_1,T_2,T_3, each with q up/down bars.
Switch bar of i: near collides with up U_a(v_a(i)), a=1,2,3; far collides with up T_b(v_b(i)), b=1,2,3; N needs switch i.
Only other rule W: there are a != b with U_a and T_b not empty. So U_a(v),T_b(w) up, a != b, jam exactly the one switch on both lines; U_a(v),T_a(w) jam nothing if v != w
(and a whole line if v = w). All off is impossible. i -> i': choose two classes a,b in which i,i' differ. State (U_a(i),T_b(i)); raise T_a(i'), raise U_b(i'): cross pairs are of equal
class and different value, harmless. Jammed: only i, then i and i'. Lower the old pair. For one i the phases (S;R), S,R disjoint nonempty, form a 12-cycle.
Count: six conditional locks with q inputs (2q-2 three-place bars each, or h(q+1) each), plus at most 16 bars for the rule on six bits: h(q^2) <= q^2 + 6h(q+1) + 16.
(The net of three classes is also in the draft of or_bars for off positions.)
