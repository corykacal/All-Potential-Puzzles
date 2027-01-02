# or_bars, progress (delete when the finished note replaces it)

Definitions. A **frame** on k >= 2 bars: bar i has m_i >= 1 off positions 0..m_i-1 (top = m_i-1), studs are pairs of off positions of different bars, and
(W1) every choice of one off position per bar contains a stud; (W2) for each bar i there is a nonempty step-connected set C_i of stud-free poses of the other k-1
bars in which every other bar reaches its top. Every exact lock for "at least one of k", with any on parts and studs on them, gives a frame (take for C_i the poses
with only i on, forget i; top of j is reached because j can be switched on). So least total g(k) of a frame <= f(k). The existing checker
`possible_without_hidden_bars` tests exactly frames, so the computed table is a table of g as well.

Lemma A (bar x with 2 off positions). Replace x by studs (p,q) whenever p meets x=0 and q meets x=1; a p meeting both is made unusable (stud to all of one other bar).
Result is a frame on k-1 bars, same tracks, total -2 (k >= 3). Proof: sets C_i project.
Lemma B (bar x with 1 off position a, k >= 3). In every C_i, i != x, x stands at a, so no neighbour b of a occurs in C_i. Bar j's positions in C_i form an interval
containing the top, so they lie above b. Delete x and, on each bar, everything up to its highest neighbour of a. Result is a frame on k-1 bars. At least one
neighbour exists, else C_x extends to an all-off pose. Total falls by >= 2.
Consequence: g(k) >= min(g(k-1)+2, 3k). With g(7)=16 (computed): f(k) >= 2k+2 for k >= 7; by hand alone f(k) >= 2k-2.   STATUS written, to be put in Lean.

Structure idea for more than 2k+O(1): 2-position bars carry a 2-SAT implication graph D between the positions of the long bars. For a 2-bar i let U_i, T_i be the long positions
that force it / are refused by it. Chains: along a directed chain T strictly drops (top = forced value) or U strictly grows, so chain length <= M (sum of long tracks).
With two long bars all needed 2-bars form one chain (planarity), so k <= excess + 6 about. Draft. With more long bars, antichains are the open point.
Antichain model (2-bars touch only long bars), SAT by anti.py, walks of 8 rounds: long (3,3): max 2 two-bars; (4,4): 2; (3,3,3): at least 4.
SAT walk search (walk.py) finds seven bars 2^5 3^2 in 20 s. Refuted for 6-7 rounds only: 2^5+3, 1 2^4 3, 1 2^4 3 3, 1 2^5 4.
Not decided: 2^6 3 3 and 2^7 4 (eight bars, 18).

## For or_bars_b: a construction idea that would make the limit 2 (draft, not yet checked by program; take it or leave it, I keep testing it)
n = q^2 two-position bars, one per point i of a 3-net (points (x,y) in Z_q^2, three parallel classes a=1,2,3 with line values v_a(i) = x, y, x+y), and only SIX long bars
U1,U2,U3,T1,T2,T3 with O(q) positions each. So total = 2k + O(sqrt k), if it works.
* Bar x_i is pushed up by U_a at value v_a(i) in a "hold" status and pushed down by T_b at value v_b(i) in a hold status. So U_a(v) hold and T_b(w) hold collide for a != b
  always, through exactly one 2-bar (the point on both lines), and for a = b iff v = w.
* A phase is (S;R), S,R nonempty disjoint subsets of {1,2,3}: U_a holds for a in S, T_b holds for b in R. The 12 phases form a cycle, neighbours differ in one hold.
* Each long bar's track is a row of q blocks (one per value), each block runs through a path of phases. Long bars may only stand at phases differing by <= 1 (direct studs),
  except that bar z may be anywhere ("wild") while all the others stand at a fixed phase w_z. For U1 take w = (S without 1 ; {1}), for T1 take w = ({1} ; R without 1).
  All w_z are far apart on the path and in plateaus.
* All-off is dead: case check says either all phases agree up to 1 (then somebody in U and somebody in T holds) or all but one bar z stand near w_z (same conclusion).
* With x_i missing, all long bars stand at the values of i, walk through the phases, and at w_z bar z sweeps to its top. So every bar reaches its top.
* Not done: the sets C_z for the six long bars; and a *frame* (see above) is not yet an exact lock, since stray poses (e.g. an idle long bar at a wrong value) may be disconnected.
Without connectivity the idea is easy: three long bars A,B,C, all position pairs of them collide except top-vs-rest; then n = m^2 two-bars.
