# hidden_three: progress (working file, delete when the note replaces it)

Question: k plain switches, rule "at least one is on", hidden bars with at most three places, pair contacts. h(k) = least number of hidden bars.

## Form used
By research/bars/keep_one_in.md ("Demands of one kind") a place of a hidden bar only has a set of switches it *demands* on. For a set Y of switches
M_Y = legal hidden positions that demand only switches of Y. Exact means: M_empty is empty, M_Y is nonempty and connected for every nonempty Y.
A bar with two places can be eliminated (or_bars.md), so in a least machine every bar has three usable places.
deg(i) = number of hidden bars with a place that demands i.

## Lemmas (written)
L1 (turn a switch off). h(k-1) <= h(k) - deg(i) for every i, k >= 3. Keep i off: every bar with a place that demands i loses a place. If it loses an end, two
   places stay and the bar is eliminated. If it loses only the middle, the positions M_Y, Y = all but i, stay on one side, so one place stays.
L2 (own bars). Let k >= 3 and deg(i) = 1 for all i. Then no bar demands two switches. Proof: let b demand i and j. M_i has b at a place demanding {i},
   M_j at a place demanding {j}. A third switch l is demanded only on one bar. If that is b too, the middle one e of the three places separates M_Y for Y = all but e.
   Otherwise M_l has b at a place q with no demand. q lies between the other two (else M_Y, Y = all but the middle one, is cut). M_{ij} joins M_i to M_j, so b passes q, and there
   nobody demands i or j. So the demand is empty, impossible.
L3 (gluing) h(k1+k2-2) <= h(k1)+h(k2): a two-place hidden y splits the clause, then y is eliminated. So h(k) <= h(k-1)+2 as h(3)=2.
THEOREM. h(k) = min( h(k-1)+2 , v(k) ) for k >= 4, where v(k) >= k is the least number of three-place bars when every switch has its own bar and is demanded
   only there. So v(k) = k + (hidden three-place bars needed behind k visible bars with at most two off places each).
   Consequence: h(3)=2, h(4)=4 by hand, h(5)=6 (v(5)=5 is the case "five bars with two off places", excluded by the finite search in or_bars.md), h(k) <= 2k-4,
   h(k) >= k+1 for k >= 5.

## Computed (SAT with lazy connectivity cuts, lab/hidden_three_sat.py)
h(4) > 3 and h(5) > 4, h(6) > 4 directly with all host patterns. v(5)=6.
Six visible bars with one hidden, one visible bar having only one off place: impossible (on places free of contacts).

## Open now
Is v(6) = 8 or 7? Is v(7) <= 9? f(7)=16 < 3*7-4 in or_bars.md warns that 2k-4 may fail from k=7 on. Guess 2k-4 is unproved.

## Update: h(6) = 7 (so 2k-4 is NOT the answer)
SAT found an exact machine with six switches and seven hidden bars with three places (six own bars 0..5: places 0, 1 and top N, which its own switch blocks while off; one more bar 6).
Contacts (bar,place)-(bar,place): 0.1-1.1, 0.0-2.0, 0.0-5.0, 1.0-4.0, 1.0-5.0, 2.0-3.0, 2.1-6.1, 3.1-4.1, 3.0-6.0, 4.0-6.0, 5.0-6.0, 5.1-6.2. 
Checked with faults() of lab/test_pair_gates.py (no faults). Lower bound: h(6) >= min(h(5)+2, v(6)) = min(8, >=7).
Strong valid constraint for the search ("exits"): for all y != z there is a legal position with only y at N and z at its top off place.
Table: k = 3 4 5 6 : h = 2 4 6 7.   h(7) is 8 or 9 (8 iff seven own bars and one more bar can do it).
