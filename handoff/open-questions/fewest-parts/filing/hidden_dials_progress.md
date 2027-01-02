# hidden dials, progress (slug hidden_dials)

Model. Each place p of a hidden part has a set D(p) of switches that must be on. A hidden pose is legal when its parts do not collide. Its demand is the
union of the D(p). M_Y = legal hidden poses with demand inside Y. The machine is exact for "at least one of k on" iff no legal pose has empty demand and
M_Y is nonempty and connected for every nonempty Y. (Blocking by "on" can be dropped as in keep_one_in.md.)
A straight bar is a dial with a blocked place. d(k) = least number of hidden parts, K(m) = most switches for m parts.

## Lemmas
L1 (one part on any track graph G) serves k switches iff K_k is a minor of G. Path 2, cycle 3. Two parts: K_k is a minor of the grid on the torus, so k<=7.
   Proof: the M_i are disjoint connected sets, M_ij \ (M_i u M_j) are disjoint for different pairs and join M_i to M_j. [written]
L2 A part *serves* a group g if in some pose of M_g it stands on a place with a demand. For k>=4 no dial serves three disjoint groups g1,g2,g3.
   Proof: places p1,p2,p3, choose e_i in D(p_i). Fourth switch e, place y of the dial in M_{e}. y is not p_i since e_i is not in {e}. Say y lies on the arc between
   p1 and p2 that avoids p3. A path in M_{g3+e} takes the dial from p3 to y over p1 or p2, whose demands e1,e2 are not in g3+e. Contradiction. [written]
L3 Hence every switch i has a host (dial with a demand in a pose of M_i), a dial hosts at most two, K(m) <= 2m for m>=2, d(k) >= k/2 for k>=4. [written]
L4 With a dials and b straight bars and k>=4: 2k <= 4a+3b. (bars that host two need a helper as in keep_one_in.md; a dial that hosts two cannot help.) [written]
L5 Call a full dial (hosts i,i') helped if every path i to i' in M_ii' has another part on a demand. U = number of unhelped full dials. Then 2k <= 3m+U. [written]
L6 k=6, m=3 is impossible: all three dials are full, free places form an arc per dial, and R_ab = legal free pairs of dials a,b is connected and touches all four
   sides of its rectangle. Synchronise (mountain climbing) a path in R_12 and one in R_23 over dial 2; the curve in (1,3) touches all four sides and avoids R_13,
   which also is connected and touches all four sides. Two such sets meet. Contradiction. [draft, to be written discretely]

## Values (SAT with lazy connectivity cuts, lab/hidden_dials_sat.py)
K(1)=3, K(2)=4, K(3)=5 (SAT 3 dials of 3 places, k=5; L6 upper), m=4: k=6 SAT with four dials of 3 places.
d(3)=1, d(4)=2, d(5)=3, d(6)=4, d(7) >= 4, open whether 4 or 5.
k=7,m=4 UNSAT for sizes 3,3,3,3 / 3,3,4,4 / 3,3,5,5 / 4,4,4,4 (tight host pattern 2,2,2,1 forced by L5).
k=5 with 3 parts: 3,3,3 dial dial bar UNSAT; dial 3 + bars 4,4 and 5,5 UNSAT (bound L4 would allow it).
Two dials, k=4: A={1},{2},free  B={3},{4},free, free-free collides.
Three dials, k=5: A = free,{2},free'  B = free,{1},{0}  C = {4},free,{3}; A free collides C free; A free' collides B free.

## Failed route
Arrow chain with an on place at both ends of a track: a part before the first "on" part must be at R, and then cannot reach an on place at the other end.
## Next
Decide k=7,m=4 (and k=8,m=5; k=10,m=6). Guess: K(m)=max(m+2, floor(3m/2)) or floor(3m/2)+1.
