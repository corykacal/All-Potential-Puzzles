# relay_bars_b: progress (lower bound, small values, more bars)

kappa = lim log2(number of connected subsets of an a x b grid)/(ab).  the companion note (relay_bars) has kappa <= 0.954798 and S >= 1.2534 n in general.

IDEA A (drafted, to be coded): if BLIND ALLEYS are allowed (pieces of unnamed poses that touch only one station or none; stations still connected, a move exists
exactly when a piece without names touches both stations) then the connected count is met: best constant = sqrt(3/(2 kappa)) ~ 1.26, below the 3/2 of post machines.
 Reason: give each block (u-ward i, v-ward j) of X x Y places a pattern X_T, T = set of moves between the A atoms of the two indices. Choose all patterns with the SAME number
 of open cells, every piece touching a street. Then X_T inside X_T' forces T = T'. For each move e and each T containing e put on the latch a term
 H_a D(z1) F D(z2) F ... D(zm) V_b, z1..zm the cells of X_T, D(z) = only cell z of every block, F = free inside the block. The term can be passed only if the pattern
 is X_T exactly, so a present move has exactly one corridor. log2(number of patterns) = kappa XY - O(X+Y), latch constant, n -> infinity.
 Two long rulers + short latch: sqrt(2/kappa) n, also exact. N bars: sqrt(N/((N-1) kappa)) n.
IDEA B (written sketch): strict machines (no blind alleys), latch or slots o(n), each unnamed pose belongs to one fixed pair: a move e is present iff the table meets a fixed
 set D_e of cells. Then 3/2 (three plates) and sqrt 3 (two rulers, short latch) are exact lower constants too.
Numbers: log2 of A059525 has second difference about 1.89 = 2 kappa, so kappa ~ 0.944 and plain connectedness can never give more than about 1.2606.
