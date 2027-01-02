# on_rails_b progress (lower bound side of "Three bars with stations chosen for each puzzle")

## Findings so far
1. The suggested route (normalize every corridor to a slab wall, O(l^2) wall components, l^2 log l bits) FAILS.
   Table "no two bars at odd places": A(x,y) = not(x odd and y odd), same for B, C. Legal poses = points with at most
   one odd coordinate. |P| is a graph: the 1-skeleton of the cubic grid with L=(l+1)/2 points per side (no legal square,
   since every unit square has a corner with two odd coordinates). Rank = 2L^3 - 3L^2 + 1.
   Slab wall x=c+1/2 has L^2 isolated components (one per (y,z) both even), so Theta(l^3) wall components in all.
   Stations = any induced trees. Contracting a matching of x-edges at spacing 4 (no two on a unit square) gives
   2^{Theta(L^3)} labelled puzzles; the quotient graph determines the matching up to the 48 grid symmetries (same-side
   neighbours of a domino = components of "common neighbour other than the domino"). So one table set is
   2^{Omega(l^3)} pairwise nonisomorphic puzzles. Counting tables x decompositions cannot beat the pose count n^{2/3}.
2. Without pair rules (any set of legal poses on three bars), every puzzle on n states fits with l = O(n^{2/3}):
   K_n is a minor of the L x L x L grid with L ~ 2 n^{2/3} (Wood, arXiv 0711.1189, Prop 4.2: eta(P_n x P_n x P_m) >= n sqrt(m)/2 - O(n+sqrt m)),
   and branch sets + one edge per move inside the spaced skeleton is an exact legal set. Lower bound l^3 >= n(n+1)/2.
   So any lower bound beyond exponent 2/3 must use the pair form itself.
## the companion note (on_rails) has: tube/lane-swap construction O(n^{5/6} log n) for puzzles with hubs; grid.py SAT for exact K_n tree partitions.
## Next: checker for 1, folding construction for 2, try real lower bound ideas using pair form.
