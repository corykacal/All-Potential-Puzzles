# hidden dials, lower bound side, progress (slug hidden_dials_b)
Model and L1 to L6 as in hidden_dials_progress.md (found independently).
Terms. Direct double b: dial hosting i and j, with M_ij going from place p_i to p_j on the side B of the dial that no M_l (l other) uses. A = the other arc, all places there are free.
D = direct doubles, T = other parts that host two, s = parts that host one, z = parts that host none. k = 2D+2T+s, m = D+T+s+z. Goal 2k <= 3m for k >= 6, i.e. D+T <= s+3z.
V1 (written). Let S_Y(c) = places of c used in M_Y. c serves a group g if S_g(c) is not inside S_{K minus g}(c). If g1,g2,g3 are disjoint and some switch e is in none, no dial serves all three.
   So a direct double never serves another pair when k >= 5, a single host serves at most one pair, a part that hosts none at most two (k >= 7).
V2. If every direct double were served by some other part then D+T <= s+2z and 2k <= 3m. It holds when the free arc A has one place.
   FALSE in general: dial 0,1,-,- with c = 2,-,-,- and d = -,2,-,2 (k=3), also at k=4,m=3. Unserved doubles need two more parts that block complementary pieces of A.
