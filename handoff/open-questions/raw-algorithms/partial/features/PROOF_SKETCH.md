Draft sketch: unique factoring under fair equivalence (strong bisimilarity), open piles (interleaving, goal = all solved).
Hypotheses: from every position a goal is reachable, and a position without idle move is reachable (idle: a move p->q with p fair-equal q).
F = multisets of positions. Inv = additive integer functions on F that fair equivalence respects. Class of a move = its effect on every g in Inv.
1. distance to goal is in Inv. distance to T0 = states with no zero-class move is in Inv. Zero class = idle.
2. For a nonzero class e, l_e(A) = longest run of e-moves is in Inv, l_e(e) = -1, and e is possible at A iff l_e(A) >= 1.
3. Claim: if q = l_e1 and q(e) < 0 then q = l_e. (apply e p times: q >= c p. apply e1 q times: p(e1) < 0, p >= |a| q. so c=|a|=1, p=q.)
4. So each move uses one token of place l_e and makes tokens. Token nets split freely: m1+m2 ~ m1 || m2. Goal and idle are token by token.
5. A prime position carries exactly one token. A ~ B gives equal token counts, so equal multisets of primes.
Corollaries: Chinese rings with n rings = pile of 2^n - 1 switches. Tower of Hanoi prime for each n.
