"""R8 check 10. Tactile Night Crossing of hidden_state.md (perfect touch, f=0): stops 0..2k, hidden start 1 or 2k-1, target k,
every attempted step costs one unit, a step past an end is blocked and felt. That is the bounce-only contract with beta=w=1.
hidden_state.md proves the value min(3k-1,k+2). The gadget of check 5 realizes the same contract inside P*."""
from B3_r8_core import *
from B3_r8_contract import gadget
for k in (3, 4, 5, 6):
    n = 2 * k + 1; f = {i: i + 1 for i in range(2 * k)}; r = [0] * n; I, G = frozenset({1, 2 * k - 1}), frozenset({k})
    beta = {(0, 1): F(1), (0, -1): F(1)}; c = bounce(n, r, [dict(f=f, w=1)], I, G, beta)
    N, rd, cm = gadget(n, r, [(f, 1)], beta); g = pstar(N, rd, cm, I, G)
    one = {t: pstar(n, r, [dict(f=f, w=F(1), tm={2 * k: t}, tp={0: t})], I, G) for t in (F(0), F(1, 2), F(1))}
    print('k', k, 'formula', min(3 * k - 1, k + 2), 'contract solver', c, 'gadget inside P*', g, '| single rung with stop depth 0, 1/2, 1:', *(str(v) for v in one.values())); assert c == g == min(3 * k - 1, k + 2)
