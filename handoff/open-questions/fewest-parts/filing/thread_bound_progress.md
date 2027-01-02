# thread_bound progress (families beating cactus constant three)

## Setup (restated from research/boards/branch_flows.md, research/travel/thread_bound.md)
- s(X) = sum_e max(0, deg(e)-2), deg = number of triangles on e. Branch graph = edges with deg>=3. Cactus = each branch edge in <=1 simple cycle.
- Flow model (branch_flows theorem): simple graph, each edge e a row a_e in Z^k, columns are circulations (Kirchhoff at each vertex:
  signed sum of rows = 0), group Z^k/<rows>, cost c = sum_e (||a_e||_1 - 2)_+.  b(d) = min cost with d | odd exponent.
  Rows with norm <= 2 may be allowed at cost 0 (the reverse triangulation works for any norm).
- Rate = log2(exponent)/cost. Cactus: 1/3 (b_C/log d -> 3). Known unrestricted: rate <= 0.7075 (cost/log >= 1.413).

## Observations so far (status: written unless stated)
- ORDER vs EXPONENT matters: rows 3x_i on disjoint triangles give order 3^T at cost 3T: order rate log2(3)/3 = 0.528.
  So any determinant-only (Hadamard) argument cannot prove better than cost/log >= 3/log2 3 = 1.893 for the ORDER.
  Exponent needs Delzant-type arguments (thread_bound note: exponent < 2^{T+1}).
- Chain of thetas joined at cut vertices: net flux through a cut vertex must be zero in a periodic chain (else flux norm ~N on every cut,
  quadratic cost). So a chain of thetas = independent theta blocks sharing generators. Each theta block = a zero-sum family of rows,
  cost (L_dir-2)_+ + 2*sum_others (L-2)_+ (one direct edge, other paths length >= 2).
- Delzant + spanning tree: bits <= 1 + sum over chords (L_c - 2)_+; for theta blocks this gives rate <= 1/2 (not 1/3).
- Doubling rows eps_i(2x_i + sigma x_{i+1}) in a theta: coefficient of x_i in the direct row is 2eps_i + eps sigma in {+-1,+-3},
  so direct row norm >= k, cost >= 3k-2: doubling thetas cannot beat 1/3 asymptotically. (written, short)
- Exhaustive single-theta search (theta.cpp, rows norm<=3, k generators = paths-1): best odd exponent by cost
  k=4: cost 6->5, 7->7, 8->7, 9->9, 10->15, 11->15, 12->21, 13->15. All cost/log2 >= 2.49 per instance; no sign of linear savings. (computed)
- Circulant graphs C_N(1,2,3), two generator classes, rows degree<=1 norm<=4: best ORDER rate found = 1/3. (computed, small window)

## Next steps
- circulant / dense periodic graphs with exponent (not order) measured; census cost 10 (lab/branch_flows.py 10) for b(d) vs 3 log2 d.
