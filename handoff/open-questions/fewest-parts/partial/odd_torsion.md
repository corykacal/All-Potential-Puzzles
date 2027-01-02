# The leading cost of odd torsion

Open. Everything here concerns the least excess incidence count s for an odd order d, see [thread_bound](../../../../research/travel/thread_bound.md). The library has limits for s / log₂d between about 1.413 and 3. Nothing below was finished, and the two claims are drafts.

## Draft lower bounds

* **Claim 1.** d ≤ 3^(3s/8) for every branch graph. This would raise the constant from 1.413 to **8/(3 log₂3) ≈ 1.6825**. Sketch: orthogonalize the columns of the minor, triangles first. For a triangle with n_i earlier triangles on its retained edge i, the squared residual is at most the sum of 2/(n_i + 2). So a row with three triangles has total 13/6, which is less than 3^(3/4). For a 4-cycle with p retained edges, m of which carry a triangle column, it is at most p − m/3. Two triangles that share an edge need one neighbor only. Everything longer uses the plain norm. The budget per column is the tangent line of the logarithm at 3^(3/4). The extreme case has only 4-cycles with three retained edges.
* **Claim 2.** log₂d < (1 − 1/a)s + 1, where a is the largest value of |E(S)|/(|S| − 1) over subgraphs of the branch graph. It comes from averaging d < 2^(T+1) over spanning trees. For a = 3/2 this is the cactus constant 3. Series-parallel and outerplanar graphs have a < 2, which gives the constant 2.

## Observations (written, short)

* Order and exponent differ. Rows 3x_i on disjoint triangles give order 3^T at cost 3T. So an argument that uses the determinant alone cannot prove more than 3/log₂3 ≈ 1.893 for the order.
* A periodic chain of theta graphs joined at cut vertices has no net flux through a cut vertex. So it is a family of separate theta blocks that share generators. Trees and chords give at most rate 1/2 for them.
* Doubling rows inside one theta graph cannot beat the rate 1/3 for large k, since the direct row has norm at least k.

## Computed

* One theta graph, rows of norm at most 3, k = 4 generators: the best odd exponents by cost are 6→5, 7→7, 8→7, 9→9, 10→15, 11→15, 12→21, 13→15. All cost at least 2.49 per bit. No sign of steady savings (`raw/thread_bound/theta.cpp`).
* Circulant graphs with steps 1, 2, 3 and small windows: the best rate for the order is 1/3.

## Next

Write out Claim 1 and test each residual bound by brute force on small graphs. Then measure exponents, not orders, on dense periodic graphs (`raw/thread_bound/pg.py`).
