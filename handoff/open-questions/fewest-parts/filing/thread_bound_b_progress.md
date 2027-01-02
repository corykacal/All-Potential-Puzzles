# Progress: lower bound for the leading cost of odd torsion (row "Leading cost of odd torsion")
Setup (flows): edge rows a_e, L_e=|a_e|_1>=3, columns = circulations on a simple graph, s=sum(L_e-2), B = k independent rows, d odd divides det A_B.
Every row has L_e>=3; total column l1 norm = s+2e; sum_B L_e = k + ...

CLAIM 1 (draft proof in hand, being tested): d <= 3^(3s/8) for every branch graph, so b(d) >= (8/3) log_3 d = 1.6825 log2 d (was 1.413).
 Proof sketch: column Gram-Schmidt on the minor, triangles (x=3) first.
 (i) triangle t with n_i earlier triangles on its retained edge i: residual^2 <= sum_i 2/(n_i+2)
     (test vector y=1/(n_i+2); two neighbours across different edges of t that share an edge are faces of K4, sign favourable).
     So a row with three triangles has total 1+2/3+1/2 = 13/6 < 3^(3/4).
 (ii) 4-cycle with p retained edges, m of which carry a triangle column: residual^2 <= p - m/3.
 (iii) two triangles sharing an edge (entries 2,1,1,1,1): one triangle neighbour suffices. Everything longer: plain norm.
 Budget per column: (1/4)log2(3) x + (p-3)/(3 ln 2), tangent line of log at 3^(3/4).
 Binding case: all columns 4-cycles with three retained edges, each row (1,1,1).
CLAIM 2: log2 d < (1-1/a) s + 1, a = fractional arboricity max |E(S)|/(|S|-1) of the branch graph (average d<2^(T+1) over spanning trees).
 a=3/2 gives the cactus constant 3. Series-parallel / outerplanar: a<2 gives constant 2.
Ideas for more: 4-cycle/4-cycle gains -> (1/2)log2(13/6)=0.5577 (const 1.793); third moment in the all-triangle case gives 0.517.
