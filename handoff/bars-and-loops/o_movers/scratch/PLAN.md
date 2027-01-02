# Plan / running notes (o_movers)

Linear model (from REPO surface_body.md finite lever): pose xi=(q,w) in R^6, station p sees q + w x p in R^3.
A forbidden patch = convex polyhedron Q in the 3 numbers seen at one station, swept along an escape ray e.
Finite lever theorem: limiting compact polyhedron K cut out by such patches -> one rigid mover whose strict COMPONENT is int of PL regular nbhd of K in R^6.
Whole captive region? check.

Existing: one mover = every compact surface; product of 3 planar graphs. 4 movers = every 2-complex on whole captive region.

IDEA A1: does ONE mover suffice for every finite 2-complex?  K 2-dim embeds in R^5; need PL X in R^6 such that each g not in X has a
station p and ray e with  g + N_p + R>=0 e  missing X.

## Insights so far
* Null functionals: a scalar a.q+b.w is visible iff a.b=0 (Klein quadric, signature (3,3)). Station p = maximal isotropic 3-space.
* Necessary for a point g off X (with both solids connected and far reaching): some station p where X -> S^2, x|->dir(x(p)-g(p)), is null homotopic.
  So X = boundary of a flat 3-simplex never works (centre is always surrounded). In general flat convex planar loops/spheres are bad.
* In R^5=(X,Y,d), X=(x,y)=station 0 plane, Y=(u,v)=station e_z plane, w_z = -L y:
  tests available: (X,d); (Y,d); ((1-c)X+cY,d); (X, d-beta.Y) any beta (surface_twist.md).
  => inside an open convex sector of the X plane ANY convex polytope in (X,Y,d) can be imposed.
* surface_twist uses: axis X=0 holds a cone over a planar graph, private sectors hold bands. Generalise to arbitrary 2-complex?

## KEY CONSTRUCTION (one mover, every finite 2-complex) -- found, to be verified
Coordinates (X,Y,d) in R^5 (w_z tied or set to 0). Pages V_j = {Y = d b_j, d>=0}, b_j = vertices of a convex polygon, 0 in interior or convex position.
Floor: planar region D (disk with open holes) at Y=0,d=0.  Relator curves c_j = simple closed polygons in D, Omega_j = closed inside of c_j.
P = D x 0  U  U_j { (X, d b_j, d): X in Omega_j, 0<=d<=1, and X not in an open hole unless d=1 }  minus small tunnels.
 (i)  (Y,d) test: union of segments O->(b_j,1)  (common point O).
 (ii) (X,d) test: X in D at every d<1 (hole x (-inf,1) is a patch, escape downwards); X in Omega_j handled by (iii)
 (iii) in page j: X in Omega_j  for d>0:  stations (X, d-beta_j.Y), beta_j.b_j>1>beta_j.b_k. patches U x {d-beta_j.Y<0}, U convex outside Omega_j.
 (iv) tunnels: chord e between two adjacent holes in Omega_j, kink with normal nu=b_j: display Z=X-mu Y, d ; ray in -d direction.
      needs nu.b_j > nu.b_k for other k.   L' : X = x1 + mu Y + m d, d<=d0.
Result: P ~ D U (2-cells along c_j).  Every finite 2-complex is homotopy equivalent to such (duplicate generators, relators of length 2,3 = simple loops).
Klein form on functionals alpha.X+beta.Y+gamma d+lambda w_z :  det(alpha,beta) = gamma*lambda.
Then K embeds in open 6-manifold C ~ K by general position => strong deformation retract.
Lower bound for d-complexes: RP^{2^k} needs 6N >= 2^{k+1}; conj. upper ceil(d/3)?

## REFINED CONSTRUCTION (explicit, all tests) -- "wheel/ears floor plan"
X-plane: polygonal planar graph G = bd T_0 U bd T_1 U ... U bd T_n ; T_p (p>=1) = ear tile glued to central tile T_0 along polygonal arc w_p; ears pairwise disjoint.
Pages j=0..m: b_j=(j, 1-j^2) ; normal nu_j=(2j,1) has strict max at b_j: nu_j.b_k = 1+j^2-(k-j)^2.  beta_j = nu_j/(1/2+j^2).
S_0 = {} , S_j subset of {1..n}.   Omega_j = T_0 U U_{p in S_j} T_p (closed disc), c_j = bd.
Tests:
 T1 station c=1 : (Y,d) in U_j [O,(b_j,1)]
 T2 station 0  : int(T_i) x (-inf,1) forbidden (escape -d) ; outside of T=U T_i forbidden at all d.
 T3 station beta_j (c=0): (X, h=d-beta_j.Y): forbid (R^2 - Omega_j) x {h<0} (escape -h).
 T4 station c=mu/(mu-1): (Z=X-mu Y, d): for p in S_j, X* in sub-edge w_{p,j} (normal nu_j, pointing T_0 -> T_p), small prism around ray Z=Z*+m(d-d*), d<d*+eps.
    page k at height d: X = X* - (d*-d)(mu b_j+m) + mu d (b_k-b_j)  ; stays in T_0 for k != j.
 T5 tie w_z = -L y.
Allowed set P = G x0 U U_j ( (G cap Omega_j) x [0,1] U Omega_j x 1 ) minus open discs in walls w_p x (0,1) of page j, p in S_j.
P collapses to G U_{c_j} D_j ; mod the disc D_0 = presentation complex < x_1..x_n | prod_{p in S_j} x_p (cyclic order) >.
Any finite presentation: generators x_i, xbar_i, one copy per letter.  => every finite connected 2-complex up to homotopy.
LOWER BOUND: open parallelizable n-manifold ~ RP^{2^k} needs n >= 2d-1, n=6N even => 6N>=2d.

## EXPLICIT FLOOR PLAN (x-monotone)
T_0 = {0<=x<=Xmax, -H<=y<=F(x)}; ear p on I_p=[a_p, a_p+m+1]: F(a_p+j)= -j(j-1), linear (slope -2j on [j,j+1]); T_p={x in I_p, F<=y<=1}; gaps linear.
Omega_j = {-H<=y<=F_j(x)}, F_j=1 on I_p for p in S_j.  X*= midpoint of edge j of w_p.
Covers by open convex sets: slabs and breakpoint sets with min/max of left and right linear pieces.
T1 cover: strips of y1 around integers + half spaces phi.Y > M d + d<0 + d>1.
Patches are OPEN CONVEX POLYHEDRA with a recession vector e: simplifies hardware proof (rod C = Q/2+[0,10B]e, Q = closure clipped).
Hardware = finite lever from surface_body.md; I rechecked the crossing-segment argument: fine (slope of each maximising field = 1).
Lower bound: RP^{2^k} => 6N>=2d; products => 6N >= 2d-alpha(d).
Corollaries: one rigid body + fixed room with undecidable loop contraction problem; every f.p. group is pi_1 of captive region of one body.

## STATUS 1: lab/one_body.py written; scratch/explore1-3 verify: planar covers exact (arrangement sampling), every field misses every cell of P
   except each window hits exactly its own wall (sphere, RP2, dunce hat ok).

## HIGHER d (many movers) ideas
* lower bound: 6N >= 2d - alpha(d) (products of RP^{2^k}, Wu classes; C parallelizable open 6N-manifold). d=2^k: 6N>=2d.
* upper bound idea N <= d+1: mover i = colour i, star B_v=(u_v,w_v) in R^5 read at two stations s1,s2 (5 dims, common coordinate along s1s2),
  6th coord = rotation about s1s2 stores partial sum S_i. pair tests U_i-U_j at s1 and V_i-V_j at s2 (two independent displays kill false pairs).
  partial sums by scalar equality gamma(xi_i)=gamma(xi_{i-1}). Colours 0,1(,2) could be packed on one mover => maybe d-1.
* floor trick: V_0 in convex position in plane, Omega_sigma = conv(V(sigma)): exact K, no windows.

## B (closed surfaces, piece counts) ideas
* MAJORITY SURFACE: in R^3 with each coordinate alternately I/O intervals, D_in = at least two coords in I, D_out = at least two in O.
  Both are unions of full straight rods in x,y,z directions (k^2 rods per direction). Common boundary = closed surface genus ~ k^3.
  Rods = product arrays of shifts => O(m+n) pieces with mn=k^2  => genus ~ (pr)^{3/2}: upper bound O((1+b)^{1/3}) instead of sqrt.
  With 3 further grids: (pr)^{9/2} => b^{1/9}?  Lower bound b^{1/10}.
* tetrahedron coordinates: 6 edge functionals c_ij, station i sees the 3 edges at vertex i.
* nonorientable: add one bounded gadget (RP2 or Klein) at an exit tube => O(b^{1/3}) instead of O(b).

## STATUS 2: lab/test_one_body.py passes (9 tests, ~13 s), includes exact check with real Cayley rotations. NEXT: write research/one_body.md.

## THEOREM U (upper bound d+1 movers, exact copy of K) -- design settled
Stations s1=0, s2=e. Mover i = colour i (i=1..k=d+1). xi = t B_v + r rho, B_v=(u_v at s1, w_v at s2), e.u_v=e.w_v=1; rho = rotation about axis s1s2.
Fields: unary star tests at s1, s2, midpoint (sync labels);  pair tests U_i-U_j at s1 and V_i-V_j at s2 (triangles conv(0,u_a,-u_b), common point 0);
  masses: r_i = S_i partial sum. gamma_i null functional off the axis with gamma_i(rho)=1, gamma_i(B_v)=-1 (colour i), gamma_i(B_v)=0 (colour i-1):
  test gamma_i(xi_i)-gamma_i(xi_{i-1})=0  <=> S_i=S_{i-1}+t_i ; S_0=0, last gamma_{k+1}(xi_k)=1.
  two affine conditions per colour on (u_perp,w_perp) in R^4 -> w = Phi_i(u). Nonvanishing of coincidence polynomial: put p_w on line p_a p_b.
  xi(s) = (1-s_e)U + s_e V - e (s_perp.(V-U)) + r e x s_perp.
Hardware for N movers: vertical masts to one level per body; plane minus finitely many discs is connected.

## d=3 with ONE mover: S^3 = join of two circles is just two star-shaped tests (X,d) in cone, (Y,d) in cone. All joins of planar graphs work.
Every 3-complex = hocolim(A <- R -> B), A colours 0,1 ; B colours 2,3 graphs. Open: does one mover suffice for all 3-complexes? Lower bound: RP^4 needs 2.

## STATUS 3: nicer example: three rooms, pages {},{1,2},{2,3},{1,3} = projective plane, 172 fields (case PLANE in tests). 9 tests OK ~13 s.
Writing research/one_body.md now.

## STATUS 4: research/one_body.md written (complete proof). NEXT: INTEGRATE.md first version, then mover_bound.md (Theorem U), then B (serpentine).

## STATUS 5: one_body_three.md done (every compact polyhedron in R^4; screw trap; 6N >= 2d via BKK). Repairs R1-R3 applied in one_body.md.
OPEN: suspension of RP^2 (H_2 torsion) with one body; every compact 3-polyhedron in the tied five-space; serpentine fold for closed surfaces (B) not checked.
Idea for d+1 movers (Theorem U above) not written.
