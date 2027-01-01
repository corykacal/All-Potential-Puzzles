> Provisional. Written by one author and not independently reviewed. Do not cite as settled.

# C2. Meters at minimum travel give only aspherical solution spaces, however many there are

**Status: PROVED UNDER HYPOTHESES** (impossibility for all housings when every meter is at, or sufficiently near, its straight-line minimum, and at least three meters are independent). **The full question C remains OPEN.** The class is sharp in this sense: relaxing one meter by a large budget gives spheres of every dimension (section 5).

Nothing is Lean checked. The proofs are written proofs. One consequence has a small exact computer check.

## 1. Statements

Let Q be a compact polyhedron in R^3, a,b in Q, and l_1,...,l_m linear functionals **spanning the dual of R^3** (so m>=3; m is otherwise arbitrary). Put mu_j=|l_j(b)-l_j(a)|. For d=(d_1,...,d_m)>=0 let X_d be all continuous g:[0,1]->Q from a to b with V(l_j g)<=mu_j+2d_j for every j, uniform topology. Waiting and contact are legal.

A group is *poly-free* if it has a finite subnormal series with free quotients, of any rank. Such a group is torsion-free, and every nontrivial subgroup of it maps onto Z.

**Theorem 1 (exact minimum).** If X_0 is homotopy equivalent to a finite CW complex K, then every component of K is aspherical with poly-free fundamental group.

**Theorem 2 (near minimum).** Suppose d>0 (all entries positive) and X_d has the homotopy type of a countable CW complex. Then there is 0<d'<=d such that X_d' -> X_d is zero on pi_k for every k>=2 and every basepoint. Hence, if the homotopy type is stable near the minimum (all inclusions X_d' -> X_d are equivalences for small positive d), that type is aspherical. If it is the type of a finite complex, its fundamental groups are poly-free.

**Consequence.** No number m of meters makes this regime universal. It never gives S^2, RP^2, any noncontractible simply connected complex, or any complex with torsion in a fundamental group or with a nontrivial fundamental group of finite abelianization. This includes closed hyperbolic 3-manifolds that are rational homology spheres, although these are aspherical.

d' is not explicit. I do not prove a "first critical gap" for several meters. The straightening in universal_axes.md moves x and y and need not respect other meters.

## 2. The window lemma (the main step)

**Lemma.** Let P_1,...,P_N be compact polyhedra in R^2 (any dimension <=2, connected or not) and C_1,...,C_{N-1} compact convex polygons, possibly degenerate. Put
Y={(q_1,...,q_N): q_i in P_i, q_{i+1}-q_i in C_i}. Every component of Y is aspherical with poly-free fundamental group.

*Inductive property.* For a compact polyhedron E and a PL map f:E->R^2, say (E,f) is **good** if, for every compact convex polygon D (degenerate allowed),
 (i) every component of f^{-1}(D) is aspherical, and (ii) each such component is pi_1-injective in E.
Taking D large, E itself is aspherical. A point with any f is good.

*Step.* Let (E,f) be good, P a compact planar polyhedron, C a compact convex polygon. Put E'={(e,q): q in P, q-f(e) in C} and f'(e,q)=q. We show that (E',f') is good. The lemma follows by starting with E=point, f=0 and C_0 a polygon containing P_1.

(a) *Convex pieces are windows of E.* For compact convex S in P write E'_S={(e,q) in E': q in S}. Projection to e has image f^{-1}(S-C), where S-C is a convex polygon, and fibre S intersect (f(e)+C), which is nonempty and convex. This intersection varies continuously in Hausdorff distance, as parallel polytopes do. Its point nearest the origin gives a continuous section, and straight lines in q give the homotopy. So E'_S ~ f^{-1}(S-C).

(b) *Consequences.* By (i) E'_S is aspherical. The composite E'_S -> E' -> E is, up to the equivalence in (a), the inclusion of f^{-1}(S-C). By (ii) it is pi_1-injective. Hence E'_S -> E' is pi_1-injective, and so is E'_J -> E'_S for convex J in S.

(c) *Graph of spaces.* Fix a direction. Draw the parallel lines through all vertices of a triangulation of P. P is the union of the components I of P intersected with these lines (points or intervals) and of the closures T of the components of P in the open strips (convex trapezoids, triangles or segments). Two different T meet only inside the lines. Each T meets each of its two boundary lines in a convex set J contained in one I. So E' is the pushout of the disjoint E'_T and E'_I along the disjoint E'_J, with closed polyhedral inclusions. This is a finite graph of spaces. All vertex and edge spaces are aspherical and by (b) all edge maps are pi_1-injective. Therefore E' is aspherical, by the standard theorem on graphs of aspherical spaces with injective edge maps (Hatcher, Algebraic Topology, Theorem 1B.11). Vertex and edge groups inject into pi_1(E').

(d) *Property (i) for E'.* f'^{-1}(D) is the same construction with P replaced by P intersect D. Apply (c).

(e) *Property (ii) for E'.* Cut by the edge lines of D, one half-plane at a time. For a line L, P is the union of P^- and P^+ along the components I of P intersect L. So E' is a graph of spaces with vertex spaces the components of E'_{P^-}, E'_{P^+} and edge spaces those of E'_I. The E'_I inject on pi_1 into E' by (b), hence into both sides. So pi_1(E'_{P^-}) injects into pi_1(E'). Repeat with P^- in place of P. Finitely many cuts give P intersect D. A degenerate D is also a finite intersection of half-planes.

(f) *Poly-free.* pi_1(E') acts on the Bass-Serre tree of (c). Its vertex stabilizers are conjugates of the groups of the E'_S, which inject into pi_1(E) by (b). The kernel of pi_1(E')->pi_1(E) therefore acts freely on a tree and is free. The image is a subgroup of a poly-free group, hence poly-free. QED

*Where dimension two is used.* Slices of P by lines are disjoint unions of **convex** sets, and only convex pieces are windows of the previous stage. For three-dimensional sections the slices are arbitrary planar sets and (b) fails. It must fail: N=1 with P_1 a hollow cube gives S^2.

*Planes may vary.* The proof also works when the P_i lie in different planes of R^3 and the C_i are compact convex polytopes in R^3, since every set used is still an intersection or sum of convex polytopes. So a chain with prescribed planar turning gates and a different cone between each two gates is also aspherical.

## 3. Proof of Theorem 1

V(l_j g)<=mu_j exactly when l_j g is monotone. Choose signs s_j with s_j(l_j(b)-l_j(a))>=0 and put C={v: s_j l_j(v)>=0 for all j}. If l_j(a)=l_j(b), use both inequalities l_j(v)>=0 and l_j(v)<=0. Then X_0 is the space of paths with g(t')-g(t) in C for t<=t'. The l_j span, so C contains no line. Choose a linear z positive on C minus 0. If z(a)=z(b), the only play is constant.

*Removing time.* If z(g(t))=z(g(t')), then g(t)=g(t'). Thus g=s o (z o g) with a unique section s defined on [z(a),z(b)], uniformly Lipschitz because |v|<=c z(v) on C. This identifies X_0 with Sigma x {nondecreasing surjective clocks}. Here Sigma is the space of such sections. It is compact by Arzela-Ascoli, and the clock space is convex. So X_0 ~ Sigma.

*Finite samples.* At the dyadic levels z_0<...<z_N between z(a) and z(b), let X_N be all sequences q_i in Q with z(q_i)=z_i, q_0=a, q_N=b and q_{i+1}-q_i in C. The sections Q intersect {z=z_i} are compact planar polyhedra. The slices of C at height z_{i+1}-z_i are compact convex polygons. So the lemma applies to each X_N. Forgetting levels gives an inverse system of compact polyhedra. A point of its limit is a C-monotone function on a dense set of levels. It is Lipschitz, extends uniquely, and stays in the closed set Q. So Sigma is the inverse limit of the X_N. X_N itself may contain sequences that no legal path attains. That is harmless.

*Conclusion.* Maps from an inverse limit of compact polyhedra to a finite CW complex factor up to homotopy through a finite stage (continuity; Mardesic-Segal, *Shape Theory*, Ch. I). Apply this to an equivalence Sigma->K. It is homotopic to psi p_N with psi:X_N->K. Composing with a homotopy inverse K->Sigma, the identity of K factors up to homotopy through X_N. Hence pi_k(K)=0 for k>=2, and each pi_1 of K embeds in a poly-free group. QED

## 4. Proof of Theorem 2

Keep C, z, Sigma, X_N. For g in X_d the travel of s_j l_j against its preferred direction is at most d_j (if l_j(a)=l_j(b), travel in each direction is at most d_j). So for t<t' the displacement v=g(t')-g(t) has s_j l_j(v)>=-d_j, and since C is pointed, |v|<=c(max(z(v),0)+|d|).

*Normal clocks.* Let R be the running maximum of z o g and T(t)=(t+R(t)-R(0))/(1+R(1)-R(0)). T is a homeomorphism of [0,1] depending continuously on g. Put n(g)=g o T^{-1}. Interpolating clocks gives n ~ identity inside each X_d. In the new time R is uniformly Lipschitz, so |n(g)(u)-n(g)(u')|<=c'(|u-u'|+|d|). Hence if g_i lies in X_{d_i} with d_i->0, a subsequence of n(g_i) converges uniformly, by Arzela-Ascoli with this vanishing defect. The limit lies in the compact set M of uniformly Lipschitz paths in X_0. (If X_0 is empty then X_d' is empty for small d' and there is nothing to prove.)

*Samples near the minimum.* Let N be fixed. For each interior level z_i take the mean of the times t weighted by a triangular bump of width eta in z(g(t)) about z_i. The denominator is positive and the mean is continuous in g. Let Psi(g) be the list of positions of g at these mean times. If g_i are normalized, d_i->0 and eta_i->0, then on a convergent subsequence the marks tend to times between visits of the limit path to level z_i. That path is constant between such visits. So Psi(g_i) tends to the sample of the limit. Therefore, for small eta and d*, Psi n maps X_{d*} into a prescribed neighbourhood of X_N. Let r be a retraction of such a neighbourhood onto the polyhedron X_N. On X_0, the map r Psi n is uniformly close, hence homotopic, to the sampling map p_N.

*Factorization.* Let p:X_d->K be an equivalence to a CW complex, which we may take to be a locally finite polyhedron, an ANR. As in section 3, for some N, p on X_0 is homotopic to psi p_N, hence to psi r Psi n. Thus p and psi r Psi n, both defined on X_{d*} for some small d*<=d, are homotopic on the closed subset X_0. By the Borsuk extension property for ANR targets they are homotopic on an open neighbourhood O of X_0 in X_{d*}. By the compactness statement, n(X_d') lies in O for some small d'. Otherwise a sequence of normalized paths outside O would converge to a point of M inside O. So on X_d'
p ~ p n ~ psi r Psi n n,
which factors through X_N. Since X_N is aspherical and p is an equivalence, X_d'->X_d is zero on pi_k, k>=2. If all small inclusions are equivalences, pi_k(X_d)=0 and pi_1 embeds in pi_1 of a component of X_N. QED

## 5. One meter with a large surplus escapes: spheres of every dimension

**Proposition.** For every n>=1 there is a compact polyhedron in R^3 with endpoints and the four meters x, y, z, x-y, the first three capped at their exact minimum, whose solution space is homotopy equivalent to S^{n-1}.

Use u=x+y, w=x-y and a large box B of values (u,w). For i=0,...,n put a reset section {(u,w)=(4i,0)} at heights [4i,4i+1]. For i=0,...,n-1 put the arch A_i={u=4i+2+s, w=1-2|s|, |s|<=1/2} at heights [4i+2,4i+3]. At heights [4i+1,4i+2] and [4i+3,4i+4] allow all of B. Start and finish at the two extreme reset points. Cap V_x, V_y, V_z at their minima and V_w at 2(n-1).

x and y are nondecreasing, so |dw|<=du along a play. Each arch leg has |dw/du|=2, so a play is horizontally constant throughout each arch slab. Record its point g_i in A_i, and let h_i in [0,1] be the value of w there. Each stage starts and ends with w=0, so V_w>=2 sum h_i. Conversely straight segments reset-arch-reset have |du|>=3/2>=|dw|, are legal, and attain equality. Use T=x+y+z as time, as in section 3 (height alone will not do, since horizontal motion at a constant room height is legal). For fixed (g_i), every solution occupies each open arch or reset slab at the same values of T, namely u there plus the height, and at the same positions. Between these intervals all solutions are in the same convex room. Interpolation is therefore legal, and V_w is convex. So for fixed (g_i) the solutions form a convex set containing this straight play, which depends continuously on (g_i), so the solution space is equivalent to {(g_i): sum h_i<=n-1}. With A_i=[0,1] and coordinate t_i, this is the cube with the open set {sum |2t_i-1|<1} removed. That set is an open cross-polytope about the centre, and radial projection gives the boundary of the cube, S^{n-1}. QED

## 6. Exactly what the surplus changes

Record the running expenses s_j as extra coordinates. An affordable play with bookkeeping is a monotone path in the polyhedron Q x [0,cap_1] x ... x [0,cap_m] in R^{3+m} for the pointed cone {(v,s): |l_j(v)|<=s_j}. The sections are (2+m)-dimensional. At the minimum each s_j is an affine function of position, the extra coordinates disappear, and the sections are planar. This is where memory enters: two plays at the same point can have different remaining budgets. Section 2(b) then fails because a flat slice of a section is no longer a union of convex sets.

So Question C is a question about monotone paths in one **fixed** ambient dimension 3+m, for polyhedra of the special form Q x box, with unbounded length. I have not proved that forgetting the bookkeeping is a homotopy equivalence. Variation is not continuous in uniform distance, so there is no obvious continuous section. This paragraph is an explanation and is not used above.

## 7. What is not covered

* Meters whose functionals have rank one or two. For one meter, universal_axes.md already gives asphericity below its first gap. Rank two is not treated here.
* Any housing where some meter has substantial surplus, including housings whose forced travel already contains reversals (the stable model, roof gates, the two-meter sphere). There "minimum possible" exceeds the straight-line minimum mu_j. Section 2 covers such a housing only if the turns are forced at fixed planar gates.
* An explicit d' in Theorem 2.

## 8. Which way does the full question go?

Open. My estimate leans slightly to YES, with low confidence.

* For YES: near the minimum, extra meters never help, so the obstruction there says nothing about surplus. With surplus, spheres of all dimensions cost a bounded number of meters, and so do tori of all dimensions. Every fixed dimension of target has a constant (universal_layers.md). I found no homotopy invariant (torsion, cup length, category against connectivity, Steenrod or Massey operations, rational growth) that an argument bounds by m for all housings. The injectivity behind section 2 is lost at section dimension three.
* For NO: only m extra real numbers can be remembered, and known universal designs use more meters as dimension grows. A proof would need an invariant of unboundedly long chains of sections of dimension 2+m.
* A useful next test is one surplus meter with the others at their minimum: three-dimensional sections of a special form. It already contains all spheres. Whether it contains RP^2, or every finite 2-complex, is not decided here.

## 9. Check and sources

`python3 check_two_gates.py 2 60`, `... 3 30`, `... 5 40`, `... 6 150` (grid size, number of cases per setting, seed 1). These use exact F_2 homology of {(a,b) in P1xP2: |b-a|_inf<=1} for random unions of grid cells. For planar sets with simply connected components the lemma makes pi_1 free, so H_2=H_3=H_4=0. With holes allowed, H_3=H_4=0. All assertions passed. H_2 did occur with holes, so the test can detect it. This checks a consequence for two sections only. It does not verify the lemma.

Repository results used for comparison, not in the proofs: universal_axes.md (one meter, additive rows), two_meter_sphere.md, roof_gates.md, universal_layers.md. families.csv has height_fibers (one meter near the minimum) and no entry I found for several meters.

Related work, checked by a brief search only. Ziemianski, *On execution spaces of PV-programs*, arXiv 1502.04498, realizes every finite complex as a component of a directed path space, with one process per vertex, so the dimension grows. The fixed-dimension question is not answered there. I found no source stating the asphericity result for three-dimensional directed path spaces. That is not a priority claim. Khovanov's theorem that real no-three-equal arrangement complements are aspherical, recalled and not checked against the source, is similar in spirit.
