> A second written check of the proof, not in Lean. The [index](../../index/theorems.md) gives the current status.

# Referee report R1 on [travel_meters](travel_meters.md)

**Verdict: SOUND AFTER REPAIR.** The repair is one constant. In Step 2 the mesh of T must be below ε/2, not below ε. I found no counterexample and no other gap. The theorem n ≤ 2(D+m)+1 and its corollary stand as stated.

This is a written check by one referee. Nothing is Lean checked. The scripts below test formulas and the smallest cases, they do not prove the theorem.

The addendum at the end proves a stronger bound, n ≤ D+m−1, by a shorter route. It is my own proof, nobody else has checked it, and it is **not** part of the certified statement.

## 1. The claim in my own words

Take a compact polyhedron Q of dimension at most D, two points a and e, continuous functions φ_1,…,φ_m on Q and caps b_j ≥ 0. P_b is the space of all timed paths from a to e along which each φ_j has total variation at most b_j. Suppose a closed hyperbolic n-manifold M is a homotopy retract of P_b, that is, there are continuous f:M→P_b and g:P_b→M with gf homotopic to the identity. Then n ≤ 2(D+m)+1.

For D=3 this excludes n ≥ 2m+8. Closed hyperbolic manifolds exist in every dimension n ≥ 2, so no fixed m serves all finite complexes.

## 2. Attempts at a counterexample

These use only the statement and facts from the repository, not the note's proof.

| Case | Outcome |
|---|---|
| m=0 | P_b is empty or equivalent to a loop space. Its π_1 is abelian and maps onto π_1(M), so M is a circle. No conflict. |
| D=1 | Lift to the universal covering tree. Cutting excursions to depth L about the reduced path, and then cutting drawdowns along it, replaces pieces of a path by pauses, so no V_j increases. P_b is equivalent to a discrete set. No conflict. |
| Suspension of M, φ = height, b at its minimum | M is a retract of P_b with D+m = n+2. Proof: heights run from −1 to 1, and φγ is nondecreasing for every γ in P_b. Let f(y) climb the meridian of y at constant speed. Let g(γ) be the M-coordinate of γ at the unique zero of φγ(t)+t−1/2, where the height is in [−1/2,1/2]. Then gf = id. So no bound smaller than n ≤ D+m−2 can hold, and linear growth is the right order. |
| k suspensions of a genus 2 surface, end to end | In the same way (Σ_2)^k is a retract of P_b with D=3, m=1, for every k. So closed aspherical manifolds of unbounded dimension do occur, and the theorem must use cyclic centralizers. It does, at (Γ1), which fails for these products. |
| Nine readings for every finitely presented group (group_axes.md) | Here g exists for every closed hyperbolic M. But the solution space is equivalent to a 2-complex, so gf is zero on H^n for n ≥ 3 and f cannot exist. No conflict. |
| Tori and products of graphs, D=3, m=1 | Suppose Γ=π_1(M) is a retract of a product of free groups. The images of the factors commute and generate Γ, which is not abelian for n ≥ 2. By (Γ1) one factor maps onto Γ and the others trivially. So Γ is a retract of a free group, hence free. This is impossible for n ≥ 2. |
| Simplex skeleta, weighted threshold complexes, sphere wedges, D ≤ 3, m ≤ 4 | π_1 is free or trivial, so no closed hyperbolic manifold with n ≥ 2 is a retract. |

None of these contradicts the theorem. The fourth and sixth rows are the test for a proof that proves too much, because closed aspherical manifolds of every dimension do occur there with D+m=4.

## 3. Step table

| Place | Mark | My own reason |
|---|---|---|
| Step 0, semicontinuity, P_b closed | OK | Move the partition points into the open interval (s,t). For nearby (γ',s',t') they still lie in [s',t'], and the partition sums converge. |
| Step 0, extension of g | OK | P is metrizable, P_b is closed in it, and a compact manifold is an ANR. |
| Step 0, K* compact and inside P_b | OK | The parameters (y,y',y'',t≤t') satisfy closed conditions: agreement of positions, and a lower semicontinuous cost ≤ b_j. The splice depends continuously on them by equicontinuity. Variation is additive, so the cost of the splice is the sum. |
| Step 0, ρ before r | OK | ρ comes from a Lebesgue number argument for K* inside W. K* is defined with all cut times 0≤t≤t'≤1, so neither K* nor ρ mentions r. No circle. |
| Step 0, the map c | OK | Embed Q in Euclidean space, retract a neighbourhood onto Q, and push the straight segment from p to q through the retraction. |
| Step 1, M' and Vietoris–Begle | OK | Each condition says that an upper semicontinuous function is ≥ 0, so M' is closed in a compact space. Fibres are convex. They contain h^i = V(γ_y on [0,t_i]) for i<r, h^r=b. The map is closed and onto with acyclic fibres. |
| Step 1, N only a neighbourhood | OK | Nothing about N→M is needed except p^*[θ] ≠ 0. That follows because H^n(M)→H^n(N)→Ȟ^n(M') is injective. N need not be equivalent to M. |
| Step 1, σ_i continuous | OK | h^i is an independent coordinate of N, not the variation itself. Only f enters otherwise. |
| Step 2, Lemma 1 | OK | Re-derived in 5.1. |
| Step 2, near P_b but outside it | OK | The splices are only ever fed into g, and g is defined on W. Legality is never used. Illegal ones do occur: script 1 shows one at distance 0.0125 from a legal path with cost 1.286 against a cap of 1. |
| Step 2, closeness list | OK | Explicit constants in 5.1. The cases i=0 and i=r−1 also hold: J_0(u,v,w)=G_1(v,w) and J_{r−1}(u,v,w)=G_{r−1}(u,v). |
| Step 2, mesh below ε | **GAP, repaired** | Two points of one open vertex star can be almost two meshes apart. See section 4. |
| Step 3, λ_i and ρ_i, basepoint and subset | OK | Re-derived in 5.2. The pair (λ_i,ρ_i) is conjugated simultaneously, which is what Lemma 2 needs. |
| Step 3, μ=1 | OK | By the fourth closeness pair, v↦gJ_i(z,v,z) stays within ε_M of gJ_i(z,z,z), and such a ball is contractible. |
| Step 3, λ_{i+1}=λ_i and ρ_{i+1}=ρ_i | OK | Precompose Z³→M with (u,w)↦(u,w,w) and (u,w)↦(u,u,w). On π_1 this gives (λ, μν) and (λμ, ν). |
| Lemma 2 | OK | If λ and ν are both nontrivial, each is contained in the centralizer of a nontrivial element of the other. Both are then cyclic and commute, so λν is cyclic and contains the image of π_1(Z). |
| Step 4, X(s) is a Γ-CW complex | OK | Re-derived in 5.3, including infinitely many components. |
| Step 4, groups grow toward faces | OK | Re-derived in 5.3. |
| Lemma 3 | OK | Re-derived in 5.4. Stabilizers may be infinite cyclic. Ñ may be noncompact. |
| Step 4, both ends | OK | G_0(u,w) does not depend on u and G_r(u,w) does not depend on w. So L_0 and R_r are empty. Uniqueness in Lemma 3 then gives θ_0^L=0 and θ_r^L=θ. |
| Step 5 | OK | Re-derived in 5.5. |
| Corollary | OK | D=3 gives n ≤ 2m+7. |

## 4. The repair in full

Replace "Triangulate S by T with mesh below ε" by "Triangulate S by T with mesh below ε/2".

Reason. Let s_i be a simplicial approximation to σ_i. The carrier of s_i(u) is a face of the carrier of σ_i(u). So if s_i(u) is in the open star of v, then so is σ_i(u). Every point of that star lies in a closed simplex containing v, so it is within ε/2 of v. Two such points are ε-close, and Lemma 1 applies to them. With mesh only below ε they might be up to 2ε apart. Nothing else in the proof depends on the mesh.

Suggested edits that are not gaps:

* Step 4 should say that over the **interior** of δ the preimage is int δ times a fibre.
* Step 3 should say that λ_i and ρ_i are conjugated by the same element.
* In the consistency paragraph the relevant question is whether a known solution space has a closed hyperbolic manifold as a homotopy retract. Section 2 answers that.
* "Non-additive gates" are covered only as part of the shape of Q. Constraints on the history of a path are covered only if they are additive lower semicontinuous meters.

## 5. Key steps re-derived

As in the note, ρ without an index is a radius, while ρ_i and ρ(Z) are subgroups. d = D+m.

### 5.1 Lemma 1 and the closeness list

Let osc(h) be the largest distance between γ_y(s) and γ_y(t) over all y and |s−t|≤h. Let χ(δ) be the largest diameter of c({(p,q)}×[0,1]) over dist(p,q)≤δ. Both tend to zero.

*Order of choices.* First ε_M, then ρ, then η>0 with 2η<κ and χ(2η)<ρ/8, then r with osc(1/r)<η, then N and ε≤η.

*Exact case.* Let u,v,w in M' have the same σ_i and the same σ_{i+1}. Since h^0=0 and h^r=b, adding increments gives V(γ_u on [0,t_i]) ≤ h^i, V(γ_v on [t_i,t_{i+1}]) ≤ h^{i+1}−h^i and V(γ_w on [t_{i+1},1]) ≤ b−h^{i+1}. The exact splice costs at most b, so it lies in K*. J_i(u,v,w) differs from it only on [t_i,t_{i+2}], by at most χ(osc(1/r)).

*Nearby case.* If J_i were undefined, or not within ρ/2 of K*, for some triples with N_k shrinking to M' and ε_k→0, a convergent subsequence would end in the exact case. J_i is continuous in its arguments, so the limit would be at distance at least ρ/2 from K*. That contradicts ρ/8. So for suitable N and ε every J_i is within ρ/2 of K*. The same holds for G_i.

*Closeness list.* The first three pairs differ on at most two intervals of length 1/r, by at most χ(osc(1/r)). For example J_i(u,w,w) and G_i(u,w) differ only on [t_{i+1},t_{i+2}], where one is γ_w(τ) and the other is on the track from γ_w(t_{i+1}) to γ_w(τ). For the fourth pair, on [t_i,t_{i+1}] both paths are within χ(ε+osc(1/r)) of γ_u(t_i), and on [t_{i+1},t_{i+2}] both are within that distance of γ_w(τ). So all four distances are at most 2χ(ε+osc(1/r)) ≤ 2χ(2η) < ρ/4. One of the two paths is within ρ/2 of a point α of K*, so both are within ρ of α, and their images under g are within ε_M/2 of each other.

### 5.2 Past and future subgroups

F(u,w)=gG_i(u,w) is one continuous map Z×Z→M. λ_i(Z) and ρ_i(Z) are the images of π_1(Z,z)×1 and 1×π_1(Z,z) in π_1(M,F(z,z)). These factors commute, so the images commute.

*Basepoint.* For a path ζ in Z from z to z', change of basepoint along (ζ,ζ) carries π_1(Z,z)×1 to π_1(Z,z')×1, and likewise for the other factor. So the pair (λ_i,ρ_i) is carried to the new pair by the single isomorphism along F(ζ,ζ).

*Subset.* If Z_1 ⊂ Z and z∈Z_1, then λ_i(Z_1) ⊂ λ_i(Z) and ρ_i(Z_1) ⊂ ρ_i(Z) in the same group, with no conjugation.

*Diagonal.* α↦λ(α)ρ(α) is the map on π_1 of u↦F(u,u), which is homotopic to gfp, hence to p. So the image of p_* on π_1(Z) is conjugate to a subgroup of λ_i(Z)ρ_i(Z).

*Close maps.* Replacing gG_i(u,w) by gJ_i(u,w,w) is a homotopy of maps on Z×Z. It again conjugates both subgroups at once.

### 5.3 The complex X(s)

Lift a triangulation of N on which s:N→T' is simplicial to Ñ. For a simplex τ of Ñ with s(τ)=δ write its points in join coordinates x = Σ_{v∈δ} δ_v x_v, where x_v is in the face τ_v of τ over v. So the part of τ over int δ is int δ × ∏τ_v. These pieces fit together, and the preimage of int δ is int δ × F_δ, where F_δ is a locally finite cell complex with cells ∏τ_v. Its components are open.

For a face δ'<δ, forgetting the coordinates x_v with v∉δ' is a continuous Γ-map F_δ→F_δ'. These maps are functorial. So δ↦π_0(F_δ) assigns one simplex δ_C to every component C and consistent faces, and X(s) is the resulting complex. Over one δ there is one simplex for each coset of each stabilizer, possibly infinitely many, but there are only finitely many Γ-orbits because N is compact. X(s) need not be locally finite, and nothing uses that. Every simplex maps bijectively to its image in T', and Γ acts trivially on T', so an element preserving a simplex fixes it pointwise. Hence X(s) is a Γ-CW complex of dimension at most dim T'. The map Ñ→X(s) is linear on simplices, hence continuous. The stabilizer of δ_C is the deck group of C over its image in N, which is a conjugate of the image in Γ of π_1 of that image.

*Growth toward faces.* Let C⊂N be a component over int δ and C' the one over int δ' that it retracts to. Shrinking the coordinates outside δ' deforms C∪C' into C' inside C∪C'. This set lies over the open star of any vertex of δ', so the groups λ and ρ of C∪C' are defined. By 5.2, λ(C) ⊂ λ(C∪C') = λ(C') up to one conjugation, and the same for ρ and for stabilizers. So the cells with λ noncyclic form a subcomplex, and so do those with ρ noncyclic.

### 5.4 Lemma 3

Filter X by A together with the q-skeleta. The q-th relative Borel group in degree j is the product, over Γ-orbits of q-cells outside A, of H^{j−q}(B Stab), because the stabilizer acts trivially on the cell. Γ is torsion-free, so Stab is trivial or infinite cyclic, and B Stab is a point or a circle. The group vanishes for j−q≥2. Since q≤k, everything vanishes for j≥k+2. The filtration is finite. Infinite products are harmless.

The range is sharp for Borel cohomology: T^{k+1}→T^k has dim X = k, all stabilizers infinite cyclic, and H^{k+1}_Γ(X)=H^{k+1}(T^{k+1})≠0.

Noncompactness of Ñ plays no role. Only H_Γ(Ñ)=H(N) is used, and EΓ×_ΓÑ→N has contractible fibre EΓ.

### 5.5 Step 5

(s_i,s_{i+1}) is piecewise linear, so some subdivisions of N and of T×T make it simplicial, with every simplex of the second inside a product cell. Let D be a component of the preimage of an open simplex inside int δ_1 × int δ_2. Then s_i(D) and s_{i+1}(D) each lie in one open simplex. So J_i is defined on D³, and D lies in one cell C_i of X_i and one cell C_{i+1} of X_{i+1}.

If D has noncyclic stabilizer, so have C_i and C_{i+1}. Suppose C_i∈L_i. Then ρ_i(C_i)=1 by (Γ1), so ρ_i(D)=ν=1. By Lemma 2 λ is noncyclic on D, so λ_{i+1}(D) is noncyclic, and so is λ_{i+1}(C_{i+1}). The other side is symmetric. So A is the disjoint union of A^L, the part over L_i and L_{i+1}, and A^R, the part over R_i and R_{i+1}. Both are subcomplexes, being intersections of A with preimages of subcomplexes.

On A^L both pullbacks are the image of [θ] from BΓ, on A^R both are zero. X has dimension at most 2d and n ≥ 2d+2, so Lemma 3 gives H^n_Γ(X,A)=0 and restriction to A is injective. So the two pullbacks agree on X. The maps Ñ→X→X_i and Ñ→X_i are equal, not merely homotopic, so θ_i^L=θ_{i+1}^L in H^n(N).

## 6. Consistency with the repository

Only a construction whose output has a closed hyperbolic n-manifold, n≥2, as a homotopy retract can contradict the bound.

| Source | n | D | m | 2(D+m)+1 | D+m−1 (addendum) |
|---|---|---|---|---|---|
| universal_layers.md, 2h(h−2)+5, h=n+1 | 2 | 3 | 11 | 29 | 13 |
| same | 3 | 3 | 21 | 49 | 23 |
| same | 10 | 3 | 203 | 413 | 205 |
| group_axes.md, surface groups | 2 | 3 | 9 | 25 | 11 |
| universal_sublevels.md, suspension chamber, one additive score | 2 | 3 | 1 | 9 | 3 |
| same | 3 | 4 | 1 | 11 | 4 |

The case n=2 includes the closed surface of genus 2, and n=3 includes every closed hyperbolic 3-manifold. Script 5 checks the universal_layers and universal_sublevels families for all n from 2 to 1999. There is no contradiction. The constructions with bounded m and unbounded dimension are treated in section 2.

[exact_travel](exact_travel.md) is compatible. It shows, under its hypotheses, that at or near minimum travel only aspherical types occur. Its section 8 leans, with stated low confidence, toward a constant number of meters for all types. The theorem refereed here refutes that guess. No theorem of C2 is affected.

## 7. Computations

All in `lab/unified/`, single process, run with `python3 -I`. All assertions pass.

1. `C1_review_R1_splice.py` (40 s). A family in which V_x is discontinuous in y: 1.000 for the limit path, about 1.572 for paths converging to it. Splice formulas continuous with correct ends for all i including 0, r−1, r. Largest distance in the closeness list 0.085, 0.037, 0.024, 0.015 for r=10, 20, 40, 80, against the bound 2χ(ε+osc(1/r)) = 0.980, 0.508, 0.256, 0.128.
2. `C1_review_R1_complex.py` (1 s). 240 random simplicial maps of a 76-vertex genus 2 surface to a triangle and to a 2-sphere. Each fibre component retracts to exactly one component over each face, functorially.
3. `C1_review_R1_fibres.py` (10 s). 1800 random maps of genus 2 and 3 surfaces to four graphs. In every one some fibre component has noncyclic image. This is the case n=2, k=1 of the sharper vanishing used in the addendum.
4. `C1_review_R1_degree.py` (10 s). The same claim under attack: simulated annealing tries to make all fibre images cyclic, for degree one maps from surfaces of genus 2, 4, 6 to genus 2. The image is computed in π_1 with Dehn's algorithm. 36 searches, none succeeds. The same search on a torus, where cyclic fibre images are possible, succeeds in 7 of 9 runs, so the search is able to succeed. Two independent tests for "noncyclic" agree on 3714 subcomplexes.
5. `C1_review_R1_table.py`. The table above and the first excluded dimension for given m.
6. `C1_review_R1_clock.py` (3 s). Steps A1 and A2 of the addendum in exact rationals on 1500 random paths.

## 8. Sources checked

* Ziemiański, [On execution spaces of PV-programs](https://arxiv.org/pdf/1502.04498). Realizes a finite complex as a component of an execution space with one process per vertex. As the note says.
* Kotschick and Löh, [Fundamental classes not representable by products](https://arxiv.org/pdf/0806.4540). Uses commuting subgroups against products. As the note says.
* Vietoris–Begle: [Encyclopedia of Mathematics](https://encyclopediaofmath.org/wiki/Vietoris-Begle_theorem). Closed surjection of paracompact Hausdorff spaces with acyclic fibres. Both spaces here are compact metric.
* Closed hyperbolic manifolds in every dimension n≥2: restated in [Belolipetsky and Thomson](https://arxiv.org/pdf/1008.2646). The standard example is a torsion-free finite index subgroup of the integer points over Z[√2] of the orthogonal group of x_1²+…+x_n²−√2·x_{n+1}².
* Centralizers in closed hyperbolic manifold groups are infinite cyclic: standard (Preissmann).
* I searched for an earlier statement of the theorem, also in the literature on directed path spaces, and found none. This is not a priority claim.

## 9. The statement I certify

Let Q be a compact polyhedron of dimension at most D, a,e∈Q, φ_1,…,φ_m:Q→R continuous and b_1,…,b_m≥0. Let P_b be the space of continuous γ:[0,1]→Q from a to e such that φ_j∘γ has total variation at most b_j for every j, in the uniform topology. Let M be a closed hyperbolic n-manifold, n≥1. If there are continuous maps f:M→P_b and g:P_b→M with g∘f homotopic to the identity, then

  n ≤ 2(D+m)+1.

Consequently no fixed number of total-variation caps on a point in compact polyhedral housings of dimension three realizes all finite complexes up to homotopy equivalence. Realizing all finite n-dimensional complexes, n≥2, needs m ≥ (n−7)/2. Eleven caps fail from n=30 on.

The proof also covers any m nonnegative readings of (γ,[s,t]) that depend only on γ on [s,t], add under subdivision and are jointly lower semicontinuous.

*Scope.*

* "Homotopy equivalent" is meant strictly, with continuous maps both ways. If only a weak equivalence M→P_b is known, g must be supplied. It exists exactly when some principal Γ-covering of P_b, Γ=π_1(M), pulls back to the universal covering of M, because P_b is metrizable and M is a classifying space for Γ.
* If only a path component C of P_b is equivalent to M, the theorem applies when C is open and closed in P_b, because then g:C→M extends by a constant. This matters, since splices of paths in C may leave C. I did not check whether path components of P_b always have this property.
* Nothing is said about simply connected targets, about non-additive readings, or about targets of bounded dimension.

## 10. Remaining doubt

The step that carries the most weight is Lemma 1 with the closeness list, because everything else is standard topology once those maps exist. I rate the doubt as low after writing out the constants. The next is the use of one conjugation for both λ_i and ρ_i in Lemma 2 and Step 5. I did not find a problem there. I have not checked any part of this in a proof assistant.

---

# Addendum. A stronger bound

**Status: written proof by the referee. Not refereed by anyone else, not machine checked.**

Call cap j *tight* if b_j = |φ_j(e)−φ_j(a)|. Under a tight cap φ_j∘γ is monotone for every γ in P_b. Let m_s be the number of caps that are not tight.

**Theorem A.** Let M be a closed hyperbolic n-manifold, n≥2. If f:M→P_b and g:P_b→M are continuous with gf homotopic to the identity, then n ≤ D+m_s−1. In particular n ≤ D+m−1.

*Consequences for D=3.* n ≤ m_s+2. Eleven caps fail from n=14 on. Realizing all finite n-dimensional complexes needs at least n−2 caps with surplus. With every cap at its minimum, no closed hyperbolic manifold of dimension three or more is a homotopy retract, however many caps there are. This adds to [exact_travel](exact_travel.md), which does not exclude fibred closed hyperbolic 3-manifolds. Their groups are poly-free: the commutator subgroup of the fibre group is free and normal, and the quotient is poly-Z. Theorem A would replace item 2 of "What remains" in the note.

## Proof

Cohomology has coefficients F_2. Let J be the set of caps that are not tight, B=∏_{j∈J}[0,b_j], S=Q×B, d=D+m_s and Λ=1+Σ_{j∈J}b_j. Write V(γ|I) for the vector of V_j, j∈J. For c=(t,h)∈[0,1]×B put |c|=t+Σh_j. Suppose n≥d. As in the note, g extends to an open W⊃P_b, γ_y=f(y), and ω(p,q,s) joins points of Q at distance below κ, with ω(p,p,s)=p.

### A1. A clock that runs on time plus budget

For r≥1 let s_i=iΛ/r. Let E_r be the set of all (y;c_0,…,c_r) with y∈M, c_i=(t_i,h^i)∈[0,1]×B, |c_i|=s_i, t_{i−1}≤t_i and h^i−h^{i−1} ≥ V(γ_y|[t_{i−1},t_i]). Then c_0=(0,0) and c_r=(1,b). E_r is compact by semicontinuity.

*The fibre over y is contractible.* Put v(t)=V(γ_y|[0,t]). The variation function of a continuous function of bounded variation is continuous, so v is continuous and nondecreasing, and ψ(t)=t+Σv_j(t) is a homeomorphism from [0,1] onto [0,ψ(1)]. Use the coordinates ψ_i=ψ(t_i), k^i=h^i−v(t_i). The conditions become: ψ_i is nondecreasing from 0 to ψ(1), k^i is nondecreasing from 0 to b−v(1), and ψ_i+Σ_jk^i_j=s_i. This is a compact convex set. It contains the point ψ_i=(s_i/Λ)ψ(1), k^i=(s_i/Λ)(b−v(1)).

By Vietoris–Begle, E_r→M is an isomorphism on Čech cohomology. In particular E_r is connected. Let N be a connected compact polyhedral neighbourhood of E_r in M×∏_{0<i<r}{c : |c|=s_i} and p:N→M the projection. Then p^*[θ]≠0 in H^n(N), because its restriction to E_r is nonzero.

For u=(y;c) in N let c_u:[0,Λ]→[0,1]×B be piecewise linear with c_u(s_i)=c_i, and write c_u(s)=(t_u(s),h_u(s)). Put N'=N×[0,Λ] and

  Σ:N'→S, Σ(u,s)=(γ_y(t_u(s)), h_u(s)).

Σ is continuous. It is constantly (a,0) on N×0 and constantly (e,b) on N×Λ.

If u∈E_r and s∈[s_{i−1},s_i], every coordinate of c_i−c_{i−1} lies between 0 and Λ/r. So

  (1) V(γ_y|[0,t_u(s)]) ≤ h^i ≤ h_u(s)+Λ/r and V(γ_y|[t_u(s),1]) ≤ b−h^{i−1} ≤ b−h_u(s)+Λ/r.

### A2. Splices

Let z=(u,s), z'=(u',s') be points of N' with Σ(z),Σ(z') closer than κ. Let G(z,z') be the path that runs through γ_y on [0,t_u(s)] during [0,1/3], through ω from γ_y(t_u(s)) to γ_{y'}(t_{u'}(s')) during [1/3,2/3], and through γ_{y'} on [t_{u'}(s'),1] during [2/3,1]. The clocks s and s' need not agree, and neither need the times.

**Lemma A.** r, N and ε can be chosen so that G(z,z')∈W whenever Σ(z) and Σ(z') are ε-close.

*Proof.* If not, take r=k, N within 1/k of E_k and ε=1/k for k=1,2,…, each with a bad pair (z_k,z'_k). Pass to a subsequence with y_k→y, t_{u_k}(s_k)→t, h_{u_k}(s_k)→h, and likewise y', t', h'. Then γ_y(t)=γ_{y'}(t') and h=h'. Choose u°_k∈E_k within 1/k of u_k. Its interpolated clock differs from that of u_k by at most 1/k at every s. So (1) for u°_k and semicontinuity give V(γ_y|[0,t]) ≤ h, and in the same way V(γ_{y'}|[t',1]) ≤ b−h. The paths G(z_k,z'_k) converge uniformly to γ_y on [0,t], a pause, and γ_{y'} on [t',1]. In a meter j∈J this limit costs at most h_j+(b_j−h_j)=b_j. In a tight meter φ_j is monotone on both pieces and its value at the cut is between φ_j(a) and φ_j(e), so the cost is exactly b_j. So the limit is in P_b⊂W. W is open, a contradiction. ∎

Fix such r, N, ε.

### A3. Past and future

Triangulate S by T with mesh below ε/2 and with (a,0) and (e,b) among the vertices. Let Σ':N'→T be a simplicial approximation to Σ on a subdivision in which N×0 and N×Λ are subcomplexes. Then Σ' is constant on each of these two ends.

Let Z⊂N' be path connected with Σ'(Z) in one open vertex star. Then F(z,z')=gG(z,z') is defined on Z×Z. As in 5.2 it gives elementwise commuting subgroups λ(Z), from the past variable z, and ρ(Z), from the future variable z'. They are monotone in Z.

G(z,z) is γ_y composed with a nondecreasing map of [0,1] onto itself. Interpolating that map linearly to the identity stays inside P_b and is continuous in z. So on all of N' the map z↦F(z,z) is homotopic to g(γ_y)=gf(y), hence to the projection N'→M, which I also call p. So the image of π_1(Z) in Γ=π_1(M) is, up to conjugation, the image of α↦λ(α)ρ(α).

### A4. The complex

Let Ñ' be the pullback to N' of the universal cover of M, and X=X(Σ') as in 5.3. Its dimension is at most d. Let L be the union of cells with λ noncyclic and R the union of cells with ρ noncyclic. By 5.3, (Γ1) and (Γ2), L and R are disjoint subcomplexes and every other cell has cyclic stabilizer.

*The ends.* p_*π_1(N) is not cyclic. Otherwise p would lift to the covering of M with that cyclic group, which is a noncompact n-manifold since n≥2, and p^*[θ] would vanish. On N×0 we have t_u=0, so G((u,0),(u',0)) does not depend on u. So λ(N×0) is trivial and ρ(N×0) is not cyclic. So N×0 maps into R. In the same way N×Λ maps into L.

### A5. Separation in codimension one

Let ℓ:X→[0,1] be linear on the simplices of the first barycentric subdivision, equal to 1 at barycentres of cells of L and to 0 at all other barycentres. Then ℓ=1 on L, ℓ=0 on R, ℓ is Γ-invariant, and its pullback to N' is piecewise linear. Let Y=ℓ^{-1}(1/2).

A simplex of the subdivision is a chain of cells σ_0<…<σ_q, each a face of the next. Cells of L come first, because L is a subcomplex. If Y meets the simplex, some σ_p is in L and σ_{p+1} is not. None of σ_{p+1},…,σ_q is in R, because σ_p would then be in both. So σ_q has cyclic stabilizer, and this is the stabilizer of the chain. Hence Y is a Γ-CW complex of dimension at most d−1 with cyclic stabilizers.

Let N'_+, N'_− and N'_0 be the compact polyhedra in N' where ℓ≥1/2, ℓ≤1/2 and ℓ=1/2. Then N×Λ⊂N'_+ and N×0⊂N'_−.

**Lemma B.** p^*[θ] restricts to zero in H^n(N'_0).

*Proof.* Every nontrivial element x of Γ lies in exactly one maximal cyclic subgroup, its centralizer. Such a subgroup V=⟨v⟩ is its own normalizer. Indeed if xVx^{-1}=V and x≠1, then x² commutes with v, so x² is a nontrivial element of V, and x commutes with x², so x∈V.

Attach to the universal cover of M, equivariantly, one cone for each maximal cyclic subgroup V, along a V-equivariant line (the axis of V). Use a mapping cylinder so that the lines become disjoint subcomplexes. Call the result E. Cones on contractible subcomplexes do not change the homotopy type, so E is contractible. For a nontrivial cyclic H the fixed set E^H is one point, the cone vertex of the maximal cyclic subgroup containing H. So E is a classifying space for the family of cyclic subgroups. This is the construction in [Lück and Weiermann, Corollary 2.11](https://arxiv.org/pdf/math/0702646). E/Γ is M, up to the mapping cylinder, with 2-discs attached along circles. Since H^{n+1}(D²,S¹)=0 for n≥2, H^n(E/Γ)→H^n(M) is onto. Choose a class Θ over [θ].

Y has cyclic stabilizers, so there is a Γ-map Y→E. Let Ñ'_0 be the part of Ñ' over N'_0. The two Γ-maps Ñ'_0→Y→E and Ñ'_0→(universal cover of M)→E are Γ-homotopic, because Ñ'_0 is a free Γ-CW complex and E is contractible. So the restriction of p^*[θ] to N'_0, which is the pullback of Θ along the second map, is also its pullback along N'_0→Y/Γ→E/Γ. It factors through H^n(Y/Γ), which is zero because dim Y/Γ ≤ d−1 < n. ∎

By Mayer–Vietoris there is ϑ∈H^n(N') that equals p^*[θ] on N'_+ and 0 on N'_−. Its restriction to N×Λ is p^*[θ]≠0 and its restriction to N×0 is 0. But the two inclusions of N into N×[0,Λ] are homotopic. This contradiction proves n≤d−1. ∎

## Remarks on the addendum

1. *Why it is shorter.* The state (position, spent budget) does not record the clock, so all cuts are slices of one map N×[0,Λ]→S. No comparison of consecutive cuts is needed, so J_i, Lemma 2 and the product complex of dimension 2d disappear. The other gain is Lemma B, which replaces Borel cohomology by an honest quotient and saves one more dimension.
2. *Sharpness.* With all caps tight the bound is n≤D−1. The suspension of M in section 2 attains it. With surplus caps I do not know whether n=D+m_s−1 occurs. The first open cases are a closed hyperbolic surface with D=2 and one surplus cap, and a closed hyperbolic 3-manifold with D=3 and one surplus cap.
3. *A known special case.* For D=2 and tight caps the bound says that no closed hyperbolic surface occurs. This agrees with the theorem that [hyperbolic diagram groups are free](https://ar5iv.labs.arxiv.org/html/1505.02053), since [diagram groups](https://arxiv.org/abs/math/0301225) are fundamental groups of spaces of positive paths in directed 2-complexes.
4. *The same proof gives more.* Let Γ be torsion-free with infinite cyclic centralizers of nontrivial elements, K a compact polyhedron, BΓ a CW complex, and K→P_b→BΓ continuous maps. Then the composite is zero on H^n with coefficients F_2 for every n ≥ max(2, D+m_s). Replace M by K in A1 and [θ] by a class of BΓ.
5. *Where I would attack it.* Lemma B, in particular that no cell adjacent to L across Y lies in R, and that the two maps to E are Γ-homotopic. Then Lemma A, where the two clocks s and s' differ. Scripts 3, 4 and 6 test these points only in small cases.
