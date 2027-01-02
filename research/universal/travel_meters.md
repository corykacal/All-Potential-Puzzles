> Provisional. Written by one author and not independently reviewed. Do not cite as settled.

**Status: REFUTED (the universal constant does not exist). Written proof, not Lean checked, not machine checked, not refereed.**

# No constant number of travel meters reaches every finite homotopy type

This answers target C negatively, and the entry "A constant number of meters for every finite homotopy type" in open_questions.md. The task asked for a construction. The attempt failed for a structural reason, and that reason is the proof below.

## Statement

Let Q be a compact polyhedron of dimension at most D, and a, e points of Q. Let P be the space of all continuous maps γ:[0,1]→Q with γ(0)=a, γ(1)=e, in the uniform topology. Let φ_1,…,φ_m be continuous real functions on Q (for example linear projections), and b_1,…,b_m ≥ 0. Put V_j(γ)=total variation of φ_j∘γ and

  P_b = {γ∈P : V_j(γ) ≤ b_j for all j}.

**Theorem.** Let M be a closed hyperbolic n-manifold, n≥1. If there are continuous maps f:M→P_b and g:P_b→M with g∘f homotopic to the identity, then

  n ≤ 2(D+m)+1.

In particular, if P_b is homotopy equivalent to M, or to a disjoint union of M with anything, then n ≤ 2(D+m)+1.

**Corollary (D=3).** For every m, no point-in-a-housing puzzle in R^3 with m caps on total variations has solution space homotopy equivalent to a closed hyperbolic n-manifold with n ≥ 2m+8. Closed hyperbolic manifolds exist in every dimension n≥2 and are finite simplicial complexes up to homeomorphism. So no absolute constant m works for all finite complexes. Any construction universal for n-dimensional complexes needs m ≥ (n−7)/2. Eleven meters fail from dimension 30 on.

Every compact polyhedral housing, every choice of projections and every budget is covered: nonconvex rooms, position memory, non-additive gates, tight budgets and large backtracking. The argument uses only that each V_j is lower semicontinuous and additive under concatenation. D may also be the dimension of the configuration space of a many-piece mechanism, if that space is a compact polyhedron. So degrees of freedom plus additive meters must grow at least linearly with n.

It does not contradict the known constructions. Tori, products of graphs, spheres and wedges of spheres are not closed hyperbolic manifolds of large dimension. The upper bound 2h(h−2)+5 of universal_layers.md, with h=n+1, is larger than (n−7)/2.

## Idea

Cut every path at time t. The state at the cut is the position and the spent budgets, a point of a space of dimension d=D+m. With the state fixed, pasts and futures can be exchanged freely. So loops of pasts commute with loops of futures in π_1(M). In a closed hyperbolic group two commuting subgroups cannot both be noncyclic. So over each state either the past or the future carries almost nothing. At t=0 the future carries everything and at t=1 the past does. The fundamental class of M would have to pass from future to past across a region over which both are small, and that region has dimension bounded in terms of d.

## Proof

Suppose n ≥ 2d+2, where d=D+m. Write Γ=π_1(M). Facts about Γ: it is torsion-free and the centralizer of each nontrivial element is infinite cyclic. Consequences for subgroups A, B of Γ commuting elementwise:

* (Γ1) If A is not cyclic then B is trivial. ("Cyclic" includes trivial.)
* (Γ2) If A and B are both cyclic then AB is abelian, hence cyclic.

Cohomology has coefficients F_2. Write H_Γ for Borel equivariant cohomology, H_Γ(X)=H(EΓ×_Γ X).

### Step 0. Compactness and choice of scale

V_j(γ|[s,t]) is jointly lower semicontinuous in (γ,s,t): finitely many sample points in the open interval approximate any partition sum. So P_b is closed in the metric space P. M is an ANR, so g extends continuously to an open neighborhood W of P_b in P. Keep the name g.

Write γ_y=f(y). The family {γ_y : y∈M} is compact, hence equicontinuous. Let K* be the set of all **exact splices**
 γ_y|[0,t] * γ_{y'}|[t,t'] * γ_{y''}|[t',1], 0≤t≤t'≤1,
whose values agree at t and at t' and with V_j(first)+V_j(second)+V_j(third) ≤ b_j for all j. By lower semicontinuity the parameter set is closed in a compact set, so K* is compact, and K*⊂P_b.

Fix ε_M smaller than the injectivity and convexity radii of M. Two maps into M that are pointwise closer than ε_M are homotopic, and a map with image in an ε_M-ball is null-homotopic. Since K* is compact there is ρ>0 such that α∈K* and dist(α,β)<ρ imply β∈W and dist(g(α),g(β))<ε_M/4.

Q is a compact ANR, so for some κ>0 there is a continuous c(p,q,s)∈Q for dist(p,q)<κ, 0≤s≤1, with c(p,q,0)=p, c(p,q,1)=q, c(p,p,s)=p. The diameter of c({(p,q)}×[0,1]) tends to zero uniformly as dist(p,q)→0.

Choose r≥2 and t_i=i/r. Taking r large makes all γ_y vary by as little as we like on intervals of length 2/r, uniformly in y. Note that ρ was chosen before r.

### Step 1. Recording budgets continuously

V_j(γ_y|[0,t]) is only semicontinuous in y, so it cannot serve as a state. Instead let
 M' = {(y,h^0,…,h^r) : h^i∈∏_j[0,b_j], h^0=0, h^r=b, h^i_j−h^{i−1}_j ≥ V_j(γ_y|[t_{i−1},t_i]) for all i,j}.
This is compact by semicontinuity. Its fiber over each y is compact and convex, and is nonempty because V_j(γ_y)≤b_j. By the Vietoris–Begle theorem the projection M'→M is an isomorphism on Čech cohomology.

Let N be a compact polyhedral neighborhood of M' in M×∏_i∏_j[0,b_j] (with h^0=0, h^r=b still imposed), to be taken small. Let p:N→M be the projection and [θ] the generator of H^n(M). **Then θ:=p^*[θ]∈H^n(N) is nonzero**, since its restriction to M' is nonzero.

The maps σ_i:N→S:=Q×∏_j[0,b_j], σ_i(y,h)=(γ_y(t_i),h^i), are continuous, and dim S ≤ d.

### Step 2. Approximate splices

For u=(y,h), v=(y',h'), w=(y'',h'') in N write γ_u=γ_y and so on. For 0<i<r define G_i(u,w)∈P by

* γ_u on [0,t_i],
* c(γ_u(t_i), γ_w(τ), r(τ−t_i)) for τ in [t_i,t_{i+1}],
* γ_w on [t_{i+1},1].

Put G_0(u,w)=γ_w and G_r(u,w)=γ_u. Define J_i(u,v,w) by joining γ_u to γ_v in the same way after t_i, and then γ_v to γ_w after t_{i+1}. For i=0 omit the first join and u. For i+1=r omit the second join and w.

**Lemma 1.** For r large, and then N close enough to M' and ε small enough, the following holds. If σ_i(u),σ_i(w) are ε-close then G_i(u,w) is defined and within ρ of K*. If u,v,w are pairwise ε-close under both σ_i and σ_{i+1}, then J_i(u,v,w) is defined and within ρ of K*.

*Proof.* Fix r so large that each connecting piece c(p,γ(τ),·), with p within twice the oscillation of γ, stays within ρ/2 of γ(τ). Suppose the claim for J_i fails for this r, with neighborhoods N_k shrinking to M' and ε_k→0. There are finitely many i, so fix one and pass to limits (y,h),(y',h'),(y'',h'')∈M'. In the limit the positions at t_i agree, those at t_{i+1} agree, and h^i=h'^i=h''^i, h^{i+1}=h'^{i+1}=h''^{i+1}. The exact splice of the three limit paths costs in meter j at most
 h^i_j + (h'^{i+1}_j−h'^i_j) + (b_j−h''^{i+1}_j) = b_j,
so it lies in K*. The limit of the J_i is within ρ/2 of that exact splice, a contradiction. G_i is the same with one cut. ∎

All the J_i and G_i below are values of this kind, so g is defined on them. By taking r larger at the start and N, ε smaller, we also get pointwise distance below ε_M, after applying g, between

* gG_i(u,w) and gJ_i(u,w,w),
* gG_{i+1}(u,w) and gJ_i(u,u,w),
* gG_i(u,u), gJ_i(u,u,u) and g(γ_u),
* gJ_i(u,v,w) and gJ_i(u,v',w).

In each case the two paths differ only on [t_i,t_{i+2}]. There all the positions concerned lie within a distance that tends to zero as r→∞, ε→0. Both paths are near K*, so the choice of ρ applies (use a smaller ρ and the triangle inequality).

Triangulate S by T with mesh below ε. Let s_i:N→T be a simplicial approximation to σ_i on a subdivision of N. If s_i(u) is in the open star of a vertex v then so is σ_i(u). So **if s_i(Z) lies in one open vertex star, then G_i is defined on Z×Z.**

### Step 3. Past and future subgroups

Let Z⊂N be path connected with s_i(Z) in one open vertex star, and z∈Z. Let λ_i(Z) and ρ_i(Z) be the images of π_1(Z,z) in Γ under u↦gG_i(u,z) and w↦gG_i(z,w). Moving z along a path changes each only by an isomorphism of fundamental groups of M, so "trivial" and "cyclic" make sense for them.

* They commute elementwise, since both come from one map Z×Z→M.
* The diagonal u↦gG_i(u,u) is ε_M-close to u↦g(γ_u)=gf(p(u)), and gf≃id. So the image of p_*:π_1(Z)→Γ is, up to isomorphism, the image of the product homomorphism.
* If Z_1⊂Z then λ_i(Z_1)⊂λ_i(Z) up to conjugacy, and similarly for ρ_i.
* λ_0(Z) is trivial and ρ_r(Z) is trivial.

If also s_{i+1}(Z) lies in one open star, use the map Z³→M, (u,v,w)↦gJ_i(u,v,w). It gives three commuting homomorphisms λ,μ,ν from π_1(Z). **Here μ=1**, because v↦gJ_i(z,v,z) stays in a small ball. By the closeness list, λ_i=λ, ρ_i=μν=ν, λ_{i+1}=λμ=λ, ρ_{i+1}=ν, up to change of basepoint.

**Lemma 2.** If p_*π_1(Z) is not cyclic, then exactly one of λ,ν is trivial and the other is not cyclic. In particular λ_i(Z) is noncyclic exactly when λ_{i+1}(Z) is.

*Proof.* If both are nontrivial, each lies in the centralizer of a nontrivial element of the other, so both are cyclic. By (Γ2) the product is cyclic, a contradiction. So one is trivial and the other has the noncyclic image. ∎

### Step 4. Low-dimensional Γ-complexes

Let Ñ→N be the pullback by p of the universal cover of M. Γ acts freely and H_Γ(Ñ)=H(N).

For a simplicial map s:N→T' let X(s) be the quotient of Ñ collapsing each component of each fiber of Ñ→N→T' to a point. Over an open simplex δ the preimage is δ times a fiber, and for a face δ'<δ the simplexwise linear retraction sends each component over δ to one component over δ'. So X(s) is a Γ-CW complex of dimension at most dim T'. Its cells are the components of preimages of open simplices. Each cell maps injectively to T', so its stabilizer fixes it pointwise. The stabilizer of the cell given by a component C⊂N of s^{-1}(int δ) is the image of p_*:π_1(C)→Γ, up to conjugacy. The quotient map Ñ→X(s) is equivariant. Stabilizers and the groups λ, ρ can only grow on passing from a cell to a face, because the retraction is homotopic to the inclusion within the preimage of an open vertex star.

**Lemma 3.** Let X be a Γ-CW complex of dimension at most k and A a subcomplex such that every cell outside A has cyclic stabilizer. Then H^j_Γ(X,A)=0 for j≥k+2. So H^j_Γ(X)→H^j_Γ(A) is an isomorphism for j≥k+2.

*Proof.* Filter by skeleta. The relative groups are products of H^{j−q}(B Stab), q≤k, which vanish for j−q≥2. ∎

Put X_i=X(s_i), of dimension at most d. Let L_i, R_i be the unions of the cells with λ_i(C) noncyclic, respectively ρ_i(C) noncyclic. They are subcomplexes, and disjoint by (Γ1). Any other cell has cyclic stabilizer by (Γ2). Since n≥d+2, Lemma 3 gives
 H^n_Γ(X_i) ≅ H^n_Γ(L_i)⊕H^n_Γ(R_i).
Let θ_X denote the image of [θ]∈H^n(BΓ)=H^n(M) in H^n_Γ(X). Let θ_i^L∈H^n_Γ(X_i) be the class restricting to θ on L_i and to 0 on R_i. Pull it back along Ñ→X_i to a class θ_i^L∈H^n(N).

* **i=0:** λ_0 is trivial, so L_0=∅ and θ_0^L=0.
* **i=r:** ρ_r is trivial, so R_r=∅ and θ_r^L=θ.

### Step 5. The split does not change

Fix i<r. The map (s_i,s_{i+1}):N→T×T is piecewise linear. Triangulate N and T×T, subdividing the product cells, so that it is simplicial. Let X be the resulting complex X((s_i,s_{i+1})), of dimension at most 2d. Joint fiber components lie in fiber components of s_i and of s_{i+1}. So there are Γ-maps X→X_i and X→X_{i+1}, commuting strictly with the maps from Ñ. Each open cell of X goes into one open cell of each target.

Let A⊂X be the subcomplex of cells with noncyclic stabilizer. Take such a cell, given by D⊂N, lying over cells C_i of X_i and C_{i+1} of X_{i+1}. Those also have noncyclic stabilizers, so each lies in L or R. They lie on the same side. If C_i∈L_i then ρ_i is trivial on C_i by (Γ1), hence on D. So ν=1 on D, and λ is noncyclic on D by Lemma 2. Since λ_{i+1}(C_{i+1})⊃λ_{i+1}(D), it is noncyclic and C_{i+1}∈L_{i+1}. The other side is symmetric. So A=A^L⊔A^R, where A^L maps into L_i and L_{i+1}, and A^R into R_i and R_{i+1}.

The pullbacks of θ_i^L and θ_{i+1}^L to H^n_Γ(X) therefore have the same restriction to A, namely θ on A^L and 0 on A^R. Since n≥2d+2, Lemma 3 makes restriction to A injective in degree n. So the two pullbacks agree in H^n_Γ(X), hence in H^n(N): θ_i^L=θ_{i+1}^L.

Chaining from i=0 to r gives 0=θ_0^L=θ_r^L=θ≠0, a contradiction. ∎

## What is used from outside

Standard facts: ANR extension, Vietoris–Begle, simplicial approximation and triangulation of PL maps, Borel cohomology of Γ-CW complexes, centralizers in closed hyperbolic manifold groups, existence of closed hyperbolic manifolds in every dimension (Borel's arithmetic examples). No step uses a repository note. Comparison figures come from universal_layers.md and universal_axes.md.

Only three properties of M matter: closed manifold of dimension n, aspherical, and centralizers of nontrivial elements of π_1 infinite cyclic. (F_2-orientability is automatic.) Closed negatively curved manifolds therefore also work.

## Attacks tried on the proof

* *Variation is not continuous in the path.* This is why M' carries independent budget variables. A continuous selection h(y) need not exist.
* *Spliced paths may exceed the cap or jump.* They need not be legal. They only need to lie in W, which Lemma 1 gives by compactness.
* *Circular choice of mesh.* K* ranges over all cut times, so ρ is fixed before r.
* *Gluing classes over an overlap is ambiguous.* A plain Mayer–Vietoris argument has this gap. The split is made in H^n_Γ(X_i), where Lemma 3 makes it unique.
* *Known positive results.* Tori have commuting noncyclic subgroups, so (Γ1) fails. Spheres are not aspherical. The sphere family in two_meter_sphere.md and the frames in universal_axes.md are consistent with the theorem.

The step most worth an independent check is Step 5 with Lemma 2: the past/future side of a joint cell agrees at consecutive cuts, including μ=1. Next is Lemma 1.

## What remains

1. **Growth rate.** Linear lower bound (n−7)/2 against the quadratic upper bound 2(n+1)(n−1)+5 for n-dimensional complexes.
2. **Sharper constant.** Cutting by a clock that advances with time plus spent budget should make consecutive states close, replace 2d by d+1 in Step 5, and give n ≤ D+m+2. This is NOT proved here.
3. **Restricted classes.** The obstruction lives in π_1. Whether a constant m suffices for all simply connected finite complexes, all products of spheres, or all joins is untouched. No new positive class is proved here.
4. **Uncapped or non-additive readings.** Meters that are not additive under concatenation are not covered.

## Prior work

A few web searches found no statement of this theorem; this is not a priority claim. Related: [Ziemiański](https://arxiv.org/pdf/1502.04498) realizes every finite homotopy type as a component of an execution space, with the number of processes equal to the number of vertices, so the dimension is unbounded there too. [Kotschick and Löh](https://arxiv.org/abs/0806.4540) use commuting subgroups to obstruct maps of nonzero degree from products onto negatively curved manifolds. Step 3 uses the same commuting principle.

Nothing was machine checked. There is no script, because the content is a limiting and homological argument.
