> The [index](../../index/theorems.md) gives the current status of each statement. Status here: **written**, no second reading. The algebra of sections 3 and 4 is checked in [SphereFrames.lean](../../proofs/SphereFrames.lean), the explicit devices numerically in [body_readings.py](../../lab/body_readings.py).

# Which closed manifolds do free rigid bodies read?

**With exact reset, precisely the manifolds with trivial tangent bundle.** If K is such a manifold of dimension d, then n free bodies read it as soon as 6n >= 2d + 1. So two bodies read every closed orientable 3-manifold and three read the seven-sphere. For the spheres of dimension 3 and 7 these numbers are the least possible. Two bodies also read every closed nonorientable 3-manifold.

**Without reset more is possible, if the hidden poses share a turning symmetry.** Examples are S^2 x S^m for every m, and every closed simply connected 4-manifold that is spin and has Euler characteristic divisible by 4, such as a K3 surface.

What cannot be read is in [manifolds_converse.md](manifolds_converse.md). All this concerns prescribed sets of legal poses. No housing whose walls produce them is constructed.

## 1. Terms

G = SE(3)^n is the group of free motions of n bodies, of dimension 6n, with Lie algebra g. A pose of the bodies is an element of G, and a command g(t) moves every pose p to g(t)p. A *reading* is a continuous map r from an open set X in G, the legal poses, onto K. X must have compact closure. By [tracking_fibers.md](tracking_fibers.md), Theorem 1, one command can follow every request from all hidden poses at once exactly when the fibers are translates F_y = a_y F that depend continuously on y. The device is *smooth* if r is a smooth submersion. It *resets* if the command can be chosen so that each hidden pose returns exactly whenever the reading returns. K is always a closed connected smooth d-manifold, and TK is its tangent bundle.

**Tube lemma.** Let H be a compact subgroup of G with Lie algebra h, and let P be a compact submanifold of G with PH = P and P/H = K. Let V be a subspace of g of codimension d that contains h, and suppose p^{-1}T_pP + V = g for every p in P. Then K is the reading of a smooth device. If H is trivial, the device resets.

*Proof.* dim P = d + dim h, so p^{-1}T_pP and V meet exactly in h. Let V_0 be a complement of h in V and D the image of a small ball in V_0 under the exponential map. At (p,e) the map P x D -> G, (p,δ) -> pδ, has an invertible derivative. It is injective on P x {e} and P is compact, so for small D it is a diffeomorphism onto an open set X. Put r(pδ) = pH. The fiber over pH is pHD, a translate of F = HD. If H is trivial then P = {s(y)}, and the command s(c(t))s(c(0))^{-1} for the request c returns to e whenever c returns. QED

So everything is about placing P transversally to the left-invariant plane field D_V(a) = aV.

## 2. Reset means trivial tangent bundle

**Theorem 1.** Let 6n >= 2d + 1. If TK is trivial, n free bodies read K by a smooth device with reset. Conversely, if any number of bodies reads K by a smooth device with reset, TK is trivial.

*Proof of existence.*
1. *The plane field.* Give body k the screw that turns about the first axis at speed k. This is one element x of g. Let y turn every body about the second axis and slide it along that axis at the same speed. By `two_screws` in SphereFrames.lean, x and y generate the Lie algebra g. Since 6n - d >= 2, there is a subspace V of codimension d that contains x and y. So D_V is bracket generating. It is also real analytic and of constant growth, because it is invariant under left translation.
2. *The formal solution.* TG/D_V is the trivial bundle with fiber g/V. A trivialization of TK is a bundle isomorphism from TK to it over a constant map K -> G, and it lifts to an injective bundle map TK -> TG.
3. *The h-principle.* By Bhowmick, Theorem 4.3, immersions K -> G transverse to a bracket-generating D satisfy the C^0-dense parametric h-principle when dim K < dim G. This includes the case dim K = corank D needed here. For analytic D it is also Theorem 3 of del Pino and Shin. So there is an immersion s: K -> G for which TK -> TG/D_V is an isomorphism.
4. *Embedding.* Injective immersions are C^1-dense among immersions when dim G >= 2d + 1, and transversality survives a C^1-small change since K is compact. So s may be taken to be an embedding.
5. Apply the tube lemma to P = s(K) with H trivial.

*Proof of the converse.* By section 5 of tracking_fibers.md, reset gives a continuous s: K -> G with F_y = s(y)F. Fix f in F. The map dr at s(y)f, composed with left translation by s(y), maps T_fG onto T_yK with kernel T_fF, which does not depend on y. So TK is trivial. QED

**Where the hypotheses are used.**

* *The plane field must not be integrable.* For n = 1, d = 3 and V = so(3), a transverse map is an immersion of a closed 3-manifold in R^3, and there is none. The condition in step 1 excludes this.
* *The dimension is the critical one.* When dim K is less than the corank, holonomic approximation is enough for any plane field. Here both are equal, and that argument does not apply. Gromov's sketch for this case used a statement about horizontal curves that is false as stated, as del Pino and Shin explain. The two papers above replace it.
* *An immersion is not enough.* By Lemma 2 of tracking_fibers.md, y -> F_y must be injective. Step 4 is the only place that needs 6n >= 2d + 1. Steps 1 to 3 need only 6n >= d + 2. For S^3 and S^7 no device exists with fewer bodies (section 5), so the double points are a real obstruction.
* *Compactness of K* is used in steps 4 and 5.
* *The shape of the bodies* plays no part, since only their poses enter. Polyhedral bodies are allowed. What is not shown is that contacts of polyhedra can produce the set X. An arbitrary small change of X destroys the exact translates.

## 3. Two bodies read every closed 3-manifold

**Theorem 2.** Two free bodies read every closed 3-manifold by a smooth device, with reset exactly when it is orientable.

*Proof.* A closed orientable 3-manifold has trivial tangent bundle (Stiefel), so Theorem 1 applies. Let K be nonorientable, x = w_1(K), and let L be the line bundle with class x.

*A line field.* A nowhere zero section of 3L exists if its Euler class vanishes. That class has order two and lies in H^3(K; Z twisted by 3x = x), which is Z. So it vanishes. The section embeds L in the trivial R^3-bundle, so there is ψ: K -> RP^2 whose lines form L. Let E be the bundle of planes perpendicular to them.

*TK is E + (trivial line).* Rank three bundles over a complex of dimension three are determined by w_1 and w_2, because BO(3) = BSO(3) x BZ_2 and BSO(3) -> K(Z_2,2) is an isomorphism on homotopy up to degree three. Both bundles have w_1 = x. By Wu, w_2(K) = x^2, and w(E) = 1/(1+x) gives w_2(E) = x^2.

*The device.* Let H = O(2) be the stabilizer in SO(3) of the third axis, acting on the first body. Let V be the sum of V_1 = {(w,v): v_1 + w_1 = v_2 + w_2 = 0} for the first body, where w is the turning and v the sliding part, and V_2 = {v_3 = 0} for the second. V is invariant under H, contains h and generates g (checked exactly by the script). As a representation of H, g/V is the plane plus a trivial line. So V gives an invariant bracket-generating plane field of corank 3 on the 11-dimensional manifold G/H. The map K -> RP^2 = SO(3)/O(2) in G/H pulls its normal bundle back to E + (trivial line) = TK. Steps 3 and 4 above work in G/H, since 11 >= 7, and give an embedding of K transverse to this plane field. Its preimage P in G satisfies the tube lemma. Reset is impossible by Theorem 1. QED

The same argument proves a general rule. If K maps to G/H so that TK is the pullback of the bundle G x_H (g/V), for an H-invariant V that contains h and generates g, and if dim G/H >= 2d + 1, then n bodies read K.

## 4. Explicit devices, and bodies with a turning symmetry

Many bodies make the h-principle unnecessary. Let R_j(y) and t_j(y) be rotation and position of body j. The sliding part of its velocity in its own frame is R_j^{-1}dt_j. Its first coordinate is (R_j e_1)·dt_j. With t_j = c x_i e_k and a suitable R_j this is g(y)dx_i for any small function g on K, where the x_i are coordinates of an embedding of K. Sums of such terms give every 1-form.

**Spheres.** If e_1,...,e_7 are the imaginary units of the octonions, the fields x e_a on S^7 are tangent and orthonormal. Every tangent vector is a unique combination of them, over any commutative ring (`octonion_frame`, and `quaternion_frame` for S^3). The form dual to x e_a is a signed sum of four terms x_i dx_j - x_j dx_i, and each of the 28 pairs occurs once. A body with R e_1 = (x_i/2, -x_j/2, *) and t = (2x_j, 2x_i, 0) shows one such term. So 28 bodies read S^7, and 6 read S^3, by closed formulas. The script follows requests for several hidden poses and finds the reading again from the pose alone.

**Theorem 3.** Let ψ: K -> S^2 be smooth and P = {(y,R) in K x SO(3): R e_3 = ψ(y)}, a circle bundle over K. If TK becomes trivial after pulling back to P, then some number of free bodies reads K by a smooth device.

*Proof.* Let M_p: T_yK -> R^d be the trivialization, for p = (y,R). Embed K in R^N with coordinates x_i. The rows of M_p are sums of m(p)dx_i with smooth functions m on P. The circle H of rotations h about e_3 acts on P by R -> Rh. By Fourier approximation along these circles we may assume that each m is a finite sum of functions of weight k = 0, 1, 2,..., after a change so small that M_p stays invertible.

There are smooth maps Φ_k: SO(3) -> SO(3) with Φ_k(Rh) = Φ_k(R)h^k. They come from (z,w) -> (z^k,w^k)/|(z^k,w^k)| on the unit sphere of C^2, which covers SO(3). Take Φ_0 = 1. A function m of weight k has the form m(p) = σ(y)·Φ_k(R)e_1 with σ: K -> R^3 smooth, namely σ = mΦ_k e_1 + m'Φ_k e_2, where m'(p) is the value of m after a turn by π/2k (for k = 0 take σ = m e_1). Let σ_i be a coordinate of σ and c a bound larger than |σ_i|. Give two bodies the position t = c x_l e_i and the rotations S_±(y)Φ_k(R), where S_± turns by ±arccos(σ_i/c) about an axis perpendicular to e_i. Their first sliding coordinates add up to 2σ_i (e_i·Φ_k(R)e_1)dx_l. So finitely many bodies and a constant linear map λ: g -> R^d produce all rows of M_p.

Add a body with rotation R, and bodies at rest in rotation whose positions are the coordinates of K. Now p -> G is an embedding of P, and H acts on the right through h -> (h^{k_j}), an injective homomorphism. Put V = ker λ. Motions along the circles change no position, so V contains h, and λ maps the tangent spaces of P onto R^d. The tube lemma applies. QED

**Corollary 1.** Let L be a closed connected manifold. If TL becomes trivial after adding a trivial bundle, then S^2 x L is read by free bodies. In particular S^2 x S^m is read for every m, although S^m alone is not, unless m is 1, 2, 3 or 7.
*Proof.* Take ψ to be the projection. Then P = SO(3) x L, where TS^2 becomes trivial, and R^2 + TL is trivial. QED

The script runs S^2 x S^4 with 33 bodies.

**Corollary 2.** A product of two or more spheres is read by free bodies exactly when some factor has odd dimension or dimension two.
*Proof.* With an odd factor the tangent bundle is trivial (Kervaire). With a two-sphere use Corollary 1. Otherwise the product is simply connected, H^2 is zero and the Euler characteristic is not, and Corollaries 1 and 2 of manifolds_converse.md apply. QED

**Theorem 4.** A closed simply connected smooth 4-manifold K is read by some number of free bodies, by a smooth device, exactly when its intersection form is even and χ(K) is divisible by 4.

*Proof.* The conditions are necessary by Theorem 3 of manifolds_converse.md. Let them hold. Then b_2 = χ - 2 is 2 mod 4. A definite even unimodular form has rank divisible by 8, so the form is indefinite and contains a primitive u with u^2 = 0. As u^2 = 0, there is ψ: K -> S^2 with ψ^*[S^2]^* = u. K is spin, with SU(2)-bundles S^+ and S^- for which c_2 = -(3σ ± 2χ)/4, where σ is the signature. Both numbers are even, since 8 divides σ. Let S be one of them, c_2(S) = 2m, and choose β in H^2(K) with βu = m.

There is an SU(2)-bundle B on K x S^2 with c_2(B) = βu x 1 + β x [S^2]^*. The only obstruction is Sq^2 of this class mod 2, which is β^2 x [S^2]^* = 0, since the form is even. Pull B back by y -> (y, ψ(y)) and y -> (y, -ψ(y)). The results have c_2 = 2βu and 0, so they are S and the trivial bundle. K x S^2 without these two sections retracts to P, the circle bundle between them, and both retract projections are q: P -> K. So q^*S is isomorphic to the pullback of the trivial bundle. Hence q^*S^+, q^*S^- and q^*TK are trivial, and Theorem 3 applies. QED

So the connected sum of a K3 surfaces and b copies of S^2 x S^2 is read exactly when a + b is odd. A K3 surface has signature -16. So readings can have nonzero Pontryagin classes, which reset excludes.

## 5. How many bodies

| K | Bodies |
|---|---|
| any K, as a lower bound | at least (d+1)/6, since K times an open set of dimension 6n - d is open in the noncompact G |
| TK trivial | (2d+1)/6 rounded up is enough |
| S^1, torus | 1 |
| every closed 3-manifold | 2 is enough |
| S^3, and with reset every orientable 3-manifold with b_1(K;Z_2) even | exactly 2 |
| S^7, and with reset every 7-manifold with b_0+b_1+b_2+b_3 odd (Betti numbers mod 2) | exactly 3 |
| SO(3)^n | n is enough, one fewer than the general count |

The exact entries use Theorem 4 of manifolds_converse.md. For the last row take P = SO(3)^n, with H trivial and V the sliding motions.

## 6. Open

* Find the number of bodies in Theorem 3. The proof gives a finite but large number.
* Decide which 3-manifolds one body reads. An h-principle for transverse embeddings of K^3 in SE(3) would remove the double points whenever their number mod 2 vanishes. None was found.
* Treat general closed manifolds that are neither simply connected nor of dimension at most three.
* Build walls for even one device beyond surfaces.

## 7. Sources

* A. Bhowmick, [The h-principle for maps transverse to bracket-generating distributions](https://arxiv.org/abs/2205.04323), Theorems 4.1 to 4.3.
* Á. del Pino, T. Shin, [Microflexiblity and local integrability of horizontal curves](https://arxiv.org/abs/2009.14518), Theorem 3.
* For orientable 3-manifolds: [Bais and Zuddas](https://arxiv.org/abs/2207.12881).
* Kervaire's theorem on products of spheres, as Theorem 1.1 in M. Parton, [Explicit parallelizations on products of spheres](https://arxiv.org/abs/math/0009156).
* From memory: Whitney's general position, Wu's formula, the homotopy of BSO(3) and HP^∞, and the classification of indefinite even forms.
