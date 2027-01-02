> Status: **written**, no second reading. What can be read is in [body_readings.md](body_readings.md).

# Which closed manifolds cannot be read by free bodies?

## 1. Conventions

G = SE(3)^n acts on itself from the left. A reading r: X -> K has fibers F_y = a_y F, symmetry group H = {g: gF = F}, which is compact, and pose bundle P = {(y,a): aH = b(y)}, a principal H-bundle over K ([tracking_fibers.md](tracking_fibers.md), Theorem 1 and Lemma 2). K is a closed connected d-manifold. The device is *smooth* if K is smooth and r is a smooth submersion on the open set X. It *resets* if P has a section, which by section 5 of that note means that every hidden pose returns exactly whenever the reading returns, for all continuous requests. Replace P by the component P_0 of (o,e). It is a principal bundle for an open subgroup H_1 of H, and it still covers K.

## 2. What the pose bundle can be

**Lemma 1.** The identity component of H is, after conjugation, S_1 x ... x S_k x T. Each S_j is isomorphic to SO(3), and its projection to SO(3)_i is an isomorphism for every i in a block I_j. T is a torus in the product of circles SO(2)_i over the other coordinates.
*Proof.* H is compact, so it fixes a point for each body and lies in SO(3)^n. A simple ideal s of its Lie algebra maps to each so(3)_i by zero or onto. Where it is onto, everything that commutes with s maps to zero. So the simple ideals and the centre live in different coordinates. A connected group with Lie algebra the graph of automorphisms of so(3), which are inner, is the graph of the same conjugations, so it is SO(3). QED

**Lemma 2.** Let K be simply connected. Then P_0 is a product over K of trivial SO(3)-bundles and a T-bundle P_T. The characteristic classes c(χ) in H^2(K;Z) of P_T, for χ in the character lattice of T, are sums of classes 2u_i with u_i^2 = 0.
*Proof.* P_0/H_0 -> K is a connected covering, so H_1 = H_0. The associated G-bundle is trivial, since b takes values in G/H. So every associated SO(3)_i-bundle is trivial. For i in I_j it is the S_j-part of P_0. For the other i, let E_i be the plane bundle of the i-th circle. Then E_i + (trivial line) is a trivial R^3-bundle, so E_i is pulled back from the tangent bundle of the two-sphere by a map ψ_i: K -> S^2, and c(E_i) = 2u_i with u_i = ψ_i^*[S^2]^*. Characters of T are restrictions of characters of the product of circles. QED

**Theorem 1.** Let K be read by a device (no smoothness needed). Then the tangent sphere fibration of K becomes fibre homotopically trivial after pulling back to P_0. If the device is smooth, q^*TK is a trivial vector bundle over P_0.
*Proof.* Fix f in F = F_o and a small chart ball B around o. Lemma 2 of the other note gives σ: B -> X continuous with σ(o) = f and r(σ(z)) = z. By compactness of P, pσ(z) lies in X for all p in P_0 and z in B, if B is small. Put Φ(p,z) = (q(p), r(pσ(z))). Then Φ(p,o) lies on the diagonal. For z != o, σ(z) is not in F, so pσ(z) is not in pF = F_{q(p)}, and Φ(p,z) is off the diagonal. At p = e the map is z -> z. So Φ is a fibrewise map of degree one from P_0 x S^{d-1} to the tangent sphere fibration, and P_0 is connected. In the smooth case, dr at pf composed with left translation by p maps T_fG onto T_{q(p)}K with the constant kernel T_fF. QED

**Corollary 1 (reset).** A manifold read with reset has a fibre homotopically trivial tangent sphere fibration, and a smooth device with reset forces a trivial tangent bundle. By Milnor and Spanier, the spheres read with reset are S^1, S^3 and S^7 at most.

**Corollary 2.** Let K be simply connected with no class y != 0 in H^2(K;Z) such that y^2 = 0. Then every device on K resets. So Corollary 1 applies.
*Proof.* H^2(K;Z) has no torsion. So all u_i = 0, P_T is trivial and P_0 has a section. QED

So among spheres only dimensions 1, 2, 3 and 7 are left. CP^m for m >= 2, all quaternionic projective spaces and the Cayley plane are excluded for every number of bodies, because their Euler characteristic is not zero. This covers CP^2, listed as unknown in section 8 of the other note, and it contains its Theorem 3 (there H^2(K;Q) = 0). Theorem 1 passes to coverings: if the universal cover of a closed K satisfies Corollary 2 and is a closed manifold, its tangent sphere fibration is trivial. So every quotient of a sphere by a free finite group, read by bodies, has dimension 1, 2, 3 or 7.

**Theorem 2.** If a simply connected K is read by bodies, all its Stiefel-Whitney classes vanish.
*Proof.* Mod 2 the classes c(χ) vanish. So the transgression is zero on H^1(T;Z_2), which generates H^*(T;Z_2), and the spectral sequence of P_T -> K collapses. Hence q^* is injective on mod 2 cohomology. The classes are invariants of the tangent sphere fibration, so Theorem 1 gives q^*w(K) = 1. QED

**Theorem 3 (dimension four).** If a smooth device reads a closed simply connected smooth 4-manifold K, then the intersection form of K is even and χ(K) is divisible by 4.
*Proof.* Theorem 2 gives the first claim. So K has a spin structure with SU(2)-bundles S^+ and S^-, and c_2 = -(3σ ± 2χ)/4, where σ is the signature. Over P_T the bundle TK is trivial, so both pulled back bundles are the trivial bundle twisted by one real line bundle θ, and q^*c_2 is θ^4 mod 2. Now θ comes from a character χ with c(χ) = 2u. The square of the line bundle with class q^*u has a canonical trivialization over P_T, whose square roots give θ. So θ^2 = q^*u mod 2 and θ^4 = q^*(u^2) = 0, since the form is even. As q^* is injective mod 2, both numbers c_2 are even, so 3σ + 2χ is divisible by 8. An even unimodular form has σ divisible by 8, so 4 divides χ. QED

The converse of Theorem 3 holds, see `body_readings.md`. So for a K3 surfaces and b copies of S^2 x S^2 in a connected sum, the sum is read exactly when a + b is odd.

## 3. Lower bounds for the number of bodies

**Theorem 4.** Let d be 3 or 7, and let a smooth device of n bodies with reset read K^d, where 6n < 2d + 1. Then b_0 + b_1 + ... + b_{(d-1)/2} is even, with Betti numbers mod 2.

*Consequences.* One body does not read S^3, whatever the symmetry (Corollary 2 makes every device on S^3 reset). Two bodies do not read S^7. Since two bodies read S^3 and three read S^7, these are the exact numbers.

*Proof.*
1. *Framed bordism.* A framing of TK (not only a stable one) gives a class [K,τ] in the stable stem π_d^s, cyclic of order 24 or 240, generated by S^d with the quaternion or octonion framing. Claim: the parity of [K,τ] is the parity of s(K) = b_0 + ... + b_{(d-1)/2}. Add copies of S^d with its framing, reversed, until the class is zero. Then K together with k spheres bounds a stably framed W of dimension d+1. TW is stably trivial and framed on the boundary by the normal and τ, so its relative Euler number χ(W) is even. By Kervaire and Milnor (Groups of homotopy spheres I, Lemma 5.9), s(∂W) + χ(W) has the parity of the rank of the intersection form of W mod 2. That form is alternating, since the Wu class of W is zero, so the rank is even. Hence s(K) + k is even.
2. *The embedding.* By a small change, choose a smooth section of r near y -> s(y)f and translate by f^{-1}. This gives a smooth embedding β: K -> G transverse to the left-invariant plane field of V = T_fF f^{-1}, so its normal bundle has the framing V. G is open in R^{6n}, since SO(3) x R^3 is an open tube around an embedded RP^3 in R^6. So K is a framed submanifold of R^{6n} of codimension c = 6n - d <= d. Its class lies in the image of π_{6n}(S^c) -> π_d^s. The operation Sq^{d+1} vanishes on classes of degree c <= d, so the class has Hopf invariant zero. This means it is even.
3. *Comparison.* The framing of step 2 is δ(β(y)) applied to τ + V, where δ: G -> SO(6n) compares left translation with R^{6n}, and τ is the framing of TK given by g/V. G has the homotopy type of (RP^3)^n. For d = 7 and n = 2 this has dimension 6, and SO(12)/SO(7) is 6-connected, so δ can be moved into SO(7). Then the framing is that of an unstable framing of TK, and step 1 applies. For d = 3 and n = 1, every map RP^3 -> SO(6) is up to homotopy the standard inclusion of SO(3), or constant, times a map RP^3 -> S^3 -> Spin(6) of some degree m. The first factor is again unstable. The second changes the class by m·deg(β) times an odd class. For K = RP^3 and β the inclusion, the class is even by step 2 and s(RP^3) = 2, so m is even. So in all cases s(K) is even. QED

With one body and reset this excludes every closed orientable 3-manifold with b_1 (mod 2) even, for example the lens spaces L(p,q) with p odd. Without reset the lens spaces stay open: SO(3)/A_5, the Poincaré sphere, is read by one body, though b_1 = 0. Its pose bundle is SO(3) with group A_5.

The proof of Theorem 4 works for continuous devices whose fiber contains an open piece homeomorphic to a Euclidean space only after replacing the vector bundle framings by topological ones. This has not been written out.

## 4. Open

* A simply connected K with a square-zero class in H^2: is triviality of TK over one circle bundle needed, or can tori of higher rank read more? In dimension four one circle is enough.
* Which 3-manifolds with b_0 + b_1 even does one body read? The argument of Theorem 4 then gives no obstruction, but an h-principle for transverse embeddings in this dimension was not found.
* Whether two bodies read RP^7.

## 5. Sources

* J. Milnor, E. Spanier, [Two remarks on fiber homotopy type](https://msp.org/pjm/1960/10-2/pjm-v10-n2-p17-p.pdf), for the spheres with trivial tangent sphere fibration.
* Used from memory and to be checked against the papers in a second reading: M. Kervaire and J. Milnor, Groups of homotopy spheres I, Lemma 5.9, on semi-characteristics. The stable stems in degrees 3 and 7 are cyclic of order 24 and 240, with generators of Hopf invariant one given by the quaternion and octonion framings.
