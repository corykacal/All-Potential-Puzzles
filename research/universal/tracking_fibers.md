> The [index](../../index/theorems.md) gives the current status of each statement.

**Status: PROVED UNDER HYPOTHESES** (tracking criterion, feedback, listed exclusions and constructions). **PARTIAL** for the full list of readings K for a fixed G such as SE(3)^n.

# One command from every hidden pose, for Lie group controls

## 0. What was already known in the repo

* `hidden_control.md`: G = R^n x T^m acting on itself.
* `advance_control.md`, Theorem 3: the translate criterion for **compact** G. `spine_control.md`: resets for compact G.

New here: noncompact G (in particular SE(3)^n), the exact property that replaces commutativity and compactness, the possible readings K, feedback, and failures.

## 1. Model

G is a connected Lie group acting continuously on a locally compact metrizable pose space M. The legal set X is locally closed in M, K is a connected finite polyhedron, r: X -> K is a continuous surjection, and F_y = r^{-1}(y).
A command is a continuous path g(t) in G with g(0)=e; it moves every pose p to g(t)p. A request is a continuous path c:[0,1] -> K.
The command *tracks* c if, for every p in F_{c(0)} and every t, g(t)p lies in X and r(g(t)p)=c(t).
Fix o in K and put F=F_o, H={g: gF=F}, S={g: gF is contained in F}. Call F **incompressible** if S=H.
(Body-frame controls p -> pg on M=G are the same model after inversion.)

## 2. Tracking criterion

**Lemma 1.** F incompressible holds whenever the action is proper and F has compact closure in M. In particular it holds for SE(3)^n acting on the poses of n bodies, and for any G acting on itself, if X has compact closure.

*Proof.* Let gF be in F. Then g lies in T={g: g cl(F) is in cl(F)}. T is a closed semigroup, and properness makes it compact. Some powers g^{n_k} converge with n_{k+1}-n_k tending to infinity, so g^{m_k} -> e with m_k>=1, and g^{m_k - 1} -> g^{-1} lies in T. Hence g cl(F)=cl(F). Put C=cl(F)\F. From gF in F we get C in gC, so g^{-1}C is in C. C is compact because F is locally closed (closed in X). The same argument applied to g^{-1} and C gives gC=C. So gF=F. QED

**Theorem 1.** Suppose F_o is incompressible for one o. The following are equivalent.

1. For every request there is a command, possibly chosen with the whole request known, that tracks it.
2. Every F_y equals a_y F for some a_y in G, and b(y)=a_y H is continuous from K to G/H.
3. One causal rule tracks every request, and at each time g(t)F_{c(0)}=F_{c(t)}.

2 => 3 => 1 needs no incompressibility and no compactness.

*Proof.* H is closed: F is locally closed, so C=cl(F)\F is closed and H=Stab(cl F) ∩ Stab(C).
1 => 2. Requests from o to y and back give g F in F_y and g'F_y in F. Then g'g is in S=H, so F=g'gF is in g'F_y, which is in F. Hence F_y=g'^{-1}F. So all fibers are translates, and all are incompressible. On any request the command gives g(t)F_{c(0)} in F_{c(t)}, and the same argument with a return request gives equality. Thus b(c(t))=g(t)b(c(0)), which is continuous in t. If b were discontinuous, some sequence y_n -> y in one closed simplex would have b(y_n) outside a neighborhood of b(y); a path through the y_n ending at y contradicts continuity along paths.
2 => 3. G -> G/H is a locally trivial principal bundle since H is closed. Lift b∘c causally: cover the compact set b(K) by finitely many charts with local sections, follow the first suitable chart until leaving a ball of fixed radius in K, then switch, correcting by a constant on the right in H. Uniform continuity gives finitely many switches. This gives a(t) with a(t)H=b(c(t)). Put g(t)=a(t)a(0)^{-1}. Then g(t)F_{c(0)}=a(t)F=F_{c(t)}. QED

**Where the old proof used special structure**

| Step in hidden_control.md | What is really needed |
|---|---|
| A shift of F into itself is onto | Incompressibility. Proper action plus compact closure suffices. Commutativity is irrelevant. |
| H closed | Only that F is locally closed. |
| H compact | Proper action plus compact closure. |
| Lifting through G -> G/H | True for every closed H. No Smith form or homomorphic splitting is needed, and H need not be normal. |
| K maps with nonzero degree to a torus | Uses that invariant forms on R^n x T^m are closed. False for noncommutative G (Section 4). |

If incompressibility fails, condition 1 is only the tautology that every path in K from y lifts, from (y,e), to {(z,g): gF_y is in F_z}. I have no better criterion there.

## 3. Failures of the generalisation

**Example 1 (action not proper; 1 holds, 2 fails).** G=T x R_{>0} acts on T x R^2 by (s,c)(y,x)=(y+s,cx). Put q(y)=2+cos 2πy and X={(y,x): q(y)x_1^2+x_2^2<1}, with r=y. X is open, connected, and has compact closure. The fibers are ellipses of different eccentricity, so they are not translates. The command (c(t)-c(0), min(1, sqrt(q(c(0))/q(c(t))))) tracks every request, is causal, and returns to e whenever the reading returns to its start. It does not fill the current fiber. A general form: continuously varying star-shaped fibers can always be tracked if uniform shrinking is a control.

**Example 2 (additive, but X unbounded).** G=T x R^2 acts on itself by translation. Put X={(y,x): |x_1|<1, x_2>q(y)x_1^2}, with r=y. The shift x_2 -> x_2+max(0,q(c(t))-q(c(0))) tracks every request, and the fibers are not translates. So compact closure cannot be dropped even in the original additive theorem.

## 4. Which readings K are possible

From here assume condition 2, a proper action, X **open** in M with compact closure, and dim K>0. Then H is compact. Write P={(y,a): aH=b(y)}, a compact principal H-bundle q: P -> K.

**Lemma 2.** b is an embedding of K in G/H, and (y,a,f) -> af induces a homeomorphism P x_H F -> X.
*Proof.* b(y)=b(z) forces F_y=F_z, so b is injective and K is compact. The displayed map is a continuous bijection. If x_n -> x, take local lifts a_n -> a of b(r(x_n)); then a_n^{-1}x_n -> a^{-1}x, so the inverse is continuous. QED

**Theorem 2 (Euler class obstruction).** If K is a closed oriented manifold of dimension d, then χ(K) q^*[K]^* = 0 in H^d(P;Z), where [K]^* is the orientation class. If H is trivial, then χ(K)=0 for every finite polyhedron K.
*Proof.* Take a path in K leaving o at once and never returning to o, and lift b along it to a(s), a(0)=e. Fix f in F. For s>0, a(s)f is not in F. P is compact and X is open, so p a(s) f lies in X for all p in P and all small s. The map p -> (q(p), r(p a(s) f)) from P to K x K is homotopic, as s -> 0, to p -> (q(p),q(p)). For s>0 it misses the diagonal, because p F=F_{q(p)} and a(s)f is not in F. The class in H^d(K x K, K x K minus diagonal) dual to the diagonal therefore pulls back to zero on P, and its restriction to the diagonal is χ(K)[K]^*. If H is trivial, P=K and p -> r(p a(s) f) is a fixed-point-free map homotopic to the identity; apply Lefschetz. QED

**Theorem 3 (impossible for any number of rigid bodies).** Let K be a closed simply connected manifold with H^2(K;Q)=0 and χ(K) not 0. Then K is not the reading of any such device with G=SE(3)^n, for any n and any proper action. This excludes S^{2m} for all m>=2, HP^m, and OP^2.
*Proof.* H is conjugate into SO(3)^n. P/H_0 -> K is a finite covering of a simply connected space, so it has a section, and P contains a principal H_0-bundle P' over K. The extension of P' to a G-bundle is trivial because b takes values in G/H. Rationally H^*(BH_0) is generated by degree 2 classes of the central torus and one degree 4 class for each simple factor of Lie(H_0). Each simple factor is su(2), since it projects injectively to some so(3). Degree 2 classes vanish in K. Given a simple factor j, choose i such that j projects nontrivially to so(3)_i. That projection is onto, so the centre and the other factors, which commute with it, project to zero. Hence the degree 4 class of j is a nonzero multiple of the restriction of the i-th degree 4 class of BG, and it vanishes in K because the G-bundle is trivial. So all rational characteristic classes of P' vanish, the fiber generators transgress to zero, and H^*(K;Q) -> H^*(P';Q) is injective. This contradicts Theorem 2. QED

**Theorem 4 (constructions).** Let K be a closed connected smooth manifold of dimension d>=1.
(a) K is a reading for G=SE(N) acting on itself, for some N: N=3 if d=2, N=2d-1 if d>=2, N=2 if d=1. The device is open, connected, semialgebraic, and has compact closure.
(b) In particular **every closed surface, orientable or not, is the reading of one free rigid body** (G=SE(3)).
(c) S^3 is a reading of two free rigid bodies (G=SE(3)^2).
In all cases one causal command works from the whole fiber.

*Proof of (a).* K may be taken to be a nonsingular real algebraic set (Nash–Tognoli). By Whitney, K immerses in R^N; take a generic immersion i for which y -> (i(y),T_y), T_y=di(T_yK), is injective. This is possible since at a generic double point the two tangent planes span R^N and d<N, so they differ. The condition says (i,T) is an embedding, so it survives C^2-small change and i may be taken polynomial. Let H be the rotations in S(O(d) x O(N-d)) if K is nonorientable, and SO(d) x SO(N-d) with oriented planes T_y if K is oriented. Put b(y)={(i(y),R): R(R^d x 0)=T_y}.
Let m be the skew matrices with only off-diagonal blocks. Let Σ_ε be the set of (l,Q) with l in 0 x R^{N-d}, |l|<ε, Q=(1+A)(1-A)^{-1}, A in m, |A|<ε. Conjugation by H preserves Σ_ε. Put F=Σ_ε H, so HF=F. The map P x_H Σ_ε -> G/H, (y,a,s) -> asH, is injective on the zero section. There its derivative is bijective: T_yK maps isomorphically onto the R^d summand of g/h = R^d + R^{N-d} + m, and Σ_ε supplies the other two. So for small ε it is a diffeomorphism onto an open set U. Let X be the preimage of U in G, and let r be the K-coordinate. Then r^{-1}(y)=a_y F. X is connected: U is connected, and if H is disconnected then the frame bundle P is connected because K is nonorientable. H is compact, so X has compact closure. Condition 2 holds. QED

*Proof of (c).* Let ρ: S^3 -> SO(3) be the double cover and put S^3 in R^4 in R^6. Let b(s) have rotations (ρ(s),I) and positions the six coordinates of s. b is an embedding. The left-invariant rotation forms of body 1 give a coframe along b. With H trivial, take F a small disc transverse at e, spanned by the other nine directions. The tube K x F -> G, (y,f) -> b(y)f, is a diffeomorphism onto an open set for small F. QED
(One body does not do this with this map: by Borsuk–Ulam a map S^3 -> R^3 identifies some antipodal pair. Whether S^3 is a reading of one body is open here.)

**Explicit examples.** S^2=SO(3)/SO(2) is the globe of advance_control.md. RP^2=SO(3)/O(2) reports the unoriented axis. SO(3) itself gives RP^3. A Klein bottle comes from the figure-eight immersion ((3+w)cos u,(3+w)sin u, sin(u/2)sin v+cos(u/2)sin 2v), w=cos(u/2)sin v-sin(u/2)sin 2v: report the surface point whose position and normal line are nearest in the sense of the tube above.

**Theorem 5 (which groups can do anything at all).** Let G be a connected Lie group acting on itself by left multiplication. Some K with dim K>0 is a reading, with X open and of compact closure, if and only if G is neither R^n nor the group R_{>0} ⋉ R^n (n>=1) of maps p -> λp+v of R^n. For "only if", X and r are assumed semialgebraic (in the matrix model).

*Proof, if.* If G is abelian and not R^n, use one dial. Otherwise, by Milnor's classification, if [x,y] is in span(x,y) for all x,y then G is abelian or has the excluded Lie algebra, whose only connected group is the excluded one (it has trivial centre). So there are x,y with [x,y] outside span(x,y), and dim G>=3. Choose a hyperplane V containing x,y but not [x,y], and a left-invariant 1-form λ with kernel V. The left-invariant distribution V is bracket generating, so some horizontal control has an endpoint map of full rank; follow it and then its reverse to get a horizontal loop at e, still of full rank. Smooth the control, with support in (0,1), keeping full rank. Add a small constant ηw, λ(w)=1, and restore the endpoint by the implicit function theorem using V-valued controls of the same support. The result is a smooth closed curve b with λ(b')=η>0. Since dim G>=3, a small perturbation makes it embedded with λ(b')>0. Take K=S^1, H trivial, F=exp(small disc in V), and the tube b(y)F.
*Only if.* R^n is hidden_control.md. Let G=R_{>0} ⋉ R^n. It has no nontrivial compact subgroup, so H is trivial and Lemma 2 gives a homeomorphism K x F -> X, (y,f) -> b(y)f. Exactly as in hidden_control.md, for an open smooth patch B of F of top dimension, K x B is an oriented manifold, [K] is a cycle, and the derivative has a sign: for each f in B the left-invariant d-form β_f(ξ_1..ξ_d)=vol(ξ_1 f,..,ξ_d f,T_fB) pulls back under b to a nonnegative density, positive somewhere for a suitable f. Its kernel V has codimension d. Every subspace of this Lie algebra is a subalgebra, so V integrates to a closed connected subgroup V' with G/V' diffeomorphic to R^d, and β_f=h·π^*(vol) with h nowhere zero, π: G -> G/V'. Hence the integral over [K] of (πb)^*vol is nonzero. But vol is exact on R^d. Contradiction. QED

**Explicit circle in the Heisenberg group.** With (x,y,z)(u,v,w)=(x+u,y+v,z+w+(xv-yu)/2), take b(φ)=(cos φ,sin φ,0), F={(u,v,0): u^2+v^2<1/4}. In polar coordinates (R,θ,z) the reading is φ=θ-arcsin(2z/R). X is bounded in R^3, H is trivial, and one command serves every hidden pose and resets on every return. So a contractible, even nilpotent, group can suffice, whereas R^n never does.

**Structure of K.** With M and the action Nash and X, r semialgebraic, K must be a closed PL manifold. Locally X is K x F; at a top-dimensional smooth point of F this makes K x R^k locally semialgebraically homeomorphic to R^n. By uniqueness of semialgebraic triangulations (Shiota–Yokoi), the join of each vertex link of K with S^{k-1} is a PL sphere, and taking links again shows that the link itself is a PL sphere. Graphs with branches, discs, and surfaces with boundary are therefore impossible for every G. PL manifolds of dimension at most 7 are smoothable, so with Theorem 4, **for d<=7 the readings over all proper G are exactly the closed connected smooth manifolds.** For d>=8 I do not know whether a nonsmoothable PL manifold can occur; I can smooth only when P is trivial.

## 5. Reset

Assume condition 2 with H compact, and let N be the subgroup fixing every point of F. By the last section of `spine_control.md`, whose argument needs only that H/N is a compact Lie group and P/N -> K is locally trivial, exact return of every hidden pose on every revisit is possible

* for each rectifiable request known in advance iff P/N has a section over the 1-skeleton,
* for all rectifiable requests by one causal rule iff over the 2-skeleton,
* for all continuous requests iff over K.

**Corollary.** If G acts on itself and resets are possible on all continuous requests, then P is trivial, X is K x F, χ(K)=0, and K is orientable. Among closed surfaces only the torus has such a device, and a standard torus in R^3 with its coordinate frame gives one with G=SE(3).
*Proof.* Here N is trivial. A section s: K -> P pulls Theorem 2's homotopy back to K, so χ(K)=0. An open K x B sits in the orientable manifold G, so K is orientable. QED

The reset condition is genuinely weaker if hidden marks are fixed by N. A hidden point in a tube around a round sphere resets always; a hidden frame does not.

## 6. Feedback from the reading

**Proposition (no gain for exact tracking).** Let the command be a nonanticipating function of the request so far and the reading so far. If it tracks a request exactly from every pose of the fiber, all these poses produce the same reading history, namely the request, so they all receive the same command. Thus Theorem 1 is unchanged. Randomisation does not help either: each outcome that succeeds from every pose is itself a common command.

**Theorem 6 (gain as soon as error is allowed).** Let X={x in R^2: 1<|x|<2} with translations, reading the direction.
(a) For tolerance δ<arctan(1/4), no common open-loop command tracks a quarter turn from every radius.
(b) With feedback, for every δ>0 a causal rule tracks every request within δ from every radius.
(c) With feedback, the quarter turn can be completed with exact final reading from every radius. Without feedback it cannot.
*Proof.* (a) Starting at (ρ,0), a final shift (u_1,u_2) needs |ρ+u_1|<=tan(δ)·u_2 for all ρ in (1,2), and u_2<=2. So 1<=4 tan δ. Exactness without feedback is the case δ=0.
(b),(c) The shift (-h^2/3,h), 0<h<3/2, is legal from every (ρ,0): |x|^2-ρ^2=h^2+h^4/9-2ρh^2/3, which is positive at ρ=1, and equals -h^2/3+h^4/9<0 at ρ=2; since |x|^2 is a convex quadratic in ρ with derivative 2(ρ-h^2/3)>0, its values stay in (1,4). For h>0 the new direction determines ρ, so an arbitrarily small probe identifies the pose. Let h be a small multiple of the largest deviation m of the request so far, while m<=δ/4, so that the reading error stays below δ. Then the pose is known; keep its radius and let its angle approach the request as m goes from δ/4 to δ/2, and follow exactly afterwards. QED

**An extra sensor** changes the exact problem only by splitting the initial fiber into classes that share a sensor history. If the annulus player also sees |x|, each class is one pose and every request is tracked exactly. So in general feedback matters through (i) tolerated reading errors, (ii) endpoint-only goals, or (iii) observations beyond r.

## 7. What was machine checked

`python3 -B lab/unified/B1_check.py` passes. It samples 20000 random cases each for Examples 1 and 2, the Heisenberg reading and its commands, and legality of the annulus probe. It also samples 3000 points of the Klein bottle immersion for rank, and 2001 points of its double curve for distinct normal lines (largest |n·n'| is 0.6). These are floating-point samples, not proofs. Nothing was checked in Lean.

## 8. What remains, and the weakest steps

* The exact list of K for SE(3)^n. Unknown here: which 3-manifolds one body reads, S^3 included, how few bodies read a nonorientable 3-manifold, the odd spheres from S^5 up, and CP^2. The [open questions](../open_questions.md#universal-theorem) describe a candidate argument for two bodies on every closed orientable 3-manifold.
* A useful criterion when fibers are compressible.
* Smoothability of K for d>=8.
* Weakest steps: the PL-manifold claim relies on the cited Shiota–Yokoi uniqueness theorem, used for germs, of which I checked only the abstract. The "only if" part of Theorem 5 reuses the semialgebraic integration argument of hidden_control.md. Section 5 relies on spine_control.md, which I read but did not re-prove.
* These are ideal free motions of poses with prescribed legal sets. No housing is constructed whose walls produce X, and contact, which would move different poses differently, is excluded.

## 9. Prior work

Special Lie algebras: J. Milnor, Curvatures of left invariant metrics on Lie groups, Adv. Math. 21 (1976), as described in [Nomizu's paper](https://ir.library.osaka-u.ac.jp/repo/ouka/all/11072/ojm16_01_12.pdf). Uniqueness of triangulations: [Shiota and Yokoi](https://www.ams.org/tran/1984-286-02/S0002-9947-1984-0760983-2/). Standard results used from memory: Whitney immersion, Nash–Tognoli, Chow, Lefschetz, and PL smoothing theory. One short web search for open-loop control of all initial poses on Lie groups found ensemble control and tracking on homogeneous spaces but not this criterion. That search is too small to support a priority claim.

A later reading found these overlaps.

* Theorem 4(a) needs only an immersion. By Cohen (1985), as stated in [Davis and Wilson](https://arxiv.org/abs/2011.00974), N = 2d - a(d) is enough for d>=2, where a(d) is the number of ones in the binary form of d. So SE(2d-1) is true and not the smallest.
* The Euler characteristic obstruction is close to [Gottlieb (1975)](https://doi.org/10.4310/jdg/1214432674), who shows that the Euler characteristic annihilates the map in cohomology given by evaluating a group action at a point.
* When dim G>=4 the main step of Theorem 5 also follows from the classification of horizontal and transverse knots by [Martínez-Aguinaga and del Pino, Theorem 1.8](https://arxiv.org/abs/2210.00582).
