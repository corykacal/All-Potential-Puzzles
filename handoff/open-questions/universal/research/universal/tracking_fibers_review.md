> An independent second reading of [tracking_fibers.md](tracking_fibers.md). The [index](../../index/theorems.md) gives the current status of each statement. The finite and algebraic steps are in [FiberTracking.lean](../../proofs/FiberTracking.lean), the numerical tests in [fiber_tracking.py](../../lab/fiber_tracking.py).

# Referee report on tracking fibers

**Verdict: all six theorems of the note are right.** I worked each one out again from the definitions. Theorem 1, on which the others rest, needs no change. Three side statements are wrong as worded, and two index entries claim more than the note proves. Each has a counterexample and a repair below. Theorem 5 gets a complete and much shorter proof.

The notation is that of the note: a connected Lie group G acts on the pose space M, X is the set of legal poses, r: X -> K is the reading, F_y is the fiber over y, F = F_o, H = {g: gF = F}, b(y) = a_y H, and P = {(y,a): aH = b(y)}. T is the circle R/Z.

## 1. Verdict for each statement

| Statement | Verdict |
|---|---|
| Lemma 1, incompressible fibers | Correct. |
| Theorem 1, tracking criterion | Correct. |
| Example 1 | Correct. Its last sentence, on star-shaped fibers, is wrong as worded (repair C). |
| Example 2 | Correct. |
| Lemma 2, X is P x_H F | Correct. It needs neither a proper action nor an open X. |
| Theorem 2, Euler class | Correct on P. False on X (repair D). |
| Theorem 3, excluded manifolds | Correct. X must be open (repair D). |
| Theorem 4, constructions | Correct. |
| Theorem 5, which groups | Correct. Full proof in section 3. |
| Heisenberg circle, Klein bottle | Correct, by hand. |
| Structure of K | Correct for semialgebraic devices. The bold sentence must repeat this condition (section 4). |
| Section 5, three reset tests | Correct for incompressible fibers, wrong without (repair B). |
| Corollary of section 5 | Correct. |
| Section 6, feedback | Correct. The sentence on randomisation is wrong in one reading (repair A). |
| Theorem 6, annulus | Correct. |

So `fiber_tracking` and `euler_obstruction` deserve `reviewed`, the second with the new wording in section 6. `surface_readings` deserves `reviewed` with the new wording, after repairs A and B are in the note.

## 2. The four repairs

**A. Randomisation can help.** The note says that a random choice does not help, because each outcome that succeeds from every pose is itself a common command. That is true if one draw has to serve all hidden poses at once. It is false if each hidden pose has to succeed with probability one.

*Counterexample.* G = T x T acts on itself, X is T x T without the closed slit {(y,0): 1/4 <= y <= 3/4}, and r(y,x) = y. X is open and connected and G is compact, so every hypothesis of Theorem 1 holds. The fiber over 0 is a full circle and the fiber over 1/2 lacks a point. They are not translates, so some request has no common command. Now draw D uniformly from [0,1) before play. If the first reading y_0 lies in the slit interval, never move x. Otherwise let s > 0 be its distance from the interval, let m(t) be the largest distance from y_0 reached so far, and shift x by D min(1, m(t)/s). This is continuous and causal. When the request first reaches the interval the shift is D, and it stays D. The start x is lost only if x + D = 0, which has probability zero. So every request is tracked from every pose with probability one.

*Repair.* "If one draw has to serve every hidden pose, randomisation does not help. If each hidden pose only has to succeed with probability one, it can help, but not when X is closed in M." For the last clause take a countable dense subset of the fiber. Almost every draw tracks from all its points, and then from every pose, because limits of legal poses are legal and r is continuous.

**B. The reset tests need an incompressible fiber.** Section 5 begins "Assume condition 2 with H compact". This is not enough.

*Counterexample.* Let E be the ellipse v_1^2/4 + v_2^2 < 1 and R_a the rotation by the angle a. G = T x SO(2) x R_{>0} acts on T x R^2 by (s,R,c)(y,v) = (y+s, cRv). Put X = {(y,v): v in R_{πy}E} with reading y. The ellipse makes half a turn while y makes a full one. All fibers are translates and b is continuous. H = {(0,±1,1)} is finite, N is trivial, and P -> K is the connected double cover of the circle, so it has no section even over the 1-skeleton. The test therefore forbids resets. But the command (c(t)-c(0), 1, 1/(1+2|sin π(c(t)-c(0))|)) tracks every request, and it depends only on c(0) and c(t), so it resets every pose on every revisit. It is legal because R_{-a} changes the norm with unit ball E by a factor of at most |cos a| + 2|sin a|.

*Repair.* Assume in section 5 also that F is incompressible. This holds under the standing assumptions of section 4, a proper action and compact closure. Then every tracking command satisfies g(t)a(0)H = b(c(t)) by Theorem 1, and the three tests follow. I checked the proof in [spine_control.md](../departure/spine_control.md) for the fiber H/N: the walk over all edges, the shrinking triangles, the lifted transition maps and the causal extension. It is complete.

**C. Star-shaped fibers.** "Continuously varying star-shaped fibers can always be tracked if uniform shrinking is a control" fails for a turning segment. Let F_y be the segment from 0 to the unit vector with angle 2πy. No multiple of one segment lies in another. *Repair.* Say "fibers {x: |x| < ρ(y, x/|x|)} with ρ continuous and positive". The scale min(1, min_u ρ(c(t),u)/ρ(c(0),u)) then works.

**D. Which space the Euler class dies on, and why X must be open.** The index says that the Euler class must vanish "on the pose space". It vanishes on P and in general not on X.

*Counterexample on X.* One free body, G = SE(3), X = {(x,Q): 1 < |x| < 2}, reading x/|x|. All fibers are translates. The map y -> (3y/2, 1) is a section of r, so r^* is injective and twice the class of S^2 is not zero on X. On P it is zero.

*Counterexample without openness.* Embed any finite polyhedron K in R^{3n} by b and let X be the poses of n bodies with positions b(y) and standard rotations. Each fiber is one pose, and the translations b(c(t)) - b(c(0)) track every request. So two bodies "read" the four-sphere if X may be thin. An open legal set, which means some clearance at every pose, is what excludes it.

## 3. Theorem 5 with a complete proof

**Statement.** G is a connected Lie group acting on itself from the left. An open X with compact closure and a reading K with dim K > 0 exist if and only if G is neither R^n nor the group R_{>0} ⋉ R^n of maps p -> λp+v. For "only if", X and r are semialgebraic.

*The Lie algebras.* Suppose [x,y] lies in span(x,y) for all x, y. Then ad x acts on g/<x> with every vector an eigenvector, so as a scalar l(x). Comparing [x,y] with -[y,x] gives [x,y] = l(x)y - l(y)x, and l is linear. If l = 0, g is abelian. Otherwise u = ker l is an abelian ideal of codimension one, and [b,x] = x on u when l(b) = 1. This is the Lie algebra of R_{>0} ⋉ R^n, which is simply connected with trivial centre, so no other connected group has it. This replaces the citation of Milnor.

*If.* An abelian G other than R^n has a circle factor, and one dial works. For any other G that is not excluded choose x, y with [x,y] outside span(x,y), a hyperplane V of g that contains x and y and misses [x,y], and a linear form l with kernel V. For small e > 0 put

b(φ) = exp(e(cos φ x + sin φ y)).

This is an embedded closed curve. With Z = e(cos φ x + sin φ y) we have b^{-1}b' = Z' - [Z,Z']/2 + O(e^3), and [Z,Z'] = e^2 [x,y]. So l(b^{-1}b') = -e^2 l([x,y])/2 + O(e^3), which is never zero. The curve is transverse to the left-invariant planes V. Take F = exp(a small disc in V) and X = b(S^1)F. The map (φ,f) -> b(φ)f has bijective derivative along the curve and is injective there, so for a small disc it is a diffeomorphism onto an open set. No control theory, no smoothing and no general position are needed. The Heisenberg circle of the note is this curve.

*Only if.* Let G be R^n or R_{>0} ⋉ R^n. It has no compact subgroup except {1}, so H is trivial and (y,f) -> b(y)f is a homeomorphism from K x F onto X. Let B be an oriented smooth open patch of F of top dimension. K x B is open in the oriented manifold G. So K is pure of dimension d, every ridge lies in two top simplices, and the top simplices can be oriented to a cycle [K] so that the homeomorphism preserves orientation on them. Outside a closed set Z of dimension less than d, b is smooth and the derivative J(y,f) of (y,f) -> b(y)f has determinant >= 0. The determinant is positive at some (y_1,f), since otherwise the image would have measure zero by Sard. Fix this f.

Let V be the tangent space of B at f moved to 1 by right translation with f^{-1}. By left translation, det J(y,f) is up to a positive factor the volume of b^{-1}db(v_1), ..., b^{-1}db(v_d), V. Every subspace of this Lie algebra is a subalgebra. So V belongs to a closed connected subgroup V', and G/V' is diffeomorphic to R^d: after conjugation V' is U or R_{>0} ⋉ U for a subspace U of R^n. Let π: G -> G/V' be the projection. The derivative of h = πb at y is invertible exactly when det J(y,f) is not zero, and its sign is then the same for all y. So h: K -> R^d has one sign at all smooth points and is a local diffeomorphism at y_1. Choose a value v near h(y_1) outside h(Z) that is regular. The local degree of h over v is plus or minus the number of preimages, which is at least one. But it is zero, because [K] goes to zero in H_d(R^d). Contradiction. QED

This treats R^n at the same time and does not use the integration theorem cited in [hidden_control.md](../departure/hidden_control.md).

## 4. Two additions to section 4

**Only the group matters.** Fix f in F and put X' = {g: gf in X} and r'(g) = r(gf). Then X' is open in G, it has compact closure if the action is proper and X has, and the fiber of r' over y is a_y times the fiber over o. So every reading of a proper G-space is a reading of G acting on itself. It suffices to study M = G.

**K is a homology manifold, for every device.** Let X be open and condition 2 hold. By the previous remark take M = G, of dimension n. Locally X is a product of an open set of K and F. For a field k the Künneth formula gives H_*(K,K-y;k) ⊗ H_*(F,F-f;k) = H_*(G,G-g;k), which is k in degree n. So both factors have total rank one. With f fixed, the degree d of the first does not depend on y. As this holds for every field, K is a closed homology d-manifold. So branches, free edges and boundaries are impossible without any condition on X and r. For d <= 3 the links are spheres, so K is a manifold. The same argument with integers orients K when P has a section, which is what the corollary in section 5 needs.

For 4 <= d <= 7 the note uses semialgebraic X and r. Then K x R^k is locally semialgebraically homeomorphic to R^n, and a PL manifold by Shiota and Yokoi, whose abstract states exactly the needed fact: locally subanalytically homeomorphic polyhedra are PL homeomorphic. So the bold sentence should read: "For d <= 3 the readings over all proper G are exactly the closed connected manifolds. For 4 <= d <= 7 the same holds for semialgebraic devices." I do not know whether a wild device can read a homology manifold that is not a manifold.

## 5. Details checked and small changes of wording

* *Theorem 3.* The step "fiber generators transgress to zero, so H^*(K;Q) injects" holds because the classifying map K -> BH_0 is rationally trivial: BH_0 is rationally a product of Eilenberg-MacLane spaces.
* *Theorem 4(a).* T_yK maps into R^d + m, and its projection to R^d is an isomorphism. The note says that it maps onto the summand. The conclusion is the same. The norm on m must be invariant under H, for example the Euclidean one. A self-transverse immersion into R^N with d < N has different tangent planes at each double point, also at triple points, so Cohen's dimension 2d - a(d) can replace 2d - 1 for d >= 2 with the same proof.
* *Theorem 4, d = 1.* SE(1) is the line, which reads nothing by Theorem 5. So "SE(2d-1)" needs d >= 2.
* *Klein bottle.* The cross section is the curve (sin v, sin 2v) turned by u/2. Its velocity (cos v, 2 cos 2v) is never zero and 3 + w > 0, so the map is an immersion. Its only double points are v = 0 and v = π, where the two directions are (1,2) and (-1,2). So |n·n'| is exactly 3/5, the number found by sampling.
* *Theorem 6.* In (b) use the angle (1-λ)p + λw, where p is the angle of the probe, w the requested angle and λ = min(1, max(0, 4m/δ - 1)). Its error is below p + δ/2 before the request is followed exactly.
* *A stronger form of Theorem 2.* The same push off the diagonal shows that the whole tangent sphere fibration of K becomes trivial on P. This is Theorem 1 of [manifolds_converse.md](manifolds_converse.md).

## 6. Sources

| Cited for | Result of the check |
|---|---|
| Milnor 1976, Lie algebras with [x,y] in span(x,y) | The introduction of Nomizu's paper states the classification. Proved in section 3, so no citation is needed. |
| Shiota and Yokoi 1984 | The abstract states the uniqueness that is used. An o-minimal form is in [Shiota](https://arxiv.org/abs/1002.1508). |
| PL manifolds of dimension at most 7 are smoothable | Stated in [Lurie's notes, lecture 23](https://www.math.ias.edu/~lurie/937notes/937Lecture23.pdf). |
| Cohen's immersion theorem | Davis and Wilson state it with 2n - a(n). |
| Martínez-Aguinaga and del Pino, Theorem 1.8 | It says what the note uses, for dim >= 4. No longer needed. |
| Gottlieb 1975 | I could not read the text. A [later paper](https://arxiv.org/abs/math/0603255) quotes it (as Theorem 8.9): χ(N) ev^* = 0 in all positive degrees for diffeomorphism groups. |
| Whitney, Nash-Tognoli, Chow, Lefschetz | Standard, used correctly. Chow is no longer needed. |

A short search for common commands over all hidden states found ensemble control and tracking on homogeneous spaces, and no earlier form of Theorem 1.

## 7. What is not covered

The Lean file has the discrete form of Theorem 1, the algebraic part of Lemma 1, the pull-back to G, the step behind Theorem 2, a discrete form of counterexamples A and B, and the arithmetic. It contains no topology. The "only if" half of Theorem 5 remains open for devices that are not semialgebraic.
