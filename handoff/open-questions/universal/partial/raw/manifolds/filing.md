# Filing sheet: which manifolds do free bodies read?

Files: `research/universal/body_readings.md` (existence and number of bodies), `research/universal/manifolds_converse.md` (what cannot be read), `proofs/SphereFrames.lean`, `lab/body_readings.py`. If `research/universal/reading_limits.md` is filed too, it replaces the entry `manifold_limits` below where both say the same.

**Outcome.** The idea in the open question is right, and its conditions are met. Readings with exact reset are exactly the manifolds with trivial tangent bundle, and 6n >= 2d + 1 bodies are enough. The numbers two and three for the spheres of dimension 3 and 7 are exact. Only the spheres of dimension 1, 2, 3 and 7 can be read. Without reset there are further readings, for example K3 surfaces.

## index/theorems.md, after `surface_readings`

```
### body_readings
- status: written
- where: research/universal/body_readings.md; lab/body_readings.py
- says: Free rigid bodies read a closed smooth d-manifold with exact reset on all requests exactly when its tangent bundle is trivial, and then n bodies are enough once 6n is at least 2d+1. So two bodies read every closed orientable 3-manifold and three read the seven-sphere. Two bodies also read every closed nonorientable 3-manifold, without reset.
- limits: Smooth readings on prescribed open sets of poses, with no housing that produces them. Existence rests on a published h-principle (`transverse_maps`). Closed formulas need more bodies, 6 for the three-sphere and 28 for the seven-sphere.
- for: B example
- needs: fiber_tracking transverse_maps three_manifold_framings free_body_frames

### symmetric_readings
- status: written
- where: research/universal/body_readings.md; lab/body_readings.py
- says: If the tangent bundle of K becomes trivial on the circle bundle that a map from K to the two-sphere pulls back from the rotation group, then finitely many free bodies read K by an explicit construction. So S^2 x S^m is read for every m, a product of at least two spheres is read exactly when a factor is odd or two-dimensional, and a closed simply connected smooth 4-manifold is read exactly when its form is even and 4 divides its Euler characteristic.
- limits: No bound on the number of bodies. The "only if" parts use `manifold_limits`.
- for: B example
- needs: fiber_tracking manifold_limits

### manifold_limits
- status: written
- where: research/universal/manifolds_converse.md
- says: Any number of free bodies reads a sphere only in dimension 1, 2, 3 or 7. Simply connected readings have vanishing Stiefel-Whitney classes, and a trivial tangent sphere fibration if no nonzero class of degree two has square zero, so complex projective spaces from dimension four up are excluded. One body never reads the three-sphere and two never read the seven-sphere.
- limits: The bounds on the number of bodies are for smooth readings.
- for: B limit
- needs: fiber_tracking sphere_tangent_fibrations

### free_body_frames
- status: lean
- where: proofs/SphereFrames.lean `quaternion_frame` `octonion_frame` `octonion_lengths` `two_screws` `bracket_matrix`
- says: Over every commutative ring, the three quaternion fields on the unit sphere in four coordinates and the seven octonion fields in eight are tangent and orthonormal, and every tangent vector is a combination of them in exactly one way. For every n, two explicit screw motions of n bodies generate a nonzero multiple of each of the 6n basis motions by sums, integer multiples and brackets.
- limits: Algebra only. The h-principle, the embedding and the tube are in the written proof.
- for: B
```

## index/lean.csv

```
SphereFrames,quaternion_frame octonion_frame quaternion_lengths octonion_lengths two_screws bracket_matrix,Quaternion and octonion multiplication give orthonormal frames of the unit spheres in four and eight coordinates over every commutative ring; two screw motions of n free bodies generate the Lie algebra of all their motions; a small normaliser proves polynomial identities in every commutative ring,,B
```

Lean 4.12.0 accepts the file in about 75 seconds. Axioms: propext, Quot.sound, Classical.choice.

## index/known.md

Replace two fields of `transverse_maps`.

Old: `- gives: Turns the search for surfaces that bodies can follow into a question about vector bundles. Whether its conditions hold for our plane fields needs a written proof.`
New: `- gives: Turns the search for surfaces that bodies can follow into a question about vector bundles. The plane fields of free bodies are left-invariant, so they are real analytic of constant growth, and they meet the conditions of both papers once they generate the Lie algebra. Neither paper treats embeddings.`

Old: `- use: The proposed proof that two free bodies read every closed orientable 3-manifold, see the open questions.`
New: `- use: Step 3 in the proof of Theorem 1 of research/universal/body_readings.md (`body_readings`).`

In `sphere_tangent_fibrations` replace `- gives: A possible strengthening of `euler_obstruction` to odd spheres when the pose bundle has a section.` by `- gives: With `manifold_limits`, only the spheres of dimension 1, 2, 3 and 7 are readings of free bodies. Every pose bundle over a sphere of dimension at least three has a section.` and `- use: See the open questions.` by `- use: Corollary 1 of research/universal/manifolds_converse.md.`

New entry in the same section:

```
### sphere_products
- cite: Kervaire, Courbure intégrale généralisée et homotopie, Math. Ann. 131 (1956) 219-252, as Theorem 1.1 in Parton, Explicit parallelizations on products of spheres, https://arxiv.org/abs/math/0009156
- says: A product of two or more spheres has a trivial tangent bundle exactly when one of them has odd dimension. Parton writes frames down.
- read: theorem, in Parton
- gives: Products of spheres that free bodies read with reset. Parton's frames would give closed formulas.
- for: B example
- where: research/universal/body_readings.md
```

## index/dead_ends.md

```
### one_body_three_sphere
- tried: Read the three-sphere with one free body, or the seven-sphere with two, by removing the double points of a transverse map.
- why: The number of double points is odd whatever the map. An embedding would put a framed sphere of Hopf invariant one into a codimension where that operation vanishes.
- where: research/universal/manifolds_converse.md, Theorem 4
- instead: body_readings, with two and three bodies.
- for: B
```

## research/open_questions.md, replacement row

```
| [Which manifolds do free bodies read?](universal/body_readings.md) | With exact reset precisely those with trivial tangent bundle, by n bodies once 6n is at least 2d + 1 (`body_readings`, written). Two bodies read every closed 3-manifold. Of the spheres only dimensions 1, 2, 3 and 7 are read, the last two by exactly two and three bodies (`manifold_limits`, written). Without reset a circle symmetry gives more, for example K3 surfaces (`symmetric_readings`, written). | (B) Give the three proofs a second reading. Then decide which 3-manifolds one body reads, bound the number of bodies for symmetric readings, and build walls for one device beyond surfaces. |
```

## Corrections to research/universal/tracking_fibers.md

1. End of section 4(c). Old: `Whether S^3 is a reading of one body is open here.)` New: `No smooth device with one body reads S^3, by Theorem 4 of [manifolds_converse.md](manifolds_converse.md).)`
2. Section 8, first item. Old: the whole item beginning `* The exact list of K for SE(3)^n.` New: `* The exact list of K for SE(3)^n. [body_readings.md](body_readings.md) settles devices with reset, all closed 3-manifolds for two bodies, spheres, and simply connected 4-manifolds. Unknown: which 3-manifolds one body reads, and the general case without reset.`
3. Add after Theorem 3: `Theorem 1 of [manifolds_converse.md](manifolds_converse.md) gives more. It also excludes CP^m for m>=2 and all spheres except those of dimension 1, 2, 3 and 7.`
