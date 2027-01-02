# Integration notes

Files of this round: `research/one_body_three.md`, `lab/one_body_three.py`, `lab/test_one_body_three.py`.
The note links `one_body.md` and `one_body_review.md` as neighbours and `../departure/surface_limit.md`, so `research/universal/`
fits once `one_body.md` is there too. `lab/test_one_body_three.py` imports `one_body_three` from its own folder.

## (a) entries for index/theorems.md

```
### four_space_body
- status: written
- where: research/one_body_three.md; lab/one_body_three.py; lab/test_one_body_three.py
- says: For every nonempty compact polyhedron in four-dimensional space there is one loose polyhedral body in one room whose whole captive region is homotopy equivalent to it. For a finite union of closed lattice cells an explicit finite contact list leaves an exact copy at zero clearance.
- limits: Shape only, no bound on lever arm or clearance. The finite contact lists were checked exactly on three sets. Torsion in H_2 is excluded, so the suspension of the projective plane is not covered.
- for: A limit
- needs: one_body stallings_embedding

### screw_trap
- status: written
- where: research/one_body_three.md; lab/test_one_body_three.py
- says: No family of contact fields leaves a set of poses that contains a small hollow tetrahedron of right-handed screw motions (q = omega), or a slightly changed one, without its centre, because the centre stays enclosed in the reading of every station.
- limits: Concerns contacts given by rays of escape in the long lever limit. It does not exclude other placements of the same shape.
- for: A limit

### mover_dimension
- status: written
- where: research/one_body_three.md
- says: If the captive region of N loose bodies is homotopy equivalent to the product of d figure eights then 6N is at least 2d. So one body cannot serve all complexes of dimension four, and N bodies can serve all complexes of dimension d only if N is at least d/3. For d = 3 one body realizes the product.
- limits: A lower bound only. Whether one body serves every complex of dimension three is open.
- for: A limit
- needs: action_dimension
```

## (b) index/lean.csv

None.

## (c) rows for research/families.csv

```
four_space_body,One loose body for every shape in four-dimensional space,one_body_three.md,A surface with a corner at every cell,motion,one connected polyhedral mover in a connected room,translate and rotate freely,two plane points read through a convex surface at distant stations,retain a compact polyhedron of four-space on the entire captive region,loose movers,proof,one body suffices with an exact zero clearance copy of every finite set of closed lattice cells,shape only with no size bound and no torsion in the second homology,four_captive surface_body surface_limit
screw_trap,A hollow tetrahedron of screw motions that no contacts can cut out,one_body_three.md,right-handed screw motions,motion,contact fields with escape rays in the long lever limit,translate and rotate freely,displacement seen at a distant station,leave a prescribed set of poses,number of contacts,proof,no finite or infinite list works even after a small change because the centre is enclosed at every station,other placements of the same shape are not excluded,surface_body four_space_body
mover_dimension,How many bodies a complex of dimension d can need,one_body_three.md,the count is exactly tight,motion,several loose rigid bodies,move simultaneously,full pose,realize the product of d figure eights on the captive region,loose movers,proof,at least d over three bodies are needed and one suffices for d equal to three,lower bound from a published theorem on contractible manifolds,surface_limit four_captive
```
(`surface_limit` and the other related ids must exist in the ledger. Replace by the nearest id if a name differs.)

## (d) entries for index/known.md

```
### stallings_embedding
- cite: Stallings, The embedding of homotopy types into manifolds (1965), short proof in Dranišnikov and Repovš, Embedding up to homotopy type in Euclidean space, Bull. Austral. Math. Soc. 47 (1993) 145-148, https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/embedding-up-to-homotopy-type-in-euclidean-space/3F82F7BCD77CD94F5C17F90A70BD9766
- says: Every finite complex of dimension n is homotopy equivalent to a polyhedron in Euclidean space of dimension 2n.
- gives: With four_space_body a second proof that one body serves every finite complex of dimension two. For n = 3 the target has all six dimensions of pose space, which contacts cannot cut out freely (screw_trap).
- for: A
- where: research/one_body_three.md

### action_dimension
- cite: Bestvina, Kapovich and Kleiner, Van Kampen's embedding obstruction for discrete groups, https://arxiv.org/abs/math/0010141
- says: A group of obstructor dimension m cannot act properly discontinuously on a contractible manifold of dimension below m. The product of n nonabelian free groups needs dimension 2n.
- gives: The lower bound mover_dimension.
- for: A limit
- where: research/one_body_three.md
```

## (e) topic table of research/README.md

```
| How far does one loose body reach in dimension three? | [Every shape in four-space, a trap, and the dimension count](one_body_three.md) |
```

## (f) research/open_questions.md

In the row "Fewest loose movers" replace the last cell by

```
(A T) One body serves every compact polyhedron in four-space and cannot serve all complexes of dimension four (entries `four_space_body`, `mover_dimension`, [note](one_body_three.md)). Decide dimension three. First find a body for the suspension of the projective plane, inside the tied five-space $\omega_z=-Lx_2$, where the trap `screw_trap` cannot occur.
```

## (g) index/dead_ends.md

```
### every_polyhedron_by_contacts
- tried: Cut out an arbitrary compact polyhedron in pose space by finitely many contacts and get all complexes of dimension three at once from their embedding in six-space.
- why: On the screws q = omega every station reads an invertible linear map, so the centre of a small hollow tetrahedron is enclosed everywhere and no contact can forbid it. The failure survives small changes.
- where: research/one_body_three.md
- instead: Place the shape in the tied five-space, where no such screw space exists, or use the convex surface of four_space_body.
- for: A
```

## Repairs to research/one_body.md

The three repairs of the review are now made in `research/one_body.md` of this folder: the sizes of a window are chosen in the right order,
the arrangement for the page points has lines through every page point, and page 0 belongs to one component with the empty list.
The note no longer refers to a separate page on dimension counts, it points to `one_body_three.md`.
