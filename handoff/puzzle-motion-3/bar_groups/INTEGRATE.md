# How to merge bar_groups

New files: `research/universal/bar_groups.md`, `lab/bar_groups.py`, `lab/test_bar_groups.py`, `proofs/BarGroups.lean`. The folder `scratch/` is not meant for the library. The links of the note are written for the place `research/universal/`. `BarGroups.lean` stands alone.

## (a) Entries for index/theorems.md

Suggested heading: `## Which loops machines with pair rules have`

```text
### special_covers
- status: written
- where: research/universal/bar_groups.md; proofs/BarGroups.lean `pairs_suffice` `only_one`; lab/bar_groups.py `Labelled.realize`
- says: Every finite connected special cube complex X with n walls has a finite regular cover that is, with all edges halved, exactly the set of poses that can be reached in some machine with n parts on finite graphs and rules on pairs only. Conversely every connected piece of such a machine is a finite special cube complex. So up to finite index the groups of closed plays are exactly the fundamental groups of finite special cube complexes. By Agol's theorem every hyperbolic group that acts properly and cocompactly on a CAT(0) cube complex has a subgroup of finite index that occurs, and every closed hyperbolic three-manifold has a finite cover that is homotopy equivalent to the reachable poses of straight bars with at most four places.
- limits: Uses the published theorem that products of two convex cocompact subgroups are separable (Reyes, Shepherd). No bound on the number of sheets. The machine may have other pieces that cannot be reached. Lean has the machine for the cover of the Salvetti complex (coset_places), not the choice of K and not the restriction to X. Not read a second time.
- for: M limit
- needs: coset_places straight_bars tracks_same_shape unwind guide_limit

### coset_places
- status: written
- where: research/universal/bar_groups.md; proofs/BarGroups.lean `pairs_suffice` `only_one` `poses_are_cubes` `cube_legal` `step_is_face` `ends_agree` `sides_differ`; lab/bar_groups.py `Cover`; lab/test_bar_groups.py
- says: Let K be a normal subgroup of finite index in a right-angled Artin group that contains no generator and is mapped into itself by every retraction that erases generators. Such K exist inside every subgroup of finite index without generators. The finite cover of the Salvetti complex for K, halved, is exactly the space of poses of a machine with one part per generator. Its places are cosets, two places are allowed together when the cosets meet, and cosets that meet in pairs have exactly one common element because their projections commute.
- limits: Lean has the lemma on cosets and the match between legal poses and cubes and between steps and faces, for every group with such retractions. That suitable K exist and that the pairs of an element and a set of joined generators are the cubes of a cover is written. Compared with complete lists of poses for small graphs.
- for: M
- needs: guide_limit

### late_splits
- status: written
- where: research/universal/bar_groups.md; proofs/BarGroups.lean `rounds_closed` `split_closed`; lab/test_bar_groups.py
- says: Let H be the group of closed plays of a machine with rules on pairs, or a retract of it. The center of H is a direct factor. If a subgroup of finite index in H is a direct product of two nontrivial groups, so is H. Hence a subgroup of finite index in the product of two free groups of rank at least two occurs exactly when it is the product of its intersections with the two factors. A special complex with two corners, eight edges and eight squares, a double cover of a product of two figure eights, has loops that no machine has, not even as a retract.
- limits: A necessary condition only. It says nothing about hyperbolic groups. Uses the centralizer theorem of Servatius. Lean has the two steps about parts that return. Not read a second time.
- for: M limit
- needs: unwind no_flips

### loop_products
- status: written
- where: research/universal/bar_groups.md
- says: The groups of closed plays of machines with rules on pairs are closed under graph products. So every right-angled Artin group and every free or direct product of such groups occurs without a cover. A direct product occurs exactly when both factors do. If a graph product occurs, each vertex group satisfies both conclusions of late_splits.
- limits: Whether the factors of a free product that occurs must occur is open.
- for: M limit
- needs: late_splits

### piece_test
- status: written
- where: research/universal/bar_groups.md; lab/bar_groups.py `report`
- says: A finite nonpositively curved cube complex is a connected piece of a machine with rules on pairs exactly when it has maps to finite graphs such that each edge changes one of them, corners are told apart, and a step or a square whose places occur together in pairs is already there. This is a finite test.
- limits: The test is for a given complex, not for its group. The program only tries the families of walls that it is given or finds by coloring.
- for: M
- needs: unwind

### two_part_surfaces
- status: written
- where: research/universal/bar_groups.md; lab/bar_groups.py `GENUS_TWO` `SIX_CROSSCAPS`
- says: A closed surface is exactly the space of poses of two parts on finite graphs with one pair rule if and only if it is orientable and not a sphere, or not orientable with at least six crosscaps. So straight bars with at most four places have spaces of poses homotopy equivalent to each of these surfaces. Six crosscaps are given by tracks with 9 and 10 places and 76 poses, or by 19 straight bars.
- limits: Rests on the embedding theorems of Kuperberg and Cauty. One, two and three crosscaps never occur. Four and five need at least three parts and are not decided in this note.
- for: M limit example
- needs: straight_bars tracks_same_shape guide_limit

### macro_question
- status: written
- where: research/universal/bar_groups.md
- says: Two flat mazes of five by three places with two posts each, side by side, are four straight bars with four posts. There is a fixed finite list of closed plays of this machine such that no procedure decides whether a given closed play can be put together from the list and its reverses up to deformation.
- limits: Mihailova's theorem on the product of two free groups, read on a machine. For one flat maze the question is decidable. Whether a single play can be shrunk stays decidable by unwind.
- for: limit
- needs: unwind
```

## (b) Row for index/lean.csv

```csv
BarGroups,pairs_suffice only_one poses_are_cubes cube_legal step_is_face ends_agree sides_differ rounds_closed split_closed,In a group with commuting retractions cosets of their images that meet in pairs have a common element and it is unique when the retractions together kill everything; the machine with one part per generator whose places are such cosets has exactly the cubes of the quotient complex as legal poses and its steps lead to faces; steps that bring all parts back after several rounds do so after one; two lists of steps without a common part that are closed together are closed one by one,,M limit
```

## (c) Rows for research/families.csv

```csv
special_covers,Every finite special complex up to a finite cover,universal/bar_groups.md,Every finite special complex,motion,parts on finite graphs with rules on pairs,step one part,reachable poses,realize a special cube complex,number of parts,proof,a finite regular cover of every finite special cube complex is a piece of a machine with one part for each wall,number of sheets not bounded and published separability theorem used,coset_places late_splits guide_limit unwind straight_bars
coset_places,Covers of the Salvetti complex with cosets as places,universal/bar_groups.md,Good covers of the Salvetti complex are machines,motion,one part for each generator of a right-angled Artin group,step between a region and a wall,all poses,realize finite covers exactly,number of places,proof,cosets of retracts that meet in pairs have one common element so the pair rules give exactly the cubes of the cover,normal subgroups kept by all retractions,special_covers guide_limit
late_splits,What splits after passing to finite index splits at once,universal/bar_groups.md,Without covers,motion,parts on tracks with rules on pairs,deform closed plays,groups of loops and their retracts,exclude loop groups,index of a subgroup,proof,centers are direct factors and a group of loops that is virtually a product is a product so a double cover of a product of two figure eights does not occur,necessary condition that says nothing about hyperbolic groups,special_covers no_flips root_walls guide_limit
loop_products,Graph products of machines,universal/bar_groups.md,Products and graph products,motion,machines side by side with rules between their start places,step one part,groups of loops,combine machines,number of parts,proof,groups of loops are closed under graph products and a direct product occurs exactly when both factors do,free factors of a group of loops are not settled,late_splits guide_limit
piece_test,When a complex itself is a piece of a machine,universal/bar_groups.md,The exact condition on a complex,motion,nonpositively curved finite cube complex,step one part,places of all parts,decide exact realization,finite search over maps,proof,four conditions on pairs of places are necessary and sufficient,for a given complex and not for its group,special_covers
two_part_surfaces,Closed surfaces from two parts,universal/bar_groups.md,Closed surfaces from two parts,motion,two parts on finite graphs with one pair rule,step one part,all poses,realize closed surfaces,number of parts,proof,exactly the orientable surfaces except the sphere and the nonorientable ones with at least six crosscaps,rests on theorems of Kuperberg and Cauty and leaves four and five crosscaps with more parts open,bars_every_genus guide_limit straight_bars
macro_question,Putting a play together from a fixed list,universal/bar_groups.md,What a solver can use,motion,four straight bars with four posts,play closed plays one after the other,plays up to deformation,decide whether a play is a product of listed plays,length of the play,proof,undecidable for one fixed machine and one fixed list,classical theorem of Mihailova and decidable for a single flat maze,unwind late_splits
```

## (d) Entries for index/known.md

```text
### separable_products
- cite: Shepherd, Product separability for special cube complexes, https://arxiv.org/abs/2412.08248
- says: Let a group act virtually specially on a CAT(0) cube complex. Products of finitely many convex cocompact subgroups are separable (Theorem 1.1). For two factors and cubulated virtually special groups this is due to Reyes (quoted there).
- read: theorem and definitions
- gives: The finite quotient in special_covers that keeps walls which leave a complex apart from walls which cross it.
- for: M
- where: research/universal/bar_groups.md

### surfaces_in_graph_products
- cite: Koyama, Krasinkiewicz, Spież, Embedding compacta into products of curves, https://arxiv.org/abs/0712.3470
- says: Every closed orientable surface except the sphere embeds in a product of two graphs (Theorem 1.3, Kuperberg). A closed surface without orientation does so exactly when it has at least six crosscaps (Theorem 1.4, Cauty).
- read: theorem
- gives: two_part_surfaces. Surfaces in products of three graphs with conditions on pairs only are not treated.
- for: M limit
- where: research/universal/bar_groups.md

### artin_centralizers
- cite: Servatius, Automorphisms of graph groups, https://www.sciencedirect.com/science/article/pii/0021869389903190, as stated in Kim and Koberda, Embedability between right-angled Artin groups, https://arxiv.org/abs/1105.5056
- says: In a right-angled Artin group every element is a product of powers of commuting factors with disjoint joined supports, and its centralizer is the product of the cyclic groups of these factors and the group on the letters joined to all of them.
- read: theorem
- gives: The algebra behind late_splits. That all factors of a closed play are closed plays is new there and uses that one part moves per letter.
- for: M limit
- where: research/universal/bar_groups.md; research/universal/guide_limit.md

### two_loops_free
- cite: Baudisch, Subgroups of semifree groups, as stated in Carr, Two-generator subgroups of right-angled Artin groups are quasi-isometrically embedded, https://arxiv.org/abs/1412.0642 (Theorem 1.2)
- says: Every subgroup of a right-angled Artin group with two generators is free or free abelian.
- read: theorem in the second source
- gives: Two closed plays of a machine with rules on pairs commute or satisfy no relation.
- for: M limit
- where: research/universal/bar_groups.md

### two_free_groups_membership
- cite: Mihailova, The occurrence problem for direct products of groups, Dokl. Akad. Nauk SSSR 119 (1958), as quoted in The membership problem for right-angled Artin groups and mapping class groups, https://arxiv.org/abs/2611.37215
- says: The product of two free groups of rank two has a finitely generated subgroup for which membership is undecidable.
- read: secondary
- gives: macro_question.
- for: limit
- where: research/universal/bar_groups.md
```

Change in the existing entry `special_cubes`, field `gives`: add "The converse holds up to finite covers (special_covers) and fails without them (late_splits)."

Change in the existing entry `virtual_haken`, field `gives`: add "With special_covers such a group has a subgroup of finite index that is the group of closed plays of a machine with rules on pairs."

## (e) Line for the topic table of research/README.md

Suggested place: after the row on closed surfaces and hyperbolic manifolds from straight bars.

```text
| Which patterns of loops can a puzzle with pair contacts have? | [Up to finite covers exactly the special ones, and what splits late splits at once](universal/bar_groups.md) · [Lean](../proofs/BarGroups.lean) · [Build a machine from a list of squares](../lab/bar_groups.py) · [Checker](../lab/test_bar_groups.py) |
```

## (f) Rows for research/open_questions.md

New rows under "Universal theorem":

```text
| [Hyperbolic loops without a cover](universal/bar_groups.md) | Up to finite index the groups of closed plays of machines with pair rules are exactly those of finite special cube complexes (`special_covers`). Without covers a group that is virtually a product has to be a product (`late_splits`), which says nothing about hyperbolic groups. | (M limit) Decide whether every hyperbolic group of a finite special cube complex occurs without a cover. Start with a surface or a graph of free groups whose families of disjoint walls do not tell two corners apart, and add walls until the four conditions of `piece_test` hold. |
| [Free factors of a group of closed plays](universal/bar_groups.md) | Groups of closed plays are closed under graph products, and a direct product occurs only if both factors do (`loop_products`). | (M) Decide whether the factors of a free product that occurs must occur. First take a machine whose loops are A * Z and look for a smaller machine for A by closing gaps. |
| [Pair rules and covers, second reading](universal/bar_groups.md) | `special_covers`, `coset_places`, `late_splits`, `loop_products`, `piece_test` and `two_part_surfaces` have complete written proofs. | (M) Read them from the definitions. Start with the two properties of the subgroup K in Theorem 3 and with Lemma 5. |
```

Changes to existing rows:

* "Closed surfaces without orientation from straight bars": replace the second cell by "Every surface with at least six crosscaps is homotopy equivalent to the space of straight bars with at most four places, and two parts on branched tracks give it exactly (`two_part_surfaces`). One, two and three crosscaps are impossible. Complete searches with five bars of at most 4, 4, 3, 3, 3 positions found only orientable surfaces." Replace the third cell by "(M bound) Decide four and five crosscaps. They need at least three parts on graphs. Start with three families of two-sided curves on the surface with four crosscaps that satisfy `piece_test`."
* "Machines for special rules": add to the second cell "The obstruction of `late_splits` holds for special rules as well, so it cannot give a special rule without a machine."

## (g) Entries for index/dead_ends.md

```text
### one_part_per_wall
- tried: Give every single wall of a special complex its own part, with the two sides or the one region as places.
- why: Walls that do not separate leave one region, so different corners get the same pose. The surface of genus two with 14 corners then shows only two places per part and far too few poses.
- where: research/universal/bar_groups.md; lab/test_bar_groups.py
- instead: One part for a whole family of disjoint walls, or for all walls with one letter in a finite cover (coset_places, special_covers).
- for: M

### every_special_group
- tried: Realize the loops of every finite special cube complex by a machine with pair rules, without passing to a cover.
- why: Closed plays split into independent factors that are closed plays themselves. So a group that is a product only after passing to finite index never occurs, for example the double cover of a product of two figure eights that changes the sheet along one loop of each.
- where: research/universal/bar_groups.md
- instead: special_covers, which allows a finite cover.
- for: M limit
```
