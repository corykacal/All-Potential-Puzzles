# Filing notes for `planar_part`

Files and their places. The note is written with links for its final place.

| File here | Place in the repository |
| --- | --- |
| `research/planar_part.md` | `research/universal/planar_part.md` |
| `lab/planar_part.py`, `lab/test_planar_part.py` | `lab/` |

The note links to `one_body.md` in the same folder. If that note still has another place, correct two links.

## (a) index/theorems.md, section "Compact compiler" or a new section "One plate"

```
### planar_part
- status: written
- where: research/universal/planar_part.md; lab/planar_part.py; lab/test_planar_part.py
- says: One plate that slides in a plane and one slider on a Y-shaped track, with one contact rule between them, have every finite complex of dimension at most two as their whole position space up to homotopy. One plate and two straight bars with contacts between pairs do the same. So every finitely presented group is the group of closed motions and one fixed machine has an undecidable loop question.
- limits: Homotopy type only, with no count of moves or travel. Guides are ideal and nothing turns. The rule of the two-bar version is a pair rule but not a pair of connected translating solids.
- for: M A limit
- needs: one_body word_problem

### planar_border
- status: written
- where: research/universal/planar_part.md
- says: Consider one plate sliding in a plane, other parts on tracks, static obstacles and contacts between pairs. All finite complexes of dimension two occur exactly when there is a branched track or a second track. With at most one unbranched track first homology has no torsion, so the projective plane is impossible, and for polyhedral rules the loop question is decidable. Two parts with three coordinates are the least total, and with straight bars one plate and two bars.
- limits: The decidable side uses geometrization of manifolds of dimension three through a published survey.
- for: M limit
- needs: planar_part three_manifold_words

### planar_solids
- status: written
- where: research/universal/planar_part.md; lab/planar_part.py
- says: A plate with four stepped relief maps and three straight bars, joined by seven places of contact, has every connected finite complex of dimension at most two as its whole position space up to homotopy, with a fixed positive clearance. With pins of three quarters of a step each contact face may be off by less than a quarter step.
- limits: Ideal guides that forbid turning. No assembly or physical trial.
- for: M T
- needs: planar_part crossbar_grid
```

## (b) index/lean.csv

No row. There is no accepted Lean file. `scratch/ThreeRooms_unfinished.lean` is a draft for the three-room board (one lap never shrinks, two laps do) with an explicit recipe of 140 changes. It uses a tactic that Lean 4.12 lacks, so its finite checks must be rewritten.

## (c) research/families.csv

```
planar_part,One sliding plate reaches every two-dimensional complex,universal/planar_part.md,Every two-dimensional complex occurs,motion,one plate in a plane and one slider on a Y-shaped track or two straight bars,slide the plate or the slider,full configuration space,realize any finite complex of dimension at most two,number of parts and coordinates,proof,a hall with three families of outlines gives every presentation complex and three arms are necessary,homotopy type only with ideal guides and no travel prices,one_body guide_limit guide_shell
planar_border,Where loop questions become undecidable,universal/planar_part.md,Nothing less will do,motion,one plate with tracks and contacts between pairs,slide parts,full configuration space,decide whether a closed motion shrinks,number of tracks and branches,proof,undecidable exactly from the first branch or the second track on and decidable for one unbranched track,polyhedral rules and the published solution of the word problem for manifolds of dimension three,planar_part guide_limit one_body_loops
planar_solids,Stepped relief maps with one pin per bar,universal/planar_part.md,Solid parts,motion,one plate and three straight bars,translate without turning,full configuration space,keep the grid complex with clearance,seven places of contact,proof,a strong deformation retraction onto the legal cells with clearance one minus the pin size,ideal guides and no physical trial,planar_part crossbar_retract triangle_plate
three_rooms,A projective plane on a five by five board,universal/planar_part.md,Three rooms to try by hand,motion,a token with three pages on a grid,step the token or turn a page,board point and page,shrink a closed walk,unit steps,proof,one lap around a room never shrinks and two laps do with 113 poses and 112 squares forming a projective plane,small board by hand or program,planar_part one_body
```

## (d) index/known.md

```
### stallings_embedding
- cite: Dranišnikov and Repovš, Embedding up to homotopy type in Euclidean space, Bulletin of the Australian Mathematical Society 47 (1993) 145-148, https://doi.org/10.1017/S0004972700012338
- says: A short proof of Stallings' theorem that every finite complex of dimension n is homotopy equivalent to a subcomplex of Euclidean space of dimension 2n. Only the abstract was read.
- gives: Four coordinates suffice for the bare shape of a complex of dimension two. It says nothing about rules between pairs of parts, which planar_part adds.
- for: M
- where: research/universal/planar_part.md

### three_manifold_words
- cite: Aschenbrenner, Friedl, Wilton, Decision problems for 3-manifolds and their fundamental groups, https://arxiv.org/abs/1405.6274
- says: Theorem 4.1, the word problem is uniformly solvable for fundamental groups of manifolds of dimension three. Theorem 4.2, these groups are residually finite, by geometrization and Hempel.
- gives: The decidable side of planar_border, for one plate with one part on an unbranched track or one part with three coordinates.
- for: M limit
- where: research/universal/planar_part.md
```

Add `research/universal/planar_part.md` to `where` of `scene_groups` and `word_problem`.

## (e) research/README.md, topic table

```
| What can one sliding plate add to parts on tracks? | [Every two-dimensional complex, and the exact border](universal/planar_part.md) · [Generator](../lab/planar_part.py) · [Tests](../lab/test_planar_part.py) |
```

## (f) research/open_questions.md, section "Universal theorem"

```
| [A plate and two solid bars](universal/planar_part.md) | One plate and two straight bars with rules on pairs reach every complex of dimension two, and so do three bars with plain pins as real solids. The two-bar rule is not a pair of connected translating solids. | (M T) Decide whether a plate and two straight bars can be made from connected solids. First test the three-room board, where outlines enclose the rooms on all sides. |
| [One free part with four or five coordinates](universal/planar_part.md) | One free body with six coordinates reaches every complex of dimension two. One part with three coordinates cannot, since its groups are residually finite. | (M limit) Try a body that slides in space and turns about one axis. Its positions form a manifold of dimension four, where dimension alone no longer forbids anything. |
| [Dimension three with a plate and bars](universal/planar_part.md) | A plate and a few bars reach dimension two. | (M) Ask for the fewest straight bars beside one plate that reach every finite complex of dimension three. |
```

## (g) index/dead_ends.md

```
### plate_with_one_bar
- tried: Carry every complex of dimension two with one sliding plate and one straight bar or ring.
- why: All positions then lie in ordinary space, so first homology has no torsion and the projective plane is impossible.
- where: research/universal/planar_part.md
- instead: planar_part, a track with one branch or a second bar.
- for: M limit

### shared_walls_rise
- tried: Turn a page while the point stands on any wall inside it.
- why: The inner walls are carried along and each room is filled on its own, which kills every loop.
- where: research/universal/planar_part.md
- instead: Turn pages only on their outlines. This needs a station between closed and fully turned.
- for: M

### private_station_per_page
- tried: Give every page its own arm in the plane of two straight bars, each arm with a station of its own.
- why: With one station of its own per arm, the arms from one center can have it only at the left, right, top and bottom ends. So at most four arms fit.
- where: research/universal/planar_part.md
- instead: Let pages that do not meet share an arm. Three arms serve every complex of dimension two.
- for: M
```
