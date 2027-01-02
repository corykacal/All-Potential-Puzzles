# Filing notes for `planar_part_review`

**Outcome.** RIGHT AFTER REPAIRS. `planar_part`, `planar_border` and `planar_solids` become `reviewed`. One new theorem, `plate_and_stool`, is `written` and has had no second reading.

| File here | Place in the library |
| --- | --- |
| `research/planar_part.md` | replaces `research/universal/planar_part.md`. It is the filed version with all repairs |
| `research/planar_part_review.md` | `research/universal/planar_part_review.md`, new |
| `lab/planar_part_review.py`, `lab/test_planar_part_review.py` | `lab/`, new, about five seconds |

## (a) index/theorems.md

Replace the three entries `planar_part`, `planar_border` and `planar_solids` by these, and add the fourth after them.

```
### planar_part
- status: reviewed
- where: research/universal/planar_part.md; research/universal/planar_part_review.md; lab/planar_part.py; lab/test_planar_part.py; lab/planar_part_review.py
- says: One plate that slides in a plane and one slider on a Y-shaped track, with one rule between them, have every nonempty finite complex of dimension at most two as their whole position space up to homotopy. One plate and two straight bars with rules on pairs do the same. So every finitely presented group is the group of closed motions and one fixed machine has an undecidable loop question. Where `one_body` needs one loose part with six coordinates, this takes a plate that never turns and one guided slider, three coordinates in all, which is the least possible. It can be played in whole steps on a board.
- limits: A rule is any closed set of allowed pairs of positions. Solids for the slider on the Y are in `plate_and_stool`. Homotopy type only, with no count of moves or travel. Guides are ideal. The rule of the two-bar version is a pair rule but not a pair of connected solids that only slide.
- for: M A limit
- needs: one_body word_problem

### planar_border
- status: reviewed
- where: research/universal/planar_part.md; research/universal/planar_part_review.md
- says: Consider one plate sliding in a plane, other parts on tracks, static obstacles and rules on pairs. All finite complexes of dimension two occur exactly when there is a branched track or a second track. With at most one unbranched track first homology has no torsion, so the projective plane is impossible, and for rules given by compact rational polyhedra the loop question is decidable. Among plates, sliders and single parts whose free positions form a manifold of dimension three, the least total is three coordinates, and only a plate with one branched track has it. With straight bars the least is one plate and two bars.
- limits: The decidable side uses geometrization of manifolds of dimension three through a published survey. The count of three needs rules on pairs. With one rule on three sliders at once every complex of dimension two occurs (`trees_and_interval` in known.md).
- for: M limit
- needs: planar_part guide_limit three_manifold_words

### planar_solids
- status: reviewed
- where: research/universal/planar_part.md; research/universal/planar_part_review.md; lab/planar_part.py
- says: A plate with four stepped relief maps and three straight bars, joined by seven places of contact, has every nonempty finite complex of dimension at most two as its whole position space up to homotopy. On the grid complex the solids stay at least (1-a)/sqrt(2) steps apart for pins of width a between one half and one. With pins of three quarters of a step the two faces that meet at a contact may together be off by less than a quarter step.
- limits: Ideal guides that forbid turning. Errors have to be fixed, so play in the guides is not covered. No assembly or physical trial.
- for: M T
- needs: planar_part crossbar_grid

### plate_and_stool
- status: written
- where: research/universal/planar_part_review.md; lab/planar_part_review.py; lab/test_planar_part_review.py
- says: Two connected polyhedral solids carry every nonempty finite complex of dimension at most two as their whole position space up to homotopy. One is a plate that slides in a rectangle and never turns. The other is a stool with three feet that follows a track with three arms of four steps, each step lifting or lowering one foot by one. They touch at three feet with four stepped reliefs and have three coordinates in all.
- limits: Ideal guides. The stool must follow its track exactly, where a small fixed error is harmless and play is not covered. The levers are long and no size is given. Found during the second reading of planar_part and not read again.
- for: M T A
- needs: planar_part crossbar_grid
```

## (b) index/lean.csv

No row.

## (c) research/families.csv

Replace the rows `planar_solids` and `three_rooms` and add the last two.

```
planar_solids,Stepped relief maps with one pin per bar,universal/planar_part.md,Solid parts,motion,one plate and three straight bars,translate without turning,full configuration space,keep the grid complex with clearance,seven places of contact,proof,a strong deformation retraction onto the legal cells with the solids at least (1-a)/sqrt(2) steps apart for pins of width a,ideal guides and fixed errors only and no physical trial,planar_part contact_cube triangle_plate
three_rooms,A projective plane on a five by five board,universal/planar_part.md,Three rooms to try by hand,motion,a token with three pages on a grid,step the token or turn a page,board point and page,shrink a closed walk,unit steps,proof,one lap around a room never shrinks and two laps shrink in exactly 112 changes that use each of the 112 legal squares once,small board by hand or program,planar_part one_body
plate_and_stool,Two solids with three coordinates reach every two-dimensional complex,universal/planar_part_review.md,Two true solids with three coordinates,motion,one sliding plate and one stool on a track with three arms,slide the plate or move the stool along its track,full configuration space,realize any finite complex of dimension at most two with solids,number of parts and coordinates,proof,a stool that lifts one foot at a time over stepped reliefs carries the rule of the slider on the Y,ideal guides and long levers and no second reading,planar_part planar_solids one_body
least_torsion_board,No board below 25 points gives a projective plane,universal/planar_part_review.md,"The board with three rooms, rebuilt",motion,a token with three families of pages on a grid,step the token or turn a page,number of board points,find a closed walk that shrinks only when run twice,grid points,proof,torsion needs three rooms and a board with three rows gives none so the five by five board is the smallest,plans with three families of outlines as defined in planar_part,three_rooms planar_part
```

## (d) index/known.md

```
### trees_and_interval
- cite: Melikhov and Zając, Contractible polyhedra in products of trees and absolute retracts in products of dendrites, https://arxiv.org/abs/1102.0696
- says: Every compact polyhedron of dimension n embeds in a product of n trees and an interval (Theorem 1.2).
- gives: Three sliders, two of them on branched tracks, carry every complex of dimension two exactly when one rule may concern all three. With rules on pairs they cannot, by guide_limit.
- for: M limit
- where: research/universal/planar_part.md; research/universal/planar_part_review.md

### linkage_reach
- cite: Hopcroft, Joseph and Whitesides, Movement problems for 2-dimensional linkages, SIAM Journal on Computing 13 (1984) 610-629, https://doi.org/10.1137/0213038
- says: Deciding whether a planar linkage can be moved so that a given joint reaches a given point is PSPACE-hard. A linkage can be kept inside a region with straight sides by polynomially many new links.
- read: abstract
- gives: Hardness of reaching a pose with many joints. It says nothing about the shape of the position space or a count of parts.
- for: M limit
- where: research/universal/planar_part.md; research/universal/planar_part_review.md
```

Add `research/universal/planar_part.md` to `where` of `linkage_universality`, and `research/universal/planar_part_review.md` to `where` of `scene_groups` and `three_manifold_words`.

## (e) research/README.md

Replace the row by this one.

```
| What can one sliding plate add to parts on tracks? | [Every two-dimensional complex, and the exact border](universal/planar_part.md) · [Second reading, with two true solids](universal/planar_part_review.md) · [Generator](../lab/planar_part.py) · [Tests](../lab/test_planar_part.py) · [Independent check](../lab/planar_part_review.py) |
```

## (f) research/open_questions.md

* Row *One plate, closed manifolds and hidden loops, second reading*: remove the part on one plate, which is done, and link the row to `universal/manifold_bars.md`.
* Row *One free part with four or five coordinates*: say "One part whose free positions form a manifold of dimension three cannot" in place of "One part with three coordinates cannot".
* Replace the row *A plate and two solid bars* by the first of these rows and add the second.

```
| [A plate and two solid bars](universal/planar_part.md) | One plate and two straight bars with rules on pairs reach every complex of dimension two. As solids this is done for three bars with plain pins and for one stool that tilts (`plate_and_stool`). The two-bar rule is not a pair of connected solids that only slide. | (M T) Decide whether a plate and two bars that never turn can be connected solids, and whether the slider on the Y can do without tilting. First test the three-room board. |
| [Second reading of the plate and the stool](universal/planar_part_review.md) | Two connected solids with three coordinates are written out in section 5 of the second reading. | (M T) Check the estimate for the true rotation and condition 3* of the grid theorem for tracks. Then give explicit lever lengths for the three-room board. |
```

## (g) index/dead_ends.md

```
### one_relief_for_a_page
- tried: Carry the rule between a plate and a slider on a Y by one pin over one stepped relief.
- why: A pin over a relief leaves one interval of heights at each point. A point inside a page is allowed at home and on the turned page and not in between.
- where: research/universal/planar_part_review.md
- instead: plate_and_stool, a slider that lifts one of three feet at a time, or planar_solids with three bars.
- for: M T
```

## (h) index/plain_words.md

Add `planar_part three_rooms plate_and_stool` to the line *loop, loops, ring, knot, rope, string, cord*.

## Checked

With changes (a) to (g) applied to a copy of the library, `python -B lab/index.py --check` passes. All links of both notes work from their final places.
