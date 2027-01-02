# Second reading of clearance_critical, and parts that turn

**Questions.** Is `research/universal/clearance_critical.md` right? When does turning matter at a gap the sliding test calls safe? I read its 31,210-byte version. It changed later, so some errors below may be repaired.

## Reading

**No theorem fell.** Read line by line: the proofs of Theorems 1 to 8 and the Sliders arithmetic. `ClearanceInterval.lean` was rerun: accepted, no `sorry`, standard axioms only. Its statements match the note except in items 2 and 3.

**Not checked:** the literature section, the remark on fixed obstacles after Theorem 6, the comparison with `GridMotion.lean`, `clearance_critical.py` and its tests (read, not run). Theorem 8 was read only. My numerical test of Theorem 2 in space failed an assertion and was not diagnosed. It is evidence neither way.

**Errors and gaps, with repairs**

1. Theorem 7, part 3: the planes named there do not cut space into simplices. One cube in a 2 by 2 tray gives a square. They are *among* the planes of the Kuhn triangulation (all differences of any two coordinates), so the conclusion stands. Edges are also misdescribed: different parts may step along different axes, all in the positive direction.
2. Theorem 7 allows a different gap for each pair, Lean has one gap. Repair: use the largest gap r in `whole_places`. A contact with gap r' ≤ r then opens by at least r'. For irrational gaps take a slightly larger rational one.
3. Theorem 6 uses real sizes, `row_opens` whole numbers. Repair: the pattern of equalities and strict inequalities has rational coefficients, so a rational point has the same pattern. Scale it.
4. Theorem 5: left, above, right, below are the corners of the circle, not its edges.
5. Theorem 4, last remark: "one direction less" holds only while the plate cannot leave the rails.
6. Theorem 3: "shrinks in every direction" needs one frame per part and suitable pieces. Cut faces inside a part do not shrink. Repair (sketch): a flat-faced solid is the union, over its inner points x, of the intersections of those face half-spaces that contain x.
7. Abutting pieces of one wall can add false demands at the seam, hence false jams.
8. Print errors of 1/6 mm: proved only for flat, parallel faces.

**Computed, by other methods**

- Counting fitting sets of bars while the gap grows gives the same list up to 6 mm: 18/7, 3, 3.6, 4.5, 36/7, 6.
- **All listed rows are reached**: a legal position of all 11 bars was found for each. The note showed only the first. Whether the shape changes there is open.
- Built bars measure as the note says at 12 settings.
- Homology from whole places equals the complex of Theorem 5 in 60 small puzzles (36 of them empty).
- The rule for pairs of cubes held for 4000 random trimmed pairs in the plane. Gap 1/4 kept pieces and Euler number in 14 two-part puzzles.

## Turning

**Simplest example (written).** A 1 by n bar, trimmed by g in both directions, in an n by n tray. Sliding has no critical gap for 0 < g < 1. With turning, the widest extent is the diagonal, so the bar gets round exactly when (n-g)² + (1-g)² ≤ n², that is

g ≥ (n+1-√((n+1)²-2))/2, about 1/(2n+2).

Below this the space has several contractible pieces (one end marked): four, or eight when the bar also fits leaning. Above it there is one circle. Values: 0.293, 0.177, 0.129 cells for n = 1, 2, 3. For n = 1 a cube in a cubic hole has the same limit, side 1/√2, in every dimension: on the way to another seat some row of the rotation matrix has two equal largest entries, so its absolute sum is at least √2. `plate_turns.md` already has vanishing gaps for long plates.

**Limited turns (draft, untested).** k moving parts made of unit cubes, D = 2 or 3, all faces trimmed by g/2, every turn at most α from the seat orientation. Let σ = sin α, ρ the largest radius of a part about its reference point, δᵢ the largest shift along an axis of a point of part i. If

1. (k+1)g + 2Σδᵢ < 1,
2. g√(1-(D-1)σ²) > (D-1)σ(1-g) + 2ρ(1-cos α),

then the sliding space includes into the turning space by a homotopy equivalence.

*Sketch.* By (1) some grid shift s lies in no interval xᵢ ± (g/2+δᵢ). Put yᵢ = floor(xᵢ+s), move toward y and undo all turns. Take a contact with unit normal n. On each axis c, either both contact points lie on the extreme faces, and the contact opens along c by at least g, or |n_c| ≤ σ, and the loss is below (1-g)|n_c|. The last term of (2) replaces straight paths by true rotations. The turn limit opens too, so Theorem 1 applies for all smaller α. Finish with sliding(g) ⊂ turning(g) ⊂ sliding(g') ⊂ turning(g'), g' slightly larger, and two-out-of-six.

By hand, Sliders at 0.5 mm allows about 1.48°. A bar alone in an 18 mm lane tilts at most 0.54° or 0.81°. The tray has no lanes, so the limit is a rule of play.

*Idea:* speeds from longest contact chains, instead of rounding, should cover blocks of any size, and every small enough gap if tilts stay proportional to g.

## Files

- `clearance_review.py`: the checks above. **It ends with the failed assertion** in `turned_boxes`; everything before it passes.
- `kit_measure.js`, `kit.json`: measures the built Sliders parts, and its output.

**Best next step:** reread the limited-turn proof and test it on random tilted contacts in the plane.
