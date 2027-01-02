# False Twin · four identical solids with two very different fits

Can four copies fill a box? Can they get there? Can they get there one piece at a time? These questions give different answers even for the same inventory and the same target shape.

**Finding.** Four copies of the octacube below fill a 4 × 4 × 2 rectangular solid in two ways up to proper box rotations. One packing requires joining two preassembled pairs. The other packing is isolated even if all four rigid pieces may translate and rotate simultaneously. In a census of all 6,922 octacubes, only this shape and its mirror combined a packing that requires a pair split in the straight-axis model with another packing that permits no initial relative translation.

The census and certificates are local, in-memory research results. The numerical claims below are reproducible from the rules and integer data. The proof concerns ideal solids. There has been no physical fit test or independent historical priority determination.

## What counts as a fit

A cell at xyz is the closed unit cube with lower corner (x,y,z). A piece is a face-connected union of cells. Interiors of different pieces may never overlap. Boundary contact is allowed. Each piece undergoes a proper rigid motion. The target box is the desired exterior shape of the assembly. There are no walls around the puzzle during assembly or separation. Hand support is allowed. Gravity, friction, bending and elastic snap fits are outside this model.

Every exact packing of these pieces in the target can be enumerated on the grid, even if the initial placement search allows arbitrary rotations. To see this, consider each constituent unit cube individually. Visit target cells in increasing order of x + 4y + 16z. Once earlier cubes have been accounted for, the remaining region near the next lower corner is the positive octant. Every adjacent octant with a negative coordinate relative to this corner is outside the box or belongs to a previously filled cell. The finite union of remaining closed cubes covers the corner by approach from the open positive octant. A cube touching there must present a vertex, since its face or edge would give a two-sided line through the corner. Its three incident unit edge vectors are mutually orthogonal and componentwise nonnegative. They must be the three coordinate vectors in some order. This identifies the entire next unit cube and proves the claim inductively. This argument requires exact filling by congruent unit cubes.

## The two packings

The piece in a convenient local orientation has cell coordinates

    000 010 020 120 001 121 131 231

Use four copies of this single handedness. In the grids, x increases across a row, y down the page and z from layer 0 to layer 1. Digits identify pieces only for the assembly recipe. The following representatives have the same silhouette.

    A · pair assembly           B · isolated fit
    z=0     z=1                 z=0     z=1
    0112    0332                0111    0221
    0133    1132                0122    1123
    0023    1022                0032    1033
    1223    1003                3332    3002

The placements below map integer cell indices, including the necessary shifts for reversed axes. Each linear part has determinant +1.

| Piece | A | B |
| --- | --- | --- |
| 0 | (x,y,z) | (x,y,z) |
| 1 | (x,3−y,1−z) | (3−y,x,z) |
| 2 | (3−x,y,1−z) | (3−x,3−y,z) |
| 3 | (3−x,3−y,z) | (y,3−x,z) |

In A, move pieces 2 and 3 as a unit in +x while holding 0 and 1 still. Separate the two pairs far enough that their x projections are disjoint. Within the first pair, 1 slides out in +z relative to 0. Within the second pair, 2 slides out in +z relative to 3. Reverse these steps to assemble. The straight-line rule below certifies the complete sweeps.

There are 16 distinct oriented placements in the box and four unlabeled exact covers. Label the first unseen occupant 0, the next 1, and so on in the x-fast scan. The first two strings form A's orbit under the eight proper rotations preserving the box. The last two form B's.

    01120133002312230332113210221003
    01112100223033320001110312333222
    01110122003233320221112310333002
    01123100332012230002110213221333

## Discovery procedure

1. Start with one cell. At each size adjoin each distinct unoccupied face neighbor of each shape. Apply all signed coordinate permutations of determinant +1, subtract the coordinatewise minima and sort the cells. Use the least resulting tuple as the canonical key. Keep one per key. A spanning tree of any connected shape has a leaf whose removal keeps the others connected, so this growth covers every shape. The counts for sizes 1 through 8 are 1, 1, 2, 8, 29, 166, 1,023 and 6,922. This agrees with [OEIS A000162](https://oeis.org/A000162). Reflections are distinct when no proper rotation identifies them.
2. For each octacube generate all distinct proper orientations and integer translations inside the box. Encode each as a bit set on the 32 cells. Across all shapes, 3,977 have a placement, totaling 88,029 distinct shape–placement pairs. Of these shapes, 3,762 can cover the origin.
3. Search exact covers by putting a disjoint placement over the first uncovered cell. A completed branch uses four identical pieces with labels assigned by order of discovery. This removes permutations of the pieces. A second count, independent of the branching rule, indexes disjoint pairs of placements by their union mask. Join complementary masks and retain sorted placement indices i < j < k < l with the first pair (i,j) and second (k,l). Both counts give 1,933 fixed-frame covers from 224 tiling shapes.
4. For recognition under global box rotation, transform each grid by all eight proper box symmetries, normalize occupant labels again and retain the lexicographically least grid. This gives 521 cover orbits. Of the 224 tiling shapes, 161 have one orbit and 22 are achiral. The kinetic census below uses the 1,933 fixed-frame covers.
5. Test recursive straight separation. For a current set U and each nonempty proper subset S, consider +x, +y and +z. S can translate to infinity in the chosen direction iff no line of cells parallel to the axis contains a cell of S followed at a greater coordinate by a cell of U outside S. Compare **all** distances along that line. Occupants can have gaps after previous splits. The condition is sufficient because transverse cell interiors on different lines are disjoint, and necessary because the trailing cell would have to pass through the leading one. Testing complements accounts for the negative directions.
6. Assign a singleton cost 0. The cost of an allowed split is the maximum of its two recursive costs and the size of its smaller side. Minimize over allowed splits. An unsplittable nonsingleton has infinite cost. Remember separately whether any first split was possible. The cost is a measure of how many pieces must move together at some stage, with unlimited open workspace after a split.

| Best complete plan | Fixed-frame covers | Shapes admitting a cover |
| --- | ---: | ---: |
| Single pieces can be peeled throughout | 1,601 | 163 |
| A two-against-two split is required | 74 | 38 |
| First split possible, no complete straight-axis plan | 248 | 24 |
| No initial straight-axis split | 10 | 5 |
| Total | 1,933 | 224 distinct |

Shape counts overlap. The single, pair, partial and locked classes have 161, 34, 20 and 3 shapes respectively that occur only in that class. Two shapes each occur in single and partial, pair and partial, or pair and locked. The last two are the mirror pair of interest. In the canonical convention of step 1 their keys are

    000 001 002 012 100 112 113 123
    000 001 002 010 102 112 113 213

A failed recursive split is inconclusive about moving through a bend, returning a previously shifted part or rotating. In particular, the 248 partial cases are candidates for further tests. The certificate for no first translation uses full occupancy of the initial box. It cannot be applied without qualification after pieces leave.

## Translational lock

For each positive axis form a directed contact graph. Add i → j if a cell of j immediately follows a cell of i across a face perpendicular to that axis. For sufficiently small translations from the packed state, each face enforces component displacement δᵢ ≤ δⱼ along that axis. Otherwise the face neighbors penetrate while their transverse projections still overlap. Strong connectivity on an axis forces every piece to have identical displacement along it.

Conversely, if a graph has more than one strongly connected component, a sink component is a proper subset free to slide out along that axis. In a fully occupied box, no line can leave the sink after entering it without producing an outgoing edge. Thus failure of every first straight split in this census proves local and hence continuous translational lock, including simultaneous independent translations. This applies to the ten locked covers at zero clearance.

For A the y and z graphs are strongly connected. The x graph has components {0,1} and {2,3}, directed from the former to the latter. For B all three graphs are strongly connected. As cross-checks these are the face counts by source row and destination column, omitting self contacts.

| Axis | A | B |
| --- | --- | --- |
| x | 0222/2022/0002/0020 | 0222/1020/0101/1020 |
| y | 0210/2001/1002/0120 | 0102/2022/0102/1010 |
| z | 0200/0002/2000/0020 | 0200/0020/0002/2000 |

## Rotations and simultaneous motion

Blocking graph tests can miss rotations. For the two packings above a small integer certificate handles them. The contact-velocity approach is related to [Wang, Song, Isvoranu and Pauly, §3](https://sutd-cgl.github.io/supp/Publication/papers/2019-SIGAsia-TopoInterlock.pdf#page=5). The numerical certificates and argument here are specific to these grids.

Fix piece 0 to remove common rigid motion. Measure positions in doubled coordinates centered on the box. Visit cells in increasing x + 4y + 16z. At each cell visit neighbors in +x, +y, +z order. Skip out-of-box neighbors and faces of a single piece. Each grid has 36 retained faces. Let i be the current occupant, j the neighbor and n the positive unit axis toward the neighbor. The shared face center is

    r = 2(x,y,z) + (1,1,1) + n − (4,4,2).

Construct a row with six columns per piece in order 1, 2, 3, each block ordered (vx,vy,vz,ωx,ωy,ωz). Place −(n,r × n) in block i and +(n,r × n) in block j, skipping block 0. Fill the rest with zeros. For the resulting 36 × 18 matrix M every feasible first-order relative motion u satisfies Mu ≥ 0. This is the separating normal velocity at each face center, since n · (ω × r) = ω · (r × n). Center constraints alone suffice for these exclusion proofs. A candidate satisfying them still needs a collision check before it is a constructive motion.

**B, the isolated fit.** Use zero-based indices throughout. Each digit below is one row weight.

    w = 333133111133313311331373111717117331
    rows = 0,1,2,3,4,5,6,7,8,9,10,11,12,13,16,17,19,20
    determinant with all 18 columns = 3072

Direct integer multiplication gives wᵀM = 0. Every weight is positive. Hence every entry of Mu must vanish, and the determinant forces u = 0. The determinant can be checked by fraction-free elimination.

This rules out even a continuous escape with no well-defined starting velocity. Otherwise take a sequence of distinct legal relative configurations approaching B. Divide translations and rotation-matrix differences from the identity by their common maximum norm and pass to a convergent subsequence. The limiting vector is nonzero. Orthogonality makes each limiting rotation difference skew-symmetric, hence representable by an angular velocity. Each tested center lies in the relative interior of a face. A strictly negative first-order separation there would make the two solids overlap in a neighborhood of that center for sufficiently small changes. Thus the limit must satisfy Mu ≥ 0, a contradiction. Reversing any assembly path would give such an escape.

**A, the coordinated split.** Let d translate pieces 2 and 3 by +x with all other entries zero. The following is a separate certificate for A.

    w = 110311210111110321011101310121203110
    rows = 0,1,3,4,5,6,7,9,10,11,13,15,16,17,19,21,24
    omit column 6, the x translation of piece 2
    determinant of the resulting 17 × 17 minor = −1536

Here wᵀM = 0 with nonnegative weights. The 28 positive-weight rows annihilate d. The other eight rows have dot product +1 with d. The minor gives rank 17 on the positive-weight rows. Every admissible infinitesimal motion is therefore a nonnegative multiple of d.

In fact a sufficiently small finite departure also lies on this ray. If a nearby sequence left it, subtract from each configuration the pure pair translation qd with q equal to the x displacement of piece 2. The reference qd need only preserve the 28 selected contacts, which it does even if q is slightly negative. These faces remain in contact with overlapping relative interiors because q is tangential there or both pieces shift together. Normalize the nonzero residual translations and rotations as before. At the reference contacts use points in the overlapping interiors tending to the original centers. The limiting residual has zero column 6 and satisfies the 28 inequalities. The positive weights and minor force it to vanish, a contradiction. Negative pure q penetrates at the eight remaining faces. The feasible ray is independently realized by the full +x sweep.

## Physical interpretation and next experiments

- **One-piece proposal.** In the stated local orientation rotate coordinates to (x,(y+z)/√2,(z−y)/√2). The four lowest cells are 020, 120, 131 and 231. Each other cell has a face neighbor directly downhill in +y or −z. Faces are vertical or inclined at 45°. The bottom contacts would be edges. A small horizontal trim gives two bed strips. For a proposed 12 mm pitch, try 0.2 mm inset per exposed side and a 1.2 mm vertical trim from the lowest actual edge to obtain 2.4 mm wide strips. Keep internal joints connected. Check the first layer, narrow contact near corners and layer-by-layer support in the slicer. No bridge or adhesion performance is certified.
- **Alternative.** Split the piece across the single face joining 120 and 121. One connected half contains 000, 010, 020, 120 and 001. Print it with 001 above 000. The other contains 121, 131 and 231 and lies flat. Joining the halves accurately is then an extra fabrication operation. A new fit audit is needed for any registration features.
- **Falsification targets.** Recompute covers and verify both exact minors after any change of coordinates. Try rotations and interim shifts on the 248 partial covers. For physical prototypes test direct pair insertion, unintended one-piece escapes and excessive rotational freedom separately. Inset, chamfers, elastic deformation or a changed target invalidate direct use of the zero-clearance stress proof. A tolerance analysis must say which of its own assumptions it has verified.

## Prior work and provenance

The census grew the pieces from cells without importing an existing puzzle geometry. The choice of a dual-mode piece, the two grids and their integer witnesses came from this project’s search. Similar design questions and proof techniques have established precedents.

- [George Sicherman, Entangled Polycubes](https://sicherman.net/ctangle/index.html) collects small nonseparable box tilings and examples requiring direction changes or rotation. Those examples motivate the separate partial class.
- [On the Qualitative Structure of a Mechanical Assembly](https://www.aiinternational.org/Library/AAAI/1992/aaai92-108.php) introduces blocking graphs for assembly motion. [The rigid assembly survey](https://sutd-cgl.github.io/supp/Publication/papers/2021-EG-AssemblySurvey.pdf#page=6) contrasts graph and inequality tests.
- [Chen, Wang, Song and Bickel, Computational Design of High-level Interlocking Puzzles](https://sutd-cgl.github.io/supp/Publication/papers/2022-SIGGRAPH-High-LevelPuzzle.pdf) studies configurations and disassembly plans that allow temporary shifts. Those broader plans go beyond this census’s straight splits.
- [Prusa’s design guidance](https://help.prusa3d.com/article/modeling-with-3d-printing-in-mind_164135) discusses orientation, overhangs and printer-dependent clearances. The proposed dimensions above are starting values for a future experiment.
