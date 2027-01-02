# CrossbarRetract

1. Accepted by Lean 4.12.0. Number of sorry: 0. Axioms: propext, Classical.choice, Quot.sound. About 5 seconds to compile, once its imports are compiled. Imports: CrossbarGrid, PlatePaths (and through them GridMotion, LongPlays, PairGates, PlateHomotopy, SlidingPlates).

2. Row for `index/lean.csv`:

```
CrossbarRetract,grid_retract corners_legal wheel_retract cells_legal Retraction.every_path Retraction.same_paths,"For bars on straight tracks and wheels with studs of a collision radius r, 1/2 < r <= 1, the space of all allowed poses has a strong deformation retraction onto the grid cells with legal corners; every path between poses of the cells can be deformed into the cells with fixed ends, and two paths in the cells can be deformed into each other among all allowed poses exactly when they can inside the cells",CrossbarGrid GridMotion PairGates PlateHomotopy PlatePaths SlidingPlates,M T
```

3. Changed entry for `index/theorems.md` (for CrossbarGrid.lean and CrossbarRetract.lean together):

```
### crossbar_grid
- status: lean
- where: research/universal/crossbar_retract.md; proofs/CrossbarRetract.lean `grid_retract` `wheel_retract` `cells_legal` `Retraction.same_paths`; proofs/CrossbarGrid.lean `slide_iff_steps` `slide_iff_rounded` `radius_exact` `wheels_iff_clicks` `bumps_iff_steps` `shapes_iff_steps` `jumps_bound`
- says: For crossed sliders and notched wheels and with collision radius above one half and at most one pitch the continuous legal space strongly deformation retracts onto the grid cells with legal corners. Paths and loops in the cells can be deformed into each other among all legal poses exactly when they can inside the cells. Continuous motion joins two legal grid poses exactly when whole steps do, and for every other radius this fails already for two sliders.
- limits: Lean has the retraction for one common radius and for rules between two parts. For unequal bumps and for collision sets of other shapes Lean covers only which poses can be reached, and the retraction has a written proof. Wheels are counted with their turns, and the retraction treats poses that differ by full turns alike. Parts are ideal and move separately, so a flip that drops several parts at once is not covered. Travel distance can change.
- for: M T
- needs: grid_motion
```

4. Sentences of `research/universal/crossbar_retract.md` to change (the others are in [CrossbarGrid.md](CrossbarGrid.md)):

* After the first paragraph ("Any of the coordinates may be a wheel instead of a slider.") add: "Lean checks the retraction and the statement about paths for a common radius and rules between two parts, with sliders and wheels, in [CrossbarRetract.lean](../../proofs/CrossbarRetract.lean). Its formula is a little different. It adds a limited push away from the middle of each cell instead of multiplying by $\lambda$. What can be reached is checked in [CrossbarGrid.lean](../../proofs/CrossbarGrid.lean), also for unequal bumps and other shapes. For these the retraction has the written proof below."

In `research/families.csv`, row `contact_cube`, replace the evidence `proof` by `lean` and add to the limits "Lean has the common radius and rules between two parts".

5. Errors and gaps in the note:

* No error. One simplification: for a common radius the union of the grid cells with legal corners is the allowed space for the radius 1 (`corners_legal`, `cells_legal`), so the result says that all radii in the range give the same space up to deformation.
