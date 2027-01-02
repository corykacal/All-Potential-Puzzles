# Limits of the closed triangle of three plates

**Question.** What goes wrong when three plates lock in a ring (entry Snug): assembly, tilt, the shape as drawn, and four plates? The fit is in `crossbar_triangle.md`.

**Setting.** Plates 0, 1, 2 slide along x, y, z, with n stops one pitch apart. Plate F carries studs; plate F+1 feels them with a finger along axis F+2. Both have side α, 1/2 < α ≤ 1. Play γ = 1-α, overlap in height h. The rim is closed, fingers rest on the floor, and there is no frame.

## 1. One-piece plates, slides only

**Written, no second reading.** Let a_F and b_F be the stop of plate F read by its studs and by its finger. Then a_F-b_F ≥ 0 is the lift between the other two plates. Play whole steps in which both may change separately, on open places with a_F ≥ b_F. Let Λ be the largest difference reached.

*The plates come apart, or go together, exactly when h ≤ Λ+2γ.*

Proof. Round readings to nearest stops, halves up; this keeps a ≥ b. As α > 1/2, all nearest stops are open. At ties the choices stay connected, so motions give whole steps. If a exceeds its stop A by more than γ, place A+1 is open: step there. Likewise down for b. So lift ≤ Λ+2γ. Conversely, add γ at both ends. Once F+1 and F+2 are clear, F+2 leaves along -(F+1), then F+1 along +(F+2).

- Λ ≤ n-1, with equality for empty mazes.
- If any push is possible, Λ ≥ 1: the plates gape by a stop, and fall apart if h ≤ 1+2γ.
- For h > 1 loose plates can cheat. Z has stops 0-2, X has 0-1. Close (Z,X) = (1,1), and X = 0 against Y. Z cannot pass from 0 to 2 in normal play, but can through b_X = 0.
- **Computed**, 21-click Snug maze: Λ = 3 stops, the maximum. Loose play is no shorter here.

This agrees with the pocket theorem of `crossbar_triangle.md` (case Λ = 0) and makes its general remark exact.

## 2. Tilt

That note leaves tilt out. Its lock for one-piece plates holds for slides only.

**Computed in the plane, floating point, sampled angles; not with whole solids.** A plate leans out by turning about its own finger. All pockets, h = 1, own finger one pitch below the floor, distance l between its two contacts:

| l | 6 | 10 | 20 | 40 |
|---|---|---|---|---|
| play that suffices | .159 | .097 | .049 | .025 |

Slides alone need play 1/2.

**Draft.** With round pins and no side play, a plate that can be pushed can also turn about its own pin, the other pin leaning along its lane. Three tight pockets block rotation to first order.

**Draft, first order, not sampled.** For that note's frame, one plate per family, slits G thick, plate trim δ, slit play p: no cheat if p(3+(10n+38)/G) < 1-4δ. Derived by bounding a_F-b_F over each plate's possible leans.

## 3. Snug as drawn

`crossbar_triangle.md` says `snug_fit.py` is not in the repository. It is, in `lab/engine/search/`. It tests pin heads but not necks or slots.

- **Written.** A loop of lanes cuts an island out of the slotted floor. So the drawing works unchanged only for mazes without loops.
- **Computed, exact boxes.** The published Y-Z and Z-X mazes each have one loop, so two plates fall into two pieces. Otherwise all 125 allowed half-stop positions fit and 218 are blocked. Plates, then keys and pins, go on by straight slides. Necks of 4 mm and lanes of 4.6 mm are my assumption.
- **Computed repair.** Close the top lane between the last two places of Y-Z, and the lane in the first column of Z-X between rows two and three. It keeps 21 clicks and every plate whole.
- **Computed, first order.** At 0.2 mm key lift and 0.3 mm side play, readings differ by at most 2.01 mm; cheating needs about 2.9. At 0.4 and 0.5 mm the bound is 3.63, so nothing is promised.

## 4. More plates

**Draft, not checked with solids: any number of plates works.** Stack flat plates with pairwise nonparallel directions d_i in the plane. Each pair gets its own distant site: parallelogram studs below, a finger above, windows in plates between. The displacement a·d_i-b·d_j determines a and b, so every table is possible. `crossbar_retract.md` covers continuous motion. Plates drop in one by one between two posts and a lid.

**Written.** Parallel plates feel one number, and reachable pairs fill one interval of it. So four plates along x, y, z cannot carry all six tables. A ring of four needs only two directions.

## Files

No literature was read, only search results.

- `crossbar_triangle_limits.py`: loose play, drawn Snug, loops, repairs. `trio`, `free_by_readings`, `finish` were never run. The command line in its header is missing.
- `explore.py`: loops and loose play. `t1.py`: Snug checks. `t2.py`: the 2.01 mm (scipy).
- `t3.py`: lean-out table. Ignore its rows with negative k: the floor box is degenerate.

**Next step:** check the flat stack for four plates with exact polygons.
