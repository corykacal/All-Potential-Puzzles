# Which ideas that turn, tip, roll or fold survive a computer check?

**Partial work. Everything here is computed. No physical print was made.** This note runs the "next check" that
[the 17 turning ideas](puzzle_ideas_turning.md) name, on solids where that was done. Five ideas were checked. None of
the 17 was found built, dropped or ranked, and none has been judged from pictures, so their appeal is unknown. Hourglass
and Elbow Room are left out here. Programs are in `lab/unbuilt_checks/`.

| Idea | Biggest risk | Named check | Result |
|---|---|---|---|
| About Face | Binding | Push at friction 0.3 | **Pass with a finger on each end.** One finger often fails. The plate must grow |
| Clean Break | Halves catch at the cut | Sweep a flip with the ring 1 degree off | **Pass if the ring can give by about 0.7 degrees.** Wide slices must be split to print |
| Overhand | Joints must lift | Sweep the real elbows | **Pass.** The click and cord are not decidable by computer |
| Two-Step | Binding | Push one end along the route | **One finger on an end fails.** Only a 10-move route was tested |
| Gimbal Lock | Parts fuse | Gaps and islands | **Fail as drawn.** Flags print in mid air |
| Moonstone | Caps wobble | Sweep caps tilted 1 degree | not run |
| Egg | Loose slices | Sweep a flip with slices tilted | not run |
| Ribbon Cube | Small pins, click strips | Beam sum, then sweep | not run |
| Word Tower | Soft stop | Render 26 letters | not run |
| Three's a Crowd | Soft clicks, marble on a half-open hole | Contact simulation with the marble | not run |
| Peppermill | Size errors add up | Tolerance sweep, then drop | not run |
| Flipside | Bulk, lid height | Sweep the marble through each doorway | not run |
| Comeback | Weak signal | Measure the drag arm | needs a print |
| Somersault | Turning corners | 3D contact at friction 0.3 to 0.4 | not run |
| Turncoat | Play adds up | Two-cube twist, swing at final size | not run |

## About Face

- A second program gives the same counts as the idea's note: 37, 5 and 41 moves, 72 places reached, for play of 0.05 to 0.8 mm per side.
- Push test in the plane on the 41-move route, with dry friction at both feet and only slow viscous drag from the plate:

| Friction | One finger, 20 single swings | One finger, 21 moves of both feet: big end, middle, small end | A finger on each end, all 41 |
|---|---:|---:|---:|
| 0 | 15 done | 14, 17, 15 | 41 |
| 0.3 | 10 | 12, 17, 14 | 41 |
| 0.6 | 9 | 12, 17, 14 | 41 |

- Failures without friction show that one finger often sends a foot into another slot. That is steering, not binding.
- The solid bar never touched the plate in 406 poses at 0.35 mm per side, nor at 0.2. At 0 it touched.
- Away from the holes, the widest round opening in the lip has radius 3.82 mm (4.08 with slots 0.2 mm wide of size), against a small foot of 5.
- A random search for a way out with the bar the wrong way round over a pair of holes raised it 2.4 mm at most of the 6.2 needed. This is a search, not a proof. The big foot overlaps the small hole by only 0.65 mm, 0.45 when holes are 0.2 mm wide of size.
- A 156 mm plate leaves a rim only 0.6 mm thick. Make the plate at least 1.5 mm wider on every side.

## Clean Break

- If the whole ring is off by the same angle, both halves reach over the cut after a half turn. At rim radius 44 mm and 0.25 mm per face that leaves 0.33 degrees. The 0.65 degrees in the idea's note is the value for one half off alone.
- At 1 degree off, the first touch comes near 96 degrees of the flip and would force the halves 1.04 mm apart by the end. Turning the ring back by about 0.7 degrees clears it. After that first touch the contact is a ramp of about 1 in 80.
- Without a chamfer the first touch is a step of 0.12 mm at 1 degree and 0.73 mm at 2 degrees. A 0.8 mm chamfer turns the step into a slope. It does not remove the contact, so the click must let the ring give.
- A half hub and a 30 degree slice pass the repository's print check. Slices of 60 degrees and more fail it in one piece. Split on the middle plane, the 30 and 120 degree slices pass.
- The axle clip, the click and the heart outline were not modelled.

## Overhand

- With real mitred eight-sided elbows, 15.8 mm across flats and lifted 2.25 mm, 60 of the 40,320 direct orders from the longest shape close one trefoil and none closes the other. The older program with round bars gives the same numbers. Bars of 16.2 mm give the same.
- A ridge alone lets a shut joint slide along the ridge by the slack of the cord in its hole, 0.75 mm. A cone round the hole cuts that to 0.3 mm.
- By hand sum the cord must pull about 7 N to hold the chain level if the elbows are 35% solid, and 19 N if fully solid.

## Gimbal Lock

- The gaps are 0.45 mm between rings. With a sideways flag the gap to the next ring is only 0.22 mm.
- An axle end reaches about 3.4 mm past its ring with nothing under it, and a flag that points down starts in mid air. Both break the 1.2 mm limit of `lab/engine/print.js`. A cure to try is a flag pressed on after printing.

## Two-Step

- The listed board has all 84 places joined. This program counts 36 moves from start to goal, where the idea's note has 35 and 34. The difference is not explained.
- If the two ends of the bar are alike, the nest can be filled in 10 moves. The ends and the nest must differ.
- On that 10-move route, two fingers finish every move at friction 0 to 0.6. One finger on an end finishes none of the 4 moves of both feet, and a finger in the middle finishes 3.

## Print first

Overhand: three elbows on a cord, from `overhand_elbow_short.stl` (two 9 mm half arms) and `overhand_elbow_long.stl`
(18 and 31.5 mm). They settle the click and the cord. About Face: four slots and the bar, with sizes in
`about_face_solid.py`. No test file was made for it.
