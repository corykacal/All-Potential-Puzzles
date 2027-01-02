# Blind Beacon

Can you guarantee a bead reaches the beacon in ten tilts **without seeing its starting chamber**? Now let a keeper silently ignore any one tilt. Doubling each command works because repeating a settled tilt has no effect. Can you beat twenty?

## The challenge

~~~
z=0       z=1
ooo       oo.
.oo       o.G
o.o       o..
~~~

Coordinates start at zero. Positive x goes right, positive y down the page and positive z from the left map to the right. Open chambers are o and G. A dot is solid. Join every face-adjacent pair of open chambers, including four vertical passages where the maps overlap. The beacon G is at (2,1,1).

One bead starts at any of the twelve chamber centers or at a settled stop. Choose the entire sequence before learning anything about its position. Capital X, Y, Z apply force along the positive axis, lower case along the negative axis. Run to rest after each command. A skipped command leaves the bead still and counts toward the cost. At declaration inspect only the final chamber. The ordinary solution can restore the bead to G from any settled stop. A keeper can then set a fresh hidden start.

## Exact lengths and counts

| Guarantee | Minimum commands | Number of shortest words | One witness |
|---|---:|---:|---|
| All starts | 10 | 1 | `zyxZyXzYXZ` |
| All starts and zero or one omission | 19 | 16 | `zyzxZyxZXyXzYzYXXZZ` |

[The all-budget proof](beacon_rate.md) obtains the exact minimum for every number of omissions. The [Lean development](../../proofs/BlindTilt.lean) verifies the abstract search recurrences and repetition laws. [BeaconRate](../../proofs/BeaconRate.lean) proves the chamber-specific optimum, including a check of the transition table against the open cells.

Track a set S of possible locations after a prefix with no omission, and T for exactly one omission. Initially S is the whole maze and T is empty. For command map f the new pair is

$$
(S',T')=(f(S), f(T)\cup S).
$$

The second term includes every way to use the omission now. This proves the invariant by induction. For ordinary play discard T. Search the resulting finite graph in breadth-first order until all possible positions equal G. Count shortest words by adding the multiplicities of all incoming commands from the preceding level. Distinct commands count separately even when their images agree. This proves minimality and accounts for ties.

The [independent check](../../lab/test_tilt_beacon.py) reads the chambers and passages back from the nominal solid description and searches **backwards**. Given starting sets A and B from which a suffix works with one remaining omission or none respectively, prepending f changes them to $B\cap f^{-1}(A)$ and $f^{-1}(B)$. Start both at the singleton beacon. The lengths and counts agree. Replaying each single deletion breaks the ordinary word for at least one start and preserves the robust word for every start.

## How the board was found

The [search](../../lab/tilt_beacon.py) covers every nonempty subset of a 3 by 3 by 2 box, joining all face neighbors. Reflections of each axis and exchange of the first two axes give 16 symmetries preserving lengths, counts and use of all directions. Disconnected boards cannot bring all starts to a single target. Of 262,143 masks there are 6,438 connected representatives. For each representative test every target.

Among targets with a **unique shortest ordinary word using all six directions**, the maximum length is ten. Eleven targets on the chosen representatives attain it. Symmetries fixing a board may still exchange targets. This census does not maximize omission resistance.

Collecting all possible starts is an instance of [automaton synchronization](https://www.mathnet.ru/eng/rm10005). [Tilt Automata](https://doi.org/10.4230/LIPIcs.SoCG.2026.44) studies gathering in planar full-tilt mazes. The evidence here concerns this three-dimensional census, fixed beacon, deletion test and conversion to a solid. Priority is unverified.

## Four plates with vertical support

The [sphere transfer theorem](tilt_solid.md) supplies the dynamics. In mm use pitch 18, chamber parameter 7, passage half-width 2, sphere radius 1.25 and stock margin 2 beyond the chamber. These satisfy all three strict inequalities. The twelve chambers and thirteen passages fit a 54 by 54 by 36 block from (−9,−9,−9) to (45,45,27). Cut at z coordinates −9, 0, 9, 18, 27. Each of the four plates is 9 mm thick. Build toward the chamber center plane. Plates 1 and 3 are turned through 180 degrees about x for printing. Undo the rotations and translations to register the plates in assembly order.

**Support claim.** In each orientation every nominal solid point has material vertically below it down to the bed. Indeed, with local chamber coordinates the horizontal void obeys
$$
 |x|+|y|\le B,\qquad \max(|x|,|y|)\le B-|z|.
$$
It only expands as the build approaches the center plane. Horizontal passages appear at distance a from that plane and remain open. A vertical passage starts at the midplane cut and ends at distance B/2 from its chamber center. Its full square lies inside the chamber by then since $2a<B$ and $a+B/2<B$. No chamber on the other level reaches across the midplane since $2B<P$. Thus the void sections are nested by inclusion and the complementary material sections only shrink. This argument applies to other boards with the same cuts and inequalities.

This is continuous geometry. Slicer behavior, seams, alignment, retention, inspection of the final chamber and player trials remain open. The motion theorem assumes frictionless overdamped contact, immediate changes of force and time to settle. A hand-rotated dry bead can violate those assumptions. No mesh, print or play test is claimed.

## Reproduce

~~~
python -B lab/tilt_beacon.py
python -B lab/tilt_beacon.py --census
python -B -m unittest lab.test_tilt_beacon lab.test_tilt_solid
python -B lab/tilt_beacon.py --plate 0
~~~

The last command emits OpenSCAD text on standard output. Select plates 0 through 3 separately. Use `--solid` for the assembled block or `--slab` with 0 through 2 for sections cut only at chamber center planes in assembly coordinates. See the [geometry generator](../../lab/tilt_solid.py).
