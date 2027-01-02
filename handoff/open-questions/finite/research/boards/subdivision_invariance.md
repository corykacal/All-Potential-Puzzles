# Can extra stations on the tracks reveal a difference that was invisible before?

**No, for stacks of tracks. If every record that solves one stack also solves another, this stays true after every joint has been cut into shorter steps, as long as the same number of steps is used in each height band for both stacks.**

Side taken by this note: invariance. Settled so far: invariance for every source and every target made of paths whose start and goal are their two ends (`Lean-accepted`). It fails when the target has one closed loop, and it fails for first-arrival records that must defeat two rivals at once (both computed, see below).

| Statement | Status |
|---|---|
| For any family of sources and any stack of tracks as target, inclusion of ordinary records passes to the cut graphs, for every number of steps per band. For two stacks of tracks it holds before the cut exactly when it holds after it (`subdivision_adds_nothing`, `stacks_iff`) | `Lean-accepted` in [SubdivisionSafe.lean](../../proofs/SubdivisionSafe.lean) and [SubdivisionFirst.lean](../../proofs/SubdivisionFirst.lean) |
| For strict stacks it is enough to compare ordinary records that stop at the first arrival (`first_arrival_subdivision`) | `Lean-accepted` in SubdivisionFirst.lean |
| It fails for a target with a closed loop, and for one record that must defeat two rivals at once | `computed`, examples below |

This answers the question of [the probe search](probe_search.md) for strict path stacks: inserting probes never creates a separation there. The argument below is a summary. A full written version is still missing, and the Lean files carry the proof.

## The argument in short

Let J be the joint graph of the first stack and T one track of the second. For a station v of J that can be reached from the start, look at every ordinary walk in J from the start or the goal to v. Play the same commands on T from its first or last station and note the least station where T can end. Let f(v) be the greatest of these least stations. One more command moves a least endpoint down by at most one, so f changes by at most one along a joint of J. Heights agree, so it changes by exactly one, and f sends joints to joints. It sends start to start and goal to goal. A map of this kind survives cutting both graphs into shorter steps in the same way, so it carries every record of the cut J to the cut T.

The existence of such a map without marked ends is the theorem of Hell and Zhu, Homomorphisms to oriented paths, Discrete Mathematics 132 (1994), https://doi.org/10.1016/0012-365X(94)90235-6.

## Two places where extra stations do help

* Target with one closed loop, height four. The source is the track 0 1 2 1 2 3 4 with one dead-end station at height 3 above its first station at height 2. The target is the track 0 1 2 3 2 1 2 3 4 with one more station at height 2 joined to both stations at height 1. Every ordinary record of the source solves the target. With a peek, up up (peek up) down up up up solves only the source.
* One record must solve 3121 and 3231 and fail on both 3131 and 323121, at height four, ending at the first arrival at the top. No ordinary record does this. A record with peeks does.

## Reproduce

~~~sh
python -B lab/test_subdivide_tracks.py
~~~

The programs are [subdivide_tracks.py](../../lab/subdivide_tracks.py) and its test. SubdivisionFirst.lean imports SubdivisionSafe.lean, so compile that file first.
