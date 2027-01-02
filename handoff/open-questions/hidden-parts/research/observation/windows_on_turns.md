# Small windows on turning puzzles

> **How far this got.** Short working notes, not a finished note. Result 1 is **Lean-accepted** in `proofs/Windows.lean`. Results 2 to 7 are **draft**, and the small tables are **computed** by `lab/windows_on_turns.py`.

UNFINISHED NOTES (to be rewritten)

Plan of results, proofs sketched:
1. Reversible puzzle with feel (blocked or not): one fixed list finds the starting state up to alike. Goal law: surely reachable iff for each start s one list w puts every start alike to s into the goal.
2. Landmark law: connected + reversible + feel. All alike classes have the same size c, and c divides the number of states of every look. One state that is recognisable at once makes everything knowable.
3. Colourings of places, turns permute places. Alike iff equal on all orbits that meet a window. Scrambles of a known pattern k0: windows suffice iff every turning list that leaves the visible orbits' pattern alone leaves k0 alone.
4. Known set: K -> m(K) + windows. Turns to learn one orbit of n places: between n-1 and n(n-1)/2, both reached (ring; row of neighbour swaps with window at the end). Swaps along edges of a graph: exactly the sum of distances to the window.
5. Yes/no window: suffices iff no turning list except the idle one keeps the red set (distinguishing number 2). Seress: every primitive group except S_n, A_n and 43 others.
6. Window at unknown place: pattern and place both always found iff group primitive and not a ring of prime length.
7. A felt stop teaches at most what a yes/no window would.
Literature: Blaha 1992 (min base NP-hard, cyclic, orbits at most 8, via arXiv 1301.0379), Orlov 2016 (degree of distinguishability s+1-F), Babash 2016, Gill/Kohavi n(n-1)/2, Seress 1997 via arXiv 1407.5288, Tymoczko math/0406542.
