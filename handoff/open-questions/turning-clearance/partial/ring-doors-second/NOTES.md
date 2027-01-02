# Doors on crossing rings: when is every mix solvable?

**Question** (row in `research/open_questions.md`, board in `lab/engine/freewheel/README.md`). Rings of a and b places cross at c and d. A move turns one ring one step. A's door passes bells and pins, B's mushrooms and pins. Like pegs are identical. Moves reverse, so the question is whether all arrangements are connected.

**Coordinates.** Both doors touch c. From c *through A's door* it is p steps to d. In B it is q steps. c has height a in A and b in B; the place behind a door has height 1. A+ sends c through the door, A- reverses it. Supply: α bells, β mushrooms, π pins, α+β+π = a+b-2.

## Two rings that cross twice

**Doors apart fail (written).** If the doors share no place and α,β ≥ 2, put mushrooms at both ends of A's door, bells at both ends of B's: nothing moves. Sharing a crossing is not enough:

**Counterexample (written, computed).** a=4, b=6, p=q=2, α=2, β=4, π=2: the 420 arrangements split into 375 and 45.

**Locked pair (written).** Let 2p=a, 2q<b, 2 ≤ α ≤ a-1. Call two bells paired if they stand in A at heights h, h+p, or in B at b-t, q-t with 0 ≤ t ≤ q-1. Pairs never break: at c and d, the bell at c refuses B+. B- carries both into B until the second is at height 1 and its door stops it. As 2q<b, the first has not reached d, so A touches neither. So their number is constant in play, but not across arrangements. Likewise with A and B exchanged.

**Locked class (written).** Let p=1, G=gcd(b,q)>1, β ≥ b/G. Split B by height mod G; c and d share a class. If it is all mushrooms, A's door has mushrooms at both ends and A is stuck. A touches no other class. So the number of full classes is constant in play, but not across arrangements.

**Too many bells (written).** α ≥ a+1 fails: fill A, put one bell behind B's door.

**Criterion (necessity of 1-3 written, sufficiency only computed).** For 1 ≤ α ≤ a-1, 1 ≤ β ≤ b-1, π ≥ 1 and both doors at c, every mix is solvable exactly when none holds:
1. 2p=a and 2q=b (opposite stays opposite, even without doors)
2. 2p=a, 2q<b, α≥2; or 2q=b, 2p<a, β≥2
3. p=1, G>1, β≥b/G; or q=1, F=gcd(a,p)>1, α≥a/F
4. a=b=4, p and q odd, α=β=π=2

No exception for a+b ≤ 13 and up to 20,000 arrangements (12,578 boards, some outside this range). For α=a-2, β=b-2, π=2 none in 833 boards with a+b ≤ 16 and up to a million arrangements. Freewheel (12, 12, p=4 or 8) avoids all four.

**48 of 362 (computed).** Equal rings (length, second crossing) (6,2),(7,2),(7,3),(8,2),(8,3),(10,3) give this count (a guess: the repository does not name its six). With a+b ≤ 16 and up to 250,000 arrangements, the crossing rule is wrong for 1,288 of 11,504 placements.

**One door only, on A (computed, 15,194 boards, a+b ≤ 14, no exception).** It passes g pegs, refuses x≥2. All solvable exactly when it touches a crossing; g exceeds the number of A's unshared places not at the door; not (p=1, G>1, x≥b/G); not (2q=b, 2p≤a).

**Idea for sufficiency.** Without pins, play A+ on a bell at c and B+ on a mushroom. Eventually the letter after the n-th A equals the letter before the (n-u)-th, u=a-p-1. So some K consecutive A-runs always add to a-p. B likewise, with q and b. A pin lets you choose the letter: shift a run end or delete a run of length 1.

**Failed.** Recolouring pins as bells or mushrooms until one is left forgets which pegs are pins. Case 4 refutes it (supply 2,3,1 is connected, 2,2,2 is not). `TO_RING_DOORS.md` still has this wrong reduction.

## Rings through one common place

m≥2 rings share only c, each with a door beside it. Shape r passes only door r; pins pass all. Ring r has l_r other places (its queue); n_r pegs have shape r.

**Theorem (written).** If n_r ≤ l_r for all r, every mix is solvable.

*Sorting.* With shape r at c, turn r forward. With a pin at c, turn a ring whose queue holds foreign shapes. After l_r turns queue r is clean (only r and pins) for good. If some ring stayed unclean, pins would eventually never reach c; the rings still turning hold no pins, so one shape fills its queue and c: n_r ≥ l_r+1, impossible.

*Joining clean arrangements.* Turn until a pin is at c. Let x of shape r be at c, a pin first in r, y first in s. Then s-, r-, s+, r+, s- swaps x with the pin and only rotates queue s. If y is a pin, one more s+ restores s. Without pins in s its rotation is invisible. So make two pins adjacent in s, arrange all other rings using s, then s using another.

**Converse (written).** For m≥3 with every n_r≥1, n_q ≥ l_q+1 fails: fill ring q and c, and block each other door with a wrong shape. For m=2, l_q+2 fails.

**Doors passing several shapes (computed).** This is enough, without exception among 67,008 boards (two or three rings, at most 8 places): for every proper subset R of rings, even none, at most Σ_R l_r pegs pass only doors in R.

**Adding a ring C at one place y of a board X (written).** Assume every content of X is connected. C has L other places and a door beside y. With at least L passers and L others the whole is connected: fill C with passers, pull them out while inserting others, insert any chosen word. With at most L-1 passers (and two others) it fails: hide them in C away from the door.

## Files

`eng.hpp` engine; `base` all placements (`base14.txt`); `six` the 362; `pq` table; `conj`, `twod` criterion (`ar*.txt`, `twod.txt`); `one` single door; `touch*` common place (other `.txt`). `research/puzzles/ring_doors_many.md` is only a skeleton.

Not done: three doors, three rings crossing pairwise, solution lengths, design, literature, Lean.

**Best next step:** prove sufficiency for p,q≥2, 2p≠a, 2q≠b with the runs.
