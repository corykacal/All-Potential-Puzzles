# Shared plates: what was attacked and what held

Checkers: `lab/test_plate_cells.py` (exact rational arithmetic) and `lab/test_plate_rings.py`. Both draw the parts again from the text and import nothing from the other scripts.

## 1. `opaque_limits`, Theorem 4 of research/universal/hidden_parts.md

**Verdict: BROKEN for plates with more than one display. True for a plate with one display, after the repair of part 1 that the review already gives.**

**Part 2, smallest break of the stated push.** The theorem hides one follower and says that the push along $y=2aS+u$ with $u=4(n-m)-1$ passes the first ramp exactly when the hidden reading is at most $m$. Take $n=2$ and one command. The visible display reads 2 and the command leaves it alone. The command exchanges the two readings of the hidden display. Then $m=1$ and $u=3$. The visible follower needs $p=3+(x-2)$ on the first ramp, and its guide ends at $p=9$. The push stops at $x=8$ on the ideal tracks, and at $x=33/4$ with the full clearance $1/8$. A pass needs $x=10$. This happens for hidden reading 1 and for hidden reading 2, so the push tells nothing.

**Part 2, break of the conclusion.** The theorem says that the mechanism leaks the hidden reading. Take $n=2$ and three displays. Two visible displays read 1 and $n$, and every command leaves them alone. Every command permutes the hidden display. On an active strand of reading $i$ the offset $o_i(x)$ grows with $i$ at every $x$. The guide $-1\le p\le 4n+1$ therefore allows plate positions $-1-o_i(x)\le y-2aS\le 4n+1-o_i(x)$. The lower bound of reading 1 and the upper bound of reading $n$ already imply both bounds for every $i$. On the spine, connectors and return strands the offset is zero for all readings. So the possible plate paths are the same for every hidden reading, and under the no-jam rule the plate gives no clue.

**Part 1.** At the first lane ($a=0$, the only lane when $k=1$) the offset $p=2$ at plate position $(0,0)$ gives relative position $(0,-2,4i)$. This is off the spine, so the pose is illegal. The review already records this as R6, and its repair is correct. The note still has the old words.

**How confirmed.** By the hand calculation above, by the exact cell search in `lab/test_plate_cells.py`, and by a separate step by step scan of the push that gave the same stop $33/4$. The exact search also compares the plate windows at every multiple of $1/16$ in $1\le x\le L-1$ for $n=2,3,4$. For one display the stated thresholds are right for all $1\le m<n\le4$.

**What depends on it.** The last sentence of `opaque_limits` in index/theorems.md, `hide_plate_followers` in index/dead_ends.md, and the line of research/universal/hidden_parts_review.md that certifies Theorem 4. The mechanism of Theorem 1 in the same note does not use it. Part 1 still shows that a hidden follower can block the plate.

**Replacement in research/universal/hidden_parts.md.**

Old: "**Theorem 4 (hiding the followers of the lane plate fails).** In `lane_plate.md` let the player hold only the plate and hide one follower with n≥2 readings. Let command a be a permutation."

New: "**Theorem 4 (hiding the follower of a one-display lane plate fails).** In `lane_plate.md` take a single display with n≥2 readings. Let the player hold only the plate and hide the follower. Let command a be a permutation."

Old: "With the plate at (0,2aS), the hidden offset p=2 is legal on the spine."

New: "With the plate at (0,2aS+2), the hidden offset p=0 is legal on the spine, and the lane there needs p=2."

Add after the proof: "Part 2 needs the single display. Suppose two visible displays read 1 and n and no command changes them, while every command permutes the hidden display. Their guides already imply every limit that a hidden reading puts on the plate. The plate then has the same paths for every hidden reading, and under NJ it gives no clue. Part 1 still applies, so the hidden follower can block the plate."

**Replacement in index/theorems.md, `opaque_limits`.**

Old: "Hiding a follower of the lane plate does not hide its state."

New: "Hiding the only follower of a one-display lane plate does not hide its state. With more displays this can fail."

**Replacement in index/dead_ends.md, `hide_plate_followers`.**

Old: "A hidden follower can block the plate and its state can be felt with a few short pushes."

New: "A hidden follower can block the plate. With one display its state can also be felt with a few short pushes."

**Addition to research/universal/hidden_parts_review.md, after R6.**

New: "### R7. Theorem 4(2) needs a single display

Other visible followers use the same plate and can block the push first. With visible readings 1 and n that no command changes, the plate has the same paths for every hidden reading. The certificate for Theorem 4 covers a plate with one display."

## 2. `lane_rules`, rows `lane_plate` and `lane_graph`, research/universal/lane_plate.md

**Verdict: SURVIVED.**

Every pose within $1/8$ of the tracks was allowed, touching included. This gives the player at least as much freedom as the real contacts. The pose space is then a finite union of convex cells, and the way the cells meet decides all continuous plays of that plate at once. For each plate the search checked these facts.

* Every part of $x\le1$ holds exactly one seat, and every part of $x\ge L-1$ holds exactly one pair of command and output. No pocket exists.
* Every part of $1\le x\le L-1$ joins one left part to one right part. These parts match the active and return strokes of the rule table one to one, and $y$ alone names the lane. So no play changes lanes, cuts a corner, or turns back into another lane.
* The least clipped travel between every two seats equals $2(L-2)d$, where $d$ comes from a separate search of the rule table. Unreachable pairs stay unreachable. Equal seats cost 0.

Range, with one display: all partial injections on 1, 2 and 3 readings with one command, all pairs of commands on 2 readings, all triples of commands on 1 reading, 60 random pairs on 3 readings and 60 random triples on 2 readings. Range, with two displays: all pairs of commands on alphabets of sizes 2 and 2 and of sizes 2 and 1, and 25 random plates with two commands. This is 308 plates. It includes empty domains, identities, fixed points, equal commands and one state. Run with the word `big` for the full range. The plain run covers 112 plates.

Random plays with stops and turns on the same plates decoded to 4707 letters. Every decoded word was legal and no play paid less than $2(L-2)$ per letter, also with immediate inverses. A separate voxel program at pitch $1/8$ gave the same left, middle and right parts on 92 plates with one display.

Three spoiled designs were rejected: no offsets $p$, two inputs with one output, and clearance 2. So the search can detect a failure.

The proof was read in full and no gap was found. No change to the note or the index entry is needed.

## 3. `exact_lane`, research/universal/exact_rods.md

**Verdict: SURVIVED.**

On the same 308 plates, with the closed thickening at $1/8$, the number of parts of the pose space and the number of independent loops (over the field with two elements) equal those of the transition graph. The count uses the cells and their double and triple meetings. Higher topology and the budget statement for path spaces were checked by reading only. The stated costs 52 and 156 for one exchange of two readings agree with $2(L-2)$ and $6(L-2)$ at $L=28$.

No change is needed.

## 4. `free_rules`, row `free_plate`, research/universal/free_plate.md

**Verdict: SURVIVED.**

* All size inequalities used in the proof hold in exact arithmetic for all $n\le6$, $k\le6$, $r\le4$. They cover the first exit argument, the turn bound $9D/R$, the center bound $2\eta$, the marker error and the final tip overlap.
* A square ring was turned about 40000 random axes in each of four tray shapes, with $D=C=10$, $\eta=1/20$ and $R=200000$. The largest turn that fits stayed below the stated bound in every case. No sampled pose lay between that bound and the exit threshold $1/8$. This part is floating point sampling and not a proof.
* Once the markers stay within $1/8$ of the tracks, the exact search of section 2 applies to the marker and gives the same price $2(L-2)d$, including 0 for the empty word.
* The start from assembled seats is a real condition. A square ring also fits its tray after a quarter turn, and the turn bound says nothing about such a start. The note and the index entry state the condition.

The contact rods were not generated. The shell, posts and bridges were checked by reading. No change is needed.

## 5. What research/universal/one_machine.md takes from the plates

**Verdict: SURVIVED.** The note only compares itself with `free_plate.md` and uses none of its statements in a proof. The comparison is accurate: rules, controller and seat price, with no control of extra parts.
