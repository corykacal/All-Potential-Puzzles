> Unfinished. First state of a second reading of tracking_fibers.md. Full text follows.

# Referee report on tracking_fibers

State so far. Every theorem of the note survives, with repairs.

- Lemma 1, Theorem 1, Lemma 2, Theorems 2, 3, 4 and 6: correct. Wording repairs only.
- Theorem 5: correct. The first half has a three line proof: the circle exp(e(cos t x + sin t y)) is already transverse to a hyperplane that contains x, y and misses [x,y].
- Wrong as worded: "Randomisation does not help either" when only each pose separately has to succeed with probability one. Counterexample: G = T x T on itself, X = T x T minus {(y,0): 1/4 <= y <= 3/4}, reading y. A random hidden shift made before the slit is reached works from each pose with probability one, and no single command works from all poses.
- Wrong without incompressibility: the three reset criteria of section 5. Counterexample: an ellipse that makes half a turn while the circle K makes one, with uniform scaling as a control.
- Wrong as worded: "continuously varying star-shaped fibers can always be tracked if uniform shrinking is a control". A rotating segment.
- Index entry euler_obstruction says "vanish on the pose space". It vanishes on the bundle P of group elements, not on the legal poses X. Counterexample: the shell 1 < |x| < 2 read by direction.
- Index entry surface_readings: SE(2d-1) fails for d = 1 (SE(1) is the line). Use SE(2) for the circle.
