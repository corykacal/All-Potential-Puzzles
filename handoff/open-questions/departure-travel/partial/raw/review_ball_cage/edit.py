import sys
p=sys.argv[1]; s=open(p).read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:60]); s=s.replace(a,b)
r("* Theorem 1 (untwisting), Theorem 2 (every budget, contact allowed), Theorem 3 (contact forbidden), Proposition 4 (a part that turns with no restriction at all never works): written.",
"* Theorem 1 (untwisting), Theorem 2 (every budget, contact allowed), Theorem 3 (contact forbidden), Proposition 4 (a part that turns with no restriction at all never works): reviewed. The [second reading](ball_cage_review.md) repaired one step, the front end of the thick stem in Lemma D.")
r("The Lean file does not state the geometry, the continuity or the contraction of path spaces.",
"The places where the ball can be in the maze, for every graph: Lean-accepted in `proofs/BallMaze.lean`. Neither file states turning, the trays, the continuity or the contraction of path spaces.")
r("**Lemma C.** In M both angles are at most 2D/k (k = k_1 or k_2). M is open",
"**Lemma C.** In M both angles are at most 2D/k (k = k_1 or k_2). More sharply, the first part turns by less than 0.036/D and the block by less than 0.0006/D. M is open")
r("and Lemma A bounds the angle by 2D/k <= 1/100. So M is closed.",
"and Lemma A bounds the angle t by 2D/k <= 1/100. For the sharper bound let i, j be two directions in which the tray leaves at most r. As s_i^2 + s_j^2 = 1 + n_l^2 >= 1 for the third index l, one of s_i, s_j is at least 1/sqrt(2). Lemma A gives 0.61 t/sqrt(2) <= r/(2k). The tray of the first part leaves L+2eps = 12.1 in x and 2eps in z, so t <= 12.1/(345D). The tray of the block leaves 2eps in x and y, so t <= 0.1/(172D). In particular the limits of M on the angles are never reached, and M is closed.")
r("*Proof.* All unlisted pairs have a positive gap.",
"*Proof.* First, |q| = |v-u| <= D by the size of the trays. So Lemma B applies to the block, and turning it back about the ball center puts q into I_1 - I_2. In particular -2eps <= q_x <= L+2eps.\n\nAll unlisted pairs have a positive gap.")
r("The thick part of the stem lies in the pocket and the front opening, of half-width 100D, and stays within 8D of the axis.",
"The thick part of the stem lies in the pocket and the front opening, of half-width 100D, and stays within 8D of the axis. Its flat front end has half-width D, so a turn by 2D/k would not be small enough there when D is large. The sharper bound is. In block coordinates the stem is turned by at most 0.037/D. A point at distance at least 20 along the thick part and at most sqrt(2)D off its axis therefore has x <= q_x - 19.99 + 0.037 sqrt(2) < -7.8, well in front of the maze, which starts at x = -2.")
r("The same proof works for any maze in the block that the ball reaches at depth small compared with k_2. It uses nothing about the special tracks.",
"The same proof works for any maze in the block that the ball reaches at depth small compared with k_2, provided the stem stays clear of the maze for every legal ball position and every tilt allowed by the trays. It uses nothing else about the special tracks.")
r("Now deform N in five steps.","Now deform N in four steps.")
r("Together with Theorem 1 these are the announced steps. ","Together with Theorem 1 these are all the deformations used. ")
r("so C is continuous after giving each piece a duration equal to its length and rescaling to unit time.",
"so C is continuous after giving each piece a duration and rescaling to unit time. The duration is |x-A| for a piece in a strip and the length for a segment in a level piece.")
r("* **Weakest step.** Lemma D, the list of pairs that never touch. It is checked by hand from the dimensions, and by program only for the thin stem.",
"* **Size of the turns.** Both parts can turn about every axis, but by less than 0.036/D, which is below a twentieth of a degree. Turning is free in the sense that no joint or guide removes it, as in [free_plate](free_plate.md). Proposition 4 shows that some bound is needed.\n* **Weakest step.** Lemma D, the list of pairs that never touch. It was checked twice by hand from the dimensions, and on random captive poses at the tray limits for five sizes of graph.")
open(p,'w').write(s)
