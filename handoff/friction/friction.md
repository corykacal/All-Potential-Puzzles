# When friction stops a move

**Status.** Written proofs, no second reading. [test_friction.py](../../lab/test_friction.py) decides by brute force whether contact forces can hold a part, and compares that with every formula below.

**Short answer.** A jam is a fact about shape, not about strength. Every push has a critical friction. Below it the part moves. Above it no push of any size moves it. For a part of guided length L, pushed along a line at distance e from the middle of its guide, the critical friction is L / (2e). A puzzle whose moves all have a critical friction above that of the plastic has the same graph of moves as the ideal puzzle ([section 8](#8-the-graph-of-moves)). Friction adds no move. A reversible puzzle becomes one-way only where a move survives and every way back is lost.

## Words

A wall that presses with force N can resist sliding with at most mu N. We write phi = atan(mu). Parts are rigid and pushes are slow. A part travels in one direction and has a little play in the others. A part is **held** if contact forces within these limits balance the push. The **critical friction** of a push is the least mu at which the part can be held.

## 1. The jam theorem

Let z be the small play of the part: in the plane, a shift and a tilt. Contact i allows A_i . z <= g_i. The play region P of all allowed z is a bounded polytope. The push is F (p, c), with p along the travel and c on the play. One unit of drag at contact i acts on the play by b_i, its lever arm.

**Theorem 1.**
1. Without friction the part settles on the face of P where c . z is largest. The wall forces are F times the multipliers x of the linear program: x >= 0, A^T x = c, g . x least.
2. Whether the part is held does not depend on F. To first order it does not change either when all gaps are made larger by one factor.
3. If the drags have no lever arm together (sum of x_i b_i = 0), the part can slide exactly when mu (x_1 + ... + x_m) <= p. The critical friction of sliding is p / (x_1 + ... + x_m).
4. If all gaps equal g, this is g p / C, where C is the largest value of c . z on P. C is how far the push point creeps forward while the part settles and does not travel.
5. Let m be the least friction at which the contacts of some corner of P can hold the push. Below m the part cannot rest anywhere in its play, whatever happened before.

*Proof.* (1) The settled position has the least potential -F c . z on P. Duality of linear programs gives x, and a wall that is not touched has x_i = 0. (2) The forces that the contacts can give, drag included, form a cone. It contains a vector exactly when it contains every positive multiple of it. The cone does not contain the gaps, and scaling g scales the cost of every x alike. (3) The side balance is A^T x + mu (sum of x_i b_i) = c and the second term is zero. What is left along the travel is F (p - mu sum x_i). (4) By duality g (sum of x_i) = C. (5) The contacts touched at z are all touched at some corner of the face that z lies on. More contacts give a larger cone. So a push held at z is held at that corner. ∎

With lever arms, the pressed set S solves (A_S + mu B_S)^T x = c and mu (sum of x_i) = p, a polynomial equation in mu of degree at most the size of S.

**The wobble test.** Part 4 can be tried by hand. Hold the middle of a part so that it cannot travel and push at the handle. If the handle creeps forward by C, the critical friction is g / C. For 0.6 the creep may be at most 1.6 gaps.

## 2. The drawer

A part of length L along its track and width W lies in a channel with gap g on each side. The finger pushes along the track. Its line passes the centre of the tilted part at distance x. A finger that touches the part e beside its middle line and s ahead of its centre has x = e cos(t) - s sin(t), with t = asin((W + 2g) / D) - asin(W / D) and D^2 = L^2 + W^2.

**Theorem 2.** Let L' = sqrt(L^2 - 4 g (W + g)). If the root is not positive, the part can turn right round and the theorem does not apply.
- No sliding is possible when mu > L' / (2x).
- The part can be held, in some position, exactly when mu >= L' / (2x) or mu > L' / (W + 2g).
- As g goes to 0 the first number goes to **L / (2e)**. To first order it is (L / 2e) (1 - 2gW / L^2 + 2gs / (Le)).

*Proof.* At the full tilt two opposite corners touch the two walls. They are D apart, and W + 2g apart across the channel. Along the channel they are sqrt(D^2 - (W + 2g)^2) = L' apart. The push has no side part, so both walls press with the same N. The centre of the part is midway between the corners, so equal drags have no moment about it. Hence F x = N L', and the drag 2 mu N = 2 mu F x / L' exceeds F exactly when mu > L' / (2x). Now let the drags differ, F/2 + k on the wall away from the finger and F/2 - k on the other. Then N L' = F x + k (W + 2g). The larger drag needs mu >= (F/2 + k) L' / (F x + k (W + 2g)). This moves steadily from L' / (2x) at k = 0 towards L' / (W + 2g) as k grows. A part that touches one wall only has no side balance. At the opposite tilt N L' = k (W + 2g) - F x, which needs mu > L' / (W + 2g). ∎

- **Safe strip.** Every push line within L / (2 mu) of the middle of the guide moves the part. That is one guide length at 0.5 and 0.83 at 0.6.
- **Jam and wedge.** Lift the finger and N = F x / L' goes to zero, so a jam lets go. Above L' / (W + 2g) the line between the two corners lies in both friction cones. The corners can then squeeze each other with no push. That is a wedge, and it can stay.
- **Feel.** Against a load Q the push is Q / (1 - mu / critical). At L = 2e and mu = 0.5 it is twice the load.
- **Gap.** With L = 30, W = 20 and g = 0.5 the correction is 2.3 %. A larger gap does not cure a jam. It makes it slightly worse, unless the finger is more than W e / L ahead of the centre.
- **Simulation.** A dynamic model of drawers 16 to 60 mm long locked at 0.92 to 1.00 times L / (2e). The low values were short, wide blocks.
- **Angled push.** Let the push have side part q per unit along the track, towards the wall on the finger's side, and moment M about the centre. For small gaps the critical friction is L / (M + sqrt(M^2 - W q L)).

## 3. A captive foot and a high handle

A foot of length L and thickness t runs in a slot. The handle is h above the middle of the foot.

**Theorem 3.** Without weight this is Theorem 2 turned on its side, and the critical friction is L / (2h). With weight G acting c ahead of the middle, the part slides exactly when mu < L / (2h) and F exceeds both mu G and G (mu t / 2 + c) / (L / (2 mu) - h).

*Proof.* Floor and roof press with N1 - N2 = G. Moments about the middle of the foot give F h + mu G t / 2 + G c = (N1 + N2) L / 2, and F = mu (N1 + N2). Solve for F. If N2 would be negative the foot lies flat and F = mu G. ∎

**Offsets add.** Push a box-shaped foot both e to the side and h above. If the pressure sits in the middle of each edge, two separate pairs of contacts carry e and h, and the critical friction is L / (2 (e + h)). If it sits at the far ends, as with a lip on the first layer, each pair loads the other. With full drag at every contact the critical friction is then L / (e + h + sqrt((e + h)^2 + W t + 2 (W h + t e))). In a round bore the offsets combine as sqrt(e^2 + h^2).

## 4. Ramp and follower

A ramp at angle a to its travel lifts a follower that runs in its own guide across the travel. The friction angles are phi1 on the face, phi2 in the follower's guide and phi3 in the ramp's guide.

**Theorem 4.**
- Pushing the ramp lifts the follower exactly when **a + phi1 + phi2 < 90 degrees**. Against a load Q the push is Q sin(a + phi1 + phi3) cos(phi2) / (cos(phi3) cos(a + phi1 + phi2)).
- Pressing the follower drives the ramp back exactly when a > phi1 + phi3.
- With one mu everywhere, a ramp works both ways exactly when 2 phi < a < 90 degrees - 2 phi. Such a ramp exists only for **mu < sqrt(2) - 1 = 0.414**.

*Proof.* The face pushes the follower with a force R that leans from the lift direction by an angle v, where v is between a - phi1 and a + phi1. The guide takes R sin(v) and drags with at most R sin(v) tan(phi2). A rising follower has v = a + phi1. The lift left over is R cos(v + phi2) / cos(phi2), which is positive exactly when v + phi2 < 90 degrees. Otherwise take v as the smaller of a + phi1 and 90 degrees: the guide alone can hold the follower for every R, so every push is held. For the way back, the ramp feels R sin(v) along its travel and at most R cos(v) tan(phi3) of drag. It is held exactly when some allowed v is at most phi3, that is when a - phi1 <= phi3. The force follows from the same two balances. For the last part, 2 phi < 90 - 2 phi means phi < 22.5 degrees. ∎

**The tip below its guide.** The follower is w wide, its guide is l long and ends d above the tip. The tip touches the ramp at distance x from the follower's middle, towards the wall that it is pressed to. So x is negative when the ramp comes in under the near side.

**Theorem 4b.** Let mu be the friction in the guide, with mu w < l. To first order in the gap, Theorem 4 (forwards) holds with tan(phi2) replaced by **mu K**, where K is the larger of 1 and (l + 2d - mu w) / (l - 2 mu x).

*Proof.* Let H be the side push on the tip. First let the follower lean. The near end of the guide presses with N1 on the one wall, the far end with N2 on the other, and N1 - N2 = H. Let the drags be T1 and T2. Moments about the tip give d N1 - (d + l) N2 = (w/2 - x) T1 - (w/2 + x) T2, so l N2 = d H - (w/2 - x) T1 + (w/2 + x) T2. We want the largest T1 + T2 with T1 <= mu N1 and T2 <= mu N2. Raising T2 raises both forces, so T2 = mu N2. Then N2 = (d H - (w/2 - x) T1) / (l - mu (w/2 + x)). One more unit of T1 costs mu (w/2 - x) / (l - mu (w/2 + x)) of T2, which is less than one unit because mu w < l. So full drag at both ends is the worst case, and with T1 + T2 = mu S the same equation gives S / H = (l + 2d - mu w) / (l - 2 mu x). If this is below 1, N2 would be negative. The follower then lies flat on one wall and S = H. So the guide drags with at most mu K H, and every smaller drag down to zero also occurs, by making both drags smaller together. That is all the proof of Theorem 4 uses of the guide. ∎

With a thin follower K = 1 + 2d / l. A long overhang can lock at every ramp angle. A dynamic simulation with w = 10, l = 20 and a round tip of radius 1 mm gives these, where d counts to the point of contact:

| Ramp | d | x | Simulated | Theorem 4b |
|---|---|---|---|---|
| 45 | 6.7 | -4.7 | 0.36 | 0.36 |
| 45 | 12.7 | -4.7 | 0.28 | 0.29 |
| 35 | 6.8 | -4.6 | 0.47 | 0.48 |

**Table for a tip right under its guide.** With equal friction the critical friction is tan((90 - a) / 2) forwards and tan(a / 2) backwards:

| Ramp angle | 20 | 25 | 28 | 30 | 35 | 45 |
|---|---|---|---|---|---|---|
| Forwards | 0.70 | 0.64 | 0.60 | 0.58 | 0.52 | 0.41 |
| Backwards | 0.18 | 0.22 | 0.25 | 0.27 | 0.32 | 0.41 |

## 5. A row pushed round a bend

**Theorem 5.** At a corner that turns by d the push grows by the factor cos(d/2 - phi) / cos(d/2 + phi). The row locks when d/2 + phi >= 90 degrees. Equal corners with total turn b multiply the push by at least exp(mu b), and by exactly that in the limit of many small corners.

*Proof.* The push from behind, the push from ahead and the wall force balance in a triangle, and the sine rule gives the factor. With y = mu tan(d/2) it equals (1 + y) / (1 - y). Its logarithm is at least 2y, and 2y >= mu d. ∎

**Theorem 6.** Let many small parts fill a closed round track and push each other along it. They drag with f per radian of their own. If slack is left even when all parts lie against the inner wall, a finger on one part always moves the ring, with a push of at most (f / mu) (exp(2 pi mu) - 1). Without slack every push can be held, for every mu > 0.

*Proof.* Squeezed parts lie on the outer wall. With slack some joint is open and its squeeze is zero. From there the squeeze grows by at most mu T + f per radian, once round at most. Without slack a squeeze F / (exp(2 pi mu) - 1) behind the finger, growing by exp(2 pi mu) round the ring, balances F. ∎

## 6. One finger on a rotor

**Theorem 7.** A rotor turns in a bearing of radius r. One finger pushes along a line at distance R from the axis. The rotor is held exactly when R <= r sin(phi). The critical friction is R / sqrt(r^2 - R^2) for R < r, and there is no jam for R >= r.

*Proof.* The bearing touches at one place. Its force must lie on the push line, which meets the radius at an angle v with r sin(v) = R. It is inside the friction cone exactly when v <= phi. ∎

A ring that bears on its outside must be pushed farther out than 0.52 r at mu = 0.6. Two fingers that push in opposite directions load no bearing and cannot jam it.

## 7. Tipping

**Theorem 8.** A block of base b and height H, with its weight in the middle, slides at tilt atan(mu) if mu < b / H and topples at atan(b / H) otherwise. A captive part, with its weight h above the middle of a foot L by t, slides at the tilt whose tangent is the larger of mu and mu^2 t / (L - 2 mu h). If L <= 2 mu h it never slides.

*Proof.* The weight line leaves the friction cone or the base, whichever comes first. For the captive part put F = G sin and weight G cos into Theorem 3. ∎

## 8. The graph of moves

**Setting.** The ideal puzzle is a finite graph. Its points are positions and its arrows are moves. Each arrow u -> v is one part, or one group of parts moving as one, sliding along one path. The puzzle offers certain grips: who pushes what, along which line. A **plan** for an arrow cuts its path into finitely many stretches and names one grip for each.

Each grip at each place has two numbers from sections 1 to 7.

- **Safe number:** below it the part is held in no position of its play.
- **Sure number:** above it the part is held in every position that the push settles it in, so it never passes. It is at least the safe number. For a drawer the two are L' / max(2x, W + 2g) and L' / (2x). They agree when the finger is outside the width of the part.

Let c(m) be the best plan's least safe number along the path, and C(m) the same with sure numbers. Let G(mu) be the printed puzzle's graph, with friction mu at every contact. We assume slow pushes: a part that cannot rest under a forward push goes forward.

**Theorem 9 (which moves vanish).**
1. If mu < c(m) for every move, the printed puzzle has exactly the graph of the ideal one. Solutions and their lengths are the same.
2. In general every move with c(m) > mu is there, every move with C(m) < mu is gone, and no arrow is new. Between the two numbers the result depends on how the part was squeezed before.
3. Let c = C. As mu grows, arrows only vanish, each at its own number c(m). No shortest solution gets shorter. The goal can be reached exactly when mu is below the **widest route number**, the largest over all routes of the least c on the route.

*Proof.* Friction adds forces and no positions. So every move of the print is a motion of the ideal puzzle, and no arrow is new. By Theorem 1 whether a part is held depends on the place, the grip and mu, and not on how hard one pushes. If c(m) > mu, some plan holds the part nowhere, so it passes. If C(m) < mu, every plan has a place where the part stays. This gives 1 and 2. For 3, the arrows that remain at a larger mu are among those at a smaller one, and a route remains exactly when mu is below its least c. ∎

**Theorem 10 (when a reversible puzzle becomes one-way).** Let every ideal move u -> v have its move back v -> u, and let c = C. Let R be the positions that the player can reach in G(mu). Call the print *returnable* if he can go back to the start from everywhere in R.
1. The print is returnable exactly when every arrow of G(mu) inside R lies on a closed loop of arrows of G(mu).
2. If c is the same for both directions of every move, the print is returnable for every mu. Friction then only cuts the puzzle into separate reversible pieces.
3. Let u - v be the only link between two parts of the graph, with u on the side of the start and within reach. The print has a one-way door there exactly when **c(v -> u) <= mu < c(u -> v)**. If the ideal graph is a tree, the print is returnable exactly when no link within reach does this.

*Proof.* (1) Suppose every arrow lies on a loop. The rest of the loop leads from its end to its beginning, so a route from the start can be undone arrow by arrow. Conversely let u -> v lie in R. From v the player can go back to the start, and from there to u, which closes a loop. (2) Each arrow and its reverse have the same c, so both remain or both vanish. An arrow and its reverse form a loop. Use 1. (3) A way back from v to u must use the only link, so it exists exactly when v -> u remains. In a tree every link is the only one between its two sides. Use 1. ∎

**What this means for a design.**

- *A trap is a window, not a limit.* Below the smaller number of a link both directions work. Above the larger one both are gone, and the player cannot get caught. Only between them does the door close behind him. So a smoother plastic can turn a safe print into a trap.
- *Sliders are nearly even.* Pushing a drawer out and back along the same line has the same L / (2e), up to the small gap term of Theorem 2. By part 2 a jam in such a puzzle blocks moves but builds no trap. A handle that is high for one direction and low for the other opens a window.
- *Ramps are uneven.* With equal friction and a tip right under its guide, the window of a ramp is **tan(a / 2) <= mu < tan((90 - a) / 2)**. It is open for every a below 45 degrees. At mu = 0.5 this is every ramp that works at all, that is a < 36.9 degrees. At a = 28 it reaches from 0.25 to 0.60, so the same print can be reversible with wax and one-way without.
- *The way back needs its own grip.* The window counts only if the ramp is sent back by pressing the follower. If the player can pull the ramp itself and the follower is then free, that grip gives the arrow back a large c. Give every ramp such a grip, or hide the follower on purpose.
- *One long path is the worst case.* In puzzles of the Chinese rings kind every move is the only link, so every uneven move in reach is a door.

**Stops half way.** If mu lies between the values of c along one path, the part can stop in the middle. Then cut the ideal move at the places where c crosses mu and count those places as positions. Theorems 9 and 10 hold for this finer graph, so they also say when such a stop is a trap. A jam by itself lets go with the finger (section 2).

**A use.** Rigid parts without friction can undo every motion, and [machines of two-position pieces](../../index/theorems.md) (`universal_puzzle_lean`) show exactly the puzzles whose moves can be undone. A one-way move needs something else. `falling_latch` uses weight. A ramp inside its window is another candidate. It depends on a friction value that changes with wax, heat and wear, so we do not recommend it for a stop that must hold. None has been built.

## 9. The graph as a function of friction: Latchkey

By Theorem 9 the printed graph is a staircase in mu. It changes only at the critical values of the moves. This is the whole staircase for one real puzzle.

[Latchkey](../../lab/engine/latchkey/README.md) is a key in a winding slot. The plate here is level 0, seed 0 of its first design, with 114 positions, 680 moves (the lift out counted) and a shortest solution of 8. One finger pushes the middle of the ring. A rigid-body simulation of that design gave the critical friction of each slide. A "way" is the side that leads, and "across" is beside a wall:

| Way the key slides | Pushed in | Pulled out |
|---|---|---|
| arms first | 0.33 | 0.27 |
| heel first | 0.31 | 0.36 |
| across the arms | 0.15 | 0.15 |

Arms first one way is heel first on the way back. So the two directions of a slide differ, and there are two windows: 0.31 to 0.33 pushed in, and **0.27 to 0.36** pulled out. Quarter turns, pushing in and pulling out were not simulated. They are taken to work always, so the table is the best case.

| Friction | Moves left | Shortest solution | Positions in reach | No way back to the start | No way to win |
|---|---|---|---|---|---|
| below 0.15 | 680 | 8 | 114 | 0 | 0 |
| 0.15 to 0.27 | 498 | 12 | 114 | 0 | 0 |
| 0.27 to 0.31 | 445 | 12 | 114 | 0 | 0 |
| 0.31 to 0.33 | 390 | 14 | 114 | 1 | 1 |
| 0.33 to 0.36 | 335 | 16 | 111 | **95** | 11 |
| 0.36 and up | 282 | none | 8 | 0 | 8 |

- **Solutions.** The shortest solution doubles before it disappears. The widest route number is 0.36. Dry PLA at 0.5 is above it, so this print cannot be solved with one finger.
- **Reversibility.** Nothing breaks at 0.15, because both directions of a slide across the arms vanish together (Theorem 10, part 2). At 0.27 one direction of a pair is gone, but every such slide still has a way round. Between 0.33 and 0.36 both windows have done their work. The ideal puzzle has no one-way move, and here 95 of 111 positions cannot return to the start. In 11 of them the puzzle is lost.
- **The trap closes again.** From 0.36 on both directions are gone and every position in reach can return. A trap is a window.
- **A better key moves the whole staircase.** The simulated version with a low ring and a skirt of radius 18 has the numbers 1.2, 0.51 / 1.2, 0.65 / 0.62, 0.42 in the order of the first table. The same plate then keeps its 8-move solution up to 0.62 and can be solved up to 1.2, and nobody gets caught at any friction. At 0.5 it has lost 100 of 680 moves without harm.
- **The plate matters too.** With that better key, the level 3 plate of seed 0 has 32 moves without friction, 36 from 0.42 and 39 from 0.51. From 0.51 on, 5 of its 185 positions cannot win, and from 0.62 on it has no solution.

The key has since been drawn again, so these numbers belong to the first design and to this push. The numbers for the new key are in its own notes.

**Key Bunch for contrast.** Its [hand calculations](../../lab/engine/keybunch/README.md) give 0.61 or more for every move when the ring is held by both ears and the keys are pushed near the middle of their bows. Theorem 9, part 1 then gives the ideal graph at 0.5 and at 0.6. Pushing the ring on one side has 0.15 to 0.18, and that grip is lost in any dry print. This is why the grip belongs in the rules.

## Limits

- Theorem 6 is for the smooth limit. With n parts each corner multiplies as in Theorem 5, and the ring locks when 180 / n + phi >= 90 degrees.
- Friction here follows one number mu for every contact. Real values vary with load, speed, time and heat. See the measured values below.
- Section 9 takes simulated values as exact. They carry an error of a few hundredths, so the narrow steps (0.31 to 0.33) may not be real, and no print has been tried.
- Theorems 9 and 10 judge each move alone, from rest. What one finger feels when several parts are free is in section 5 for rows only. A player who never uses a listed grip is not covered.
- "No arrow is new" is for puzzles moved by hand. In a tilting puzzle friction also adds resting places on every slope flatter than phi.
- Bending, warped plates, sticking layers and parts squeezed by two faces are left out. So are several loose parts that jam each other, except in a row. [Friction can even compute](../../index/known.md) (`friction_machines`), so no short rule can cover every cluster of parts.
- The second box formula in section 3 is proved for full drag at every contact. That unequal drags do no worse was only checked by computer, on random boxes with e >= W/2 and h >= t/2.
- A player feels a jam and changes the push. These results are for one fixed push line.

## Measured friction

For dry printed PLA on printed PLA use **0.5**, with **0.6** as the worst case, and **0.25** with candle wax. These are design values, not measurements. A part that is worn in counts as dry.

| Pair | Value | Source |
|---|---|---|
| Printed PLA parts on printed parts, flat faces, three line directions | static 0.12 to 0.38 | [Santana and others 2020](https://api.crossref.org/works/10.1177/1464420720978997), abstract only. It does not say outright that both parts were PLA |
| Printed PLA on printed PLA | values only in figures. Three hours at 75 C raised them by 147 and 199 percent in two settings | [Portoaca and others 2023](https://atna-mam.utcluj.ro/index.php/Acta/article/download/2329/1791) |
| PLA on steel | static 0.47 to 0.62, kinetic 0.54 to 0.76 | [Materials Science-Poland 2025](https://reference-global.com/article/10.2478/msp-2025-0039?tab=article) |
| PLA on steel | kinetic 0.41 to 0.44, one print 0.11 | [PMC12349581](https://pmc.ncbi.nlm.nih.gov/articles/PMC12349581/) |
| PLA on steel | 0.1 at the start, 0.5 after 45 minutes | [Tribology in Industry](https://tribology.rs/journals/aips/1899.pdf) |
| PLA with bronze on steel | kinetic 0.52 to 0.6, flat prints lowest | [s00170-020-05391-x](https://link.springer.com/article/10.1007/s00170-020-05391-x) |
| PLA on wood and on acrylic, light load | kinetic 0.32 to 0.39 and 0.28 to 0.35 | [Bories Otondo and others 2024](https://rtyc.utn.edu.ar/index.php/ajea/article/download/1851/1685/8895) |
| ABS on ABS, dry and with paraffin wax | kinetic 0.35 and 0.14 | [Malik and others 2017](https://www.colorado.edu/lab/barthelat/media/126) |

- 0.5 lies above the only direct values that we could read. 0.6 is close to the largest static value on any partner. Fast sliding on steel went higher, so 0.6 is no ceiling.
- 0.25 is the worst case divided by the gain that wax gave on ABS. Waxed PLA on PLA was not found.
- Two printed walls with layer lines that slide on each other were not found either. Nor was any value after damp storage.
- Friction hardly depends on print direction, and wear is least across the layers ([Mahmood and others 2023](https://www.jstage.jst.go.jp/article/trol/18/6/18_302/_article), abstract). Faces whose lines cross stick less than faces with matching lines (Santana).
- PLA softens near 58 C. After 1344 hours at 50 C and 70 percent humidity printed strips were up to 3.1 percent narrower ([ageing study](https://mdpi.com/1982154)). That can close a gap.

## What is known and what is ours

Textbook or trade knowledge: L / (2e) without a gap, and that the size of the push does not matter ([PBC Linear, the 2 to 1 ratio](https://media.pbclinear.com/pdfs/pbc-linear-white-papers/white-paper-demystifying-the-2-1-ratio-and-stick-slip-phenomenon.pdf)). The wedge number, credited to Whitney in [a study of pegs and holes](https://pmc.ncbi.nlm.nih.gov/articles/PMC10465190/). A wedge that holds itself when 2 phi > a ([NPTEL, lesson 16](https://archive.nptel.ac.in/content/storage2/courses/112105164/lec16.pdf)). Belts, bearings and slipping against tipping ([Mechanics Map, chapter 6](https://eng.libretexts.org/Bookshelves/Mechanical_Engineering/Mechanics_Map_(Moore_et_al.)/06%3A_Friction_and_Friction_Applications)).

Graph theory: that a directed graph with a way back from everywhere is one whose arrows all lie on loops, and the widest route, are standard.

Already in this repository: [the crossed-bar study](../universal/crossbar_tolerance.md#friction) proves the lock condition L < mu max(2e, W) for two corners without a gap. Theorem 2 adds the gap.

Written here, and not found elsewhere in a short search: the creep formula and wobble test, the exact gap correction, the worst box formula, the slack rule for closed rings, and the use of the two graph facts for puzzles in Theorems 9 and 10, with the friction window of a ramp. The steps are short and no priority is claimed. Theorem 4b for a thin follower is standard in cam design, as far as we remember. We did not find a source to cite, and the term for a wide one is our own working. The bound 0.414 follows at once from two textbook conditions and is probably known.

Related entries in [known.md](../../index/known.md): `two_corner_friction`, `friction_machines`, `kinematic_tolerance`, `tolerance_topology`, `toleranced_assembly` and `printed_fits`. The three on tolerance keep positions under small gaps. Theorem 9 is the matching statement for forces.
