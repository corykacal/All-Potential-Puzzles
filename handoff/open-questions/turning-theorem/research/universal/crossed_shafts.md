# Parts that only turn play every puzzle

**Every finite puzzle whose moves can be reversed is a box in which nothing slides and nothing is loose. Every part is a straight shaft with a few flat fans on it, and it only turns in its own fixed bearings. There is one shaft for every switch of the puzzle and one for every rule. Solutions of the box and of the puzzle have the same lengths, also when many shafts turn at the same time.**

Status: in Lean for every fan whose outline has four listed properties. That flat rigid sectors of a disc have them is a written proof, and so is the bound for loose bearings. Read a second time, see [the end](#second-reading). Nothing has been printed.

## Unfinished, and what is certain

| Part | Status |
| --- | --- |
| The motion: any number of shafts at once, stops anywhere, exact numbers of changes, every pose to every other | Lean |
| Only the two fans of one crossing can meet, and the upper layer can be lifted out | Lean, from the listed properties of a fan |
| A rigid sector of a disc has these properties (Lemmas 1 and 2) | written, and tried at random points by a program |
| Play in the bearings and wrong fan angles (Theorem 3) | the logic in Lean, the millimeters written |
| Small boxes play their rules, by a search through all classes of poses or a grid of poses | computed |
| Walls, collars, bending, friction | not treated |

The exact next step is to prove the fields of `Shapes` in CrossedShafts.lean for a sector that is turned as one rigid body. Lean itself does not ask for rigid parts, see [below](#what-lean-checks).

## The idea

The puzzle is first written as switches with short rules. [UniversalPuzzle.lean](../../proofs/UniversalPuzzle.lean) does this for every finite puzzle whose moves can be reversed. This note turns the list of rules into shafts. [crossed_shafts.py](../../lab/crossed_shafts.py) prints the parts in millimeters, solves the finished box and states how exact the parts must be. [CrossedShafts.lean](../../proofs/CrossedShafts.lean) checks the motion, see [below](#what-lean-checks).

## The puzzle

There are finitely many switches. Switch i has q places around a circle, with q at least 2, and a move takes one switch to a neighboring place. With q = 2 this is an ordinary switch. A **wish** names a switch and a set of places. It is met when the switch is in one of them. A **rule** is a list of one to three wishes about different switches, and it asks that at least one of them is met. A setting of all switches is legal when it satisfies every rule. A **play** is a walk from one legal setting to another by moves with legal settings in between.

Two wishes about the same switch can be joined into one. If a joined wish allows every place, the rule always holds and gets no shaft.

A **reading** gives a picture for each setting. The player of the puzzle sees only the picture, and the length of a solution is the number of times that the picture changes. The reading is a table that belongs to the box. No part of the box draws the picture.

## The box

| Part | Place |
| --- | --- |
| Switch shaft i | along x, at y = i L, z = 0 |
| Rule shaft r | along y, at x = r L, z = h |
| Fan of switch shaft i for rule r | sector of a disc around the shaft, in the slab of thickness w about the plane x = r L |
| Fan of rule shaft r for switch i | sector of a disc around the shaft, in the slab of thickness w about the plane y = i L |

The player turns every shaft by its end outside the wall, the rule shafts too. A rule shaft does not follow the switches by itself. If it stands at the wrong wish, a switch is stuck until the player turns the rule shaft.

There are fans at the crossing of i and r only when rule r names switch i. All fans have radius l and all shafts have radius a. The sizes satisfy

$$ h\le 2l,\qquad l+a<h,\qquad L>2l,\qquad w\le 2l . $$

The middle planes of the two fans at a crossing meet in one vertical line, the **crossing line**. Say that a fan **stands on the line** when it points straight at the other shaft, so a fan of a lower shaft points up and a fan of an upper shaft points down.

**Switch shaft.** Turned by 360 v / q degrees it stands at place v. It **shows** place v when it is at most σ degrees away from there. Here 180 / q < σ, so two neighboring places overlap in a border where both are shown. For a wish with the allowed set A, the fan stands on the line exactly when the shaft shows a place outside A.

**Rule shaft.** Turned by 120 k degrees it points at wish k, for k = 0, 1, 2. It shows wish k when it is at most β degrees away from there, and 60 ≤ β. So it always shows one or two wishes. A rule with one or two wishes repeats them. The fan at the crossing with switch i stands on the line exactly when the shaft shows a wish about i.

With two places and an ordinary wish the switch fan covers a sector of 2σ and leaves 360 - 2σ free. A rule fan covers 2β.

**Thickness.** Put

$$ \delta=\arctan\frac{w}{2(h-l)} . $$

The box needs σ + δ < 360 / q and β + δ < 120. For h = 20, l = 12, w = 2 this is δ = 7.13°. The program uses β = 85° and, for two places, σ = 130°.

## Only the two fans of one crossing can meet

- *Two fans of one layer.* They lie in the same slab only when they belong to neighboring shafts, and then their discs are L - 2l apart. Fans in different slabs of the same shaft belong to one part.
- *A fan and a shaft of its own layer.* They are at least L - l - a apart, and a < h - l ≤ l.
- *A fan and a shaft of the other layer.* The fan of shaft i stays below z = l, and every upper shaft is above h - a > l. The same holds upside down.
- *Two shafts.* Their axes are h > 2a apart.
- *The fan of i for r and the fan of r' for i', with r' different from r.* In x the first stays within w/2 of r L and the second within l of r' L. These ranges are disjoint because L > 2l ≥ l + w/2. If i' is different from i, use y in the same way.

So all contacts are between fan i for r and fan r for i. Two slabs at right angles meet in the **column** |x - r L| ≤ w/2, |y - i L| ≤ w/2. ∎

## The contact of two thick fans

Describe a point near a shaft by its coordinate u to the side and its coordinate v toward the other layer. A fan is a closed sector of radius l, or several of them, turned with the shaft. The point at distance ρ from the axis and at angle α from the crossing line lies in the fan when ρ ≤ l and the fan would stand on the line after turning back by α.

**The turning lemma.** Let a shaft show place v, so it is at most σ away from there, and let σ ≤ σ' < 360 / q. Turn it straight to place v. If on the way it comes within σ' of another place v', then it was within σ' of v' from the start.

**Proof.** Measure the angle along a line, so that the places go on after a whole turn, 360 / q apart. Let the shaft turn down to v. So it starts between v and v + σ and stays above v. If v' is below v, it is at least 360 / q below, and the shaft never comes within σ' of it. If v' is v or above, the shaft started at most σ above v, so at most σ' above v'. It started higher than the pose on the way, so it was not more than σ' below v'. Turning up is the same upside down. ∎

**Lemma 1.** If both fans of a crossing stand on the line, they overlap. If the two parts meet, both shafts are at most δ away from an angle at which their fan stands on the line.

**Proof.** Two fans on the line contain its points at the heights from h - l to l, and h - l ≤ l. Now let the parts meet. We know that the common point lies in both fans, in the column. So |u| ≤ w/2 for both shafts. The point is in the upper fan, so its height is at least h - l. Seen from the lower shaft it has v ≥ h - l, and its angle α from the line satisfies tan |α| = |u| / v ≤ w / (2(h - l)) = tan δ. If the shaft is turned back by α, its fan stands on the line. The same holds for the upper shaft. ∎

**Lemma 2.** If a shaft turns straight to a place that it shows, no contact begins at any of its crossings.

**Proof.** Let θ be the start and θ' an angle on the way. Let the parts meet at θ' in a point with coordinates u and v. By Lemma 1 it is in the fan at an angle α with |α| ≤ δ, so θ' is within σ + |α| of a place v' at which the fan stands on the line. By the turning lemma, with σ' = σ + |α|, θ is within σ + |α| of v' too. So at θ there is an angle α' with |α'| ≤ |α| at which the fan, turned back by α', stands on the line. Take the point at the same height v with side coordinate u' = v tan α'. It is no farther from the axis than the old point and |u'| ≤ |u| ≤ w/2. So it is in the fan at θ. In the column the other part does not depend on this coordinate. The two parts already met at θ. The same holds for rule shafts, with β and 120 degrees. ∎

**The exact contact.** In the column the lower part does not depend on x and the upper part does not depend on y. So the two parts meet exactly when they share a height. If the nearest edge of a fan is an angle g away from the line, the part rises above its axis by

$$ t=l\ \ (g=0),\qquad t=\max\Big(a,\ \cos g\,\min\big(l,\tfrac{w}{2\sin g}\big)\Big)\ \ (0<g<90^\circ),\qquad t=a\ \ (g\ge 90^\circ), $$

and the parts meet exactly when the two rises add up to at least h. The program uses this formula.

## Every motion is a play

A pose gives the angles of all shafts. It **fits** when no two parts meet. A setting is **shown** by a pose when every switch shaft shows its place. There can be several, because a shaft on a border shows two places.

**Lemma 3.** Every setting shown by a pose that fits is legal.

**Proof.** Take a rule. Its shaft shows some wish k, about switch i. So its fan at the crossing with i stands on the line. By Lemma 1 the fan of switch shaft i does not. So shaft i shows no place outside the allowed set, and every setting shown by the pose meets wish k. ∎

An **observer** watches a continuous motion and keeps a record of the places. The record must be right: at every time it is a setting shown by the pose. So on a border the observer may write either of the two places. He changes one switch at a time. If two switches have to be changed at the same moment, he writes one after the other.

**Lemma 4.** Every continuous motion has an observer who changes the record finitely often. The record of every observer is a play.

**Proof.** At every time t choose for each switch shaft a place nearest to its angle. Since σ > 180 / q, this place is still shown a little before and after t. So near t one record can stand still. At t itself the old record and the chosen setting are both shown, and so is every mixture of them. The observer can rewrite one switch at a time. Time has no gaps, so finitely many of these stretches cover the motion. For the second claim, every record is legal by Lemma 3. If one switch is changed, the pose shows its old and its new place. They are less than 720 / q degrees apart, so they are neighbors. ∎

Shafts may turn at any speeds and all at the same time, back and forth, and stop anywhere. Lemma 4 covers all of it. It also says that a stop between two places is harmless.

**What is counted.** The number of changes belongs to the record, not to the motion alone. One motion can have several right records. While a shaft rests in a border the observer may even write back and forth, and each time counts. So "exactly k changes" means that some motion has some record with k changes. Two things do not depend on the observer. No record of any motion has fewer changes than a shortest solution, because every record is a play. And a shaft that shakes inside a border, even without end, forces no change at all.

**Several shafts in a border at once.** Then every mixture of the places that they show is legal, by Lemma 3. A rule shaft in the border between two wishes has both fans on their lines, so both wishes are met by all places that are shown. It is stricter there, not looser.

## Every play is a motion

**Lemma 5.** If one move joins two legal settings, every rule has a wish that is met before and after.

**Proof.** Let switch i move. Take a wish that is met before. If it is not about i, it stays met. If it is about i, take a wish that is met after. If that one is not about i, it was met before. If it is about i, it is the same wish, because a rule names a switch only once. ∎

Call a pose **at rest** when every switch shaft stands exactly at a place, every rule shaft points exactly at a wish, and this wish is met. In a pose at rest the fan of every other wish is at least 120° - β > δ away from the line, and the switch fan for the chosen wish is at least 360 / q - σ > δ away. So the pose fits by Lemma 1.

**Lemma 6.** A rule shaft can turn from one met wish straight to another met wish while everything else is at rest.

**Proof.** Three arcs on a circle touch each other in all pairs. So there is a direct way of 120° from any wish to any other, and on it the third wish stays at least 120° away. Its fan stays clear. The switch fans of the two wishes are clear because the wishes are met. ∎

This step fails for a slider with three places in a row, because it has to pass the middle one.

**Lemma 7.** If one move joins two legal settings, the box at rest at the first setting can be turned to rest at the second, and the record changes once.

**Proof.** Use Lemma 6 to turn every rule shaft to a wish that is met before and after. Then turn switch shaft i straight to the new place. On the way it is never closer than 360 / q - σ > δ to showing a place other than the old and the new one. Every fan pair in which a rule fan is near the line belongs to a wish that is met. If it is about i, it allows both places, so its switch fan is clear all the way. ∎

**Lemma 8.** From every pose that fits and every setting x that it shows, the box can be turned to rest at x without a change of the record.

**Proof.** Turn every rule shaft straight to a wish that it shows, and then every switch shaft i straight to xᵢ, one after the other. By Lemma 2 no contact begins. Every shaft keeps showing the place to which it turns, so the record x stays right. By Lemma 3 the wish to which a rule shaft points is met at x. ∎

**Theorem 1.** Take two poses that fit, a setting x shown by the first and a setting y shown by the second. There is a continuous motion from the first pose to the second with a record that starts with x, ends with y and changes the picture exactly k times if and only if the list of rules has a play from x to y that changes the picture exactly k times.

**Proof.** Lemma 4 gives one direction. For the other, go to rest at x (Lemma 8), follow the play (Lemma 7), turn the rule shafts to the wishes that Lemma 8 chooses for the second pose (Lemma 6), and run the motion of Lemma 8 for the second pose backwards. ∎

So no pose is a dead end, and the least number of changes in the box is the length of a shortest solution.

**Theorem 2.** A finite puzzle is such a box, with some reading of its switches, if and only if each of its moves can be reversed.

**Proof.** `machine_iff_undoable` of UniversalPuzzle.lean writes every finite puzzle whose moves can be reversed as two-place switches with rules of at most three wishes, so that solutions with k moves match plays with k changes of the picture. Theorem 1 puts it into shafts. Conversely every motion of turning parts can be run backwards. Then the record runs backwards too. ∎

The second half holds for every box whose parts only turn, whatever their shapes are.

**Size.** n switches and m rules take n + m shafts and at most 6 m fans. For a puzzle whose positions are pictures of n bits, with a circuit of g NAND gates that tells which pictures are joined, `small_machine` gives 4n + 3g + 4 switches and 10n + 7g + 3 rules. So 14n + 10g + 7 shafts are enough. The box has width and length proportional to these numbers and a fixed height.

## Putting it together

**From any pose that fits, all upper shafts can be lifted straight up, one by one or together, while nothing turns.** Lift an upper shaft by s. In the column the upper part begins at the height h - t' and the lower part ends at t, with t < h - t'. After the lift the upper part begins even higher. So the two do not meet. All other pairs of parts either have disjoint shadows on the floor, or one of the two is a shaft. Then the lower one stays below l and the upper one above h - a, or the lower one stays below a and the upper one above h - l. Lifting changes none of this. ∎

So the box is filled from above. The lower shafts are laid into slots in the two walls at the ends of x. Then the upper shafts are laid into slots in the two walls at the ends of y, with every shaft turned to a pose at rest. The slots are open at the top. Fillers and a lid close them from above. The slots for the two layers are in different walls, so no slot is in the way of another shaft. Collars on both sides of a wall keep a shaft from moving lengthwise.

## How exact must the parts be?

Two errors are allowed at once.

- **Play p.** At every time every point of every part is at most p away from where it would be if its shaft sat exactly in its bearing. This covers loose bearings, a shaft that leans a little, lengthwise play and a fan that is out of place.
- **Angle error e.** Every edge of a fan may be off by e degrees on its shaft.

Put

$$ \delta_p=\arctan\frac{w/2+2p}{h-l-2p},\qquad \mu_p=\arcsin\frac{2p}{h}. $$

**Theorem 3.** Let 2p ≤ w, 2p ≤ 2l - h, l + a + 2p < h, L - 2l > 2p and

$$ \beta-\mu_p-e\ge 60,\quad \beta+\delta_p+e<120,\quad \sigma-\mu_p-e>\tfrac{180}{q},\quad \sigma+\delta_p+e<\tfrac{360}{q}. $$

Then between poses at rest the box still has a motion with k changes of the picture if and only if the rules have a play with k changes. The play in the bearings may change during the motion in any way.

**Proof.** *A forbidden pair still collides.* Call a place or wish surely shown if it is shown with β - μ - e in place of β, or σ - μ - e in place of σ. Let a rule shaft surely show a wish about i and let shaft i surely show a place outside its set. The point c on the crossing line at height h/2 is at distance h/2 from both axes. The ball of radius p about c lies in both fans before they are displaced. In thickness this needs p ≤ w/2. Along the radius it needs h/2 + p ≤ l. Both edges of each fan are at least μ away from the line as seen from the axis, so they are at least (h/2) sin μ = p away from c. A rigid displacement of at most p takes the ball to a ball of radius p whose center is at most p away from c. So both displaced fans contain c. Lemmas 3 and 4 only use this, and the two conditions with 60 and 180 / q keep every angle surely shown.

*An allowed pair stays clear.* Suppose the displaced parts have a common point. Then there are points P of the lower and Q of the upper undisplaced part with distance at most 2p. Q is in the upper fan, so its height is at least h - l, and it is at most w/2 to the side of the middle plane of that fan. So P has height v ≥ h - l - 2p > a and side coordinate |u| ≤ w/2 + 2p. It is in the lower fan at an angle α from the line with tan |α| ≤ tan δ_p. So the lower shaft is within δ_p + e of an angle at which its fan is meant to stand on the line. The same holds for the upper shaft. In Lemmas 6 and 7 one of the two shafts is farther away than this, by the conditions with 120 and 360 / q. Their motions start and end at rest. All other pairs of parts stay more than 2p apart by the remaining conditions. ∎

This is the situation of `shaking_iff_walk` in the Lean file. What fits may change with time, between the contact of the surely shown places and the contact of the wider arcs.

| Play p in mm | δ_p | Angle error e that is still allowed, two places | Four places |
| ---: | ---: | ---: | ---: |
| 0 | 7.1° | 25.0° | 17.6° |
| 0.1 | 8.7° | 24.4° | 16.0° |
| 0.25 | 11.3° | 23.5° | 13.4° |
| 0.5 | 15.9° | 19.0° | 8.8° |

These are the numbers for h = 20, l = 12, w = 2, a = 3, L = 28 in millimeters, with β = 85° and σ = 130° for two places and σ = 65.25° for four. Allowed errors are rounded down. Up to 0.25 mm the rule shaft covering its borders (β - μ - e ≥ 60) sets the limit for two places. At 0.5 mm it is the free side of the rule fan (β + δ + e < 120). For four places it is always the free side of the switch fan. A player does not have to hit a place exactly. What is left of e is also the room for stopping beside it.

With bearings only in the walls a long thin shaft bends. A long box needs further bearings, and there is room for them between two neighboring crossings. Bending, friction and prints have not been tested.

## More than two places

The theorem is stated for q places around a circle, so one shaft can be a dial with many marks. A fan then covers the angles that show a place outside the allowed set, and it leaves the border between two allowed places free. A move turns a dial to a neighboring mark. For the same sizes more places leave less room for errors: the gap from a place to the nearest forbidden place is 360 / q.

If a switch with many places should only go back and forth between its ends, add a rule that is broken at one further place.

## What a program checks

[crossed_shafts.py](../../lab/crossed_shafts.py) builds the box for a list of rules. Its test does the following.

- It compares the contact formula with the finished parts as solids, point by point, for 8,100 pairs of angles at one crossing.
- It checks that the contacts lie between the two products of arcs, on a grid of 3 degrees, for two, three and four places.
- It turns the whole box to random poses, also with the upper layer lifted, and finds no common point outside the columns.
- It cuts the circle of every shaft where a fan begins or stops to stand on the line and searches the whole box. The fewest changes of the record agree with the puzzle, from every legal start of the puzzles below and from up to two starts of 60 random lists of rules.
- It turns many shafts at once by random amounts, with the exact contact of thick fans. Every setting that is ever shown is legal.
- It puts all shafts of 12 random boxes with two switches and two rules on a grid of 15 degrees and walks through all poses that fit, from a random pose. Every pose that fits is reached with exactly the number of changes that the rules give, or not at all when the rules do not allow it.
- It displaces and tips the parts of one crossing by up to 0.25 mm and widens or narrows the fans by up to 23.5 degrees at each edge, at random. The contacts that the proof needs are still there, and no other appears.

| Puzzle | Switch shafts | Rule shafts | Result |
| --- | ---: | ---: | --- |
| Not all three on | 3 | 1 | 7 settings, all distances as in the rules |
| Not all on and not all off | 3 | 2 | a ring of 6 settings |
| One dial with four places | 1 | 0 | a ring of 4 settings |
| A switch that only turns when a dial is at place 2 | 2 | 1 | 5 settings |
| [Cam Bank](../puzzles/cam_bank.md) with its four sliders replaced by shafts | 4 | 4 | the shortest solution keeps its 6 moves |

The random tests are trials and not proofs.

`--parts` prints every shaft and fan in millimeters with the angles of its edges, the walls and the free distances. This list is enough to model the box. Nothing has been printed yet.

## What Lean checks

[CrossedShafts.lean](../../proofs/CrossedShafts.lean) is checked together with GridMotion.lean and UniversalPuzzle.lean.

| Statement here | In Lean |
| --- | --- |
| Only the two fans of one crossing can meet, as solids with thickness | `Shapes.fits_iff` |
| Lemma 3 and the second half of Lemma 4 | `shown_legal`, `watch_walk` |
| First half of Lemma 4 | `observer_exists` |
| Lemmas 5 to 8 | `shared_wish`, `rule_turns`, `switch_turn`, `settle` |
| Theorem 1, for any number of places | `motion_iff_walk`, and `solids_iff_walk` for solids |
| Theorem 2 | `shafts_iff_undoable`, and `real_shafts` with the widths in degrees from the program |
| Every box of turning parts is reversible | `undoable_of_turning` |
| Filling the box from above, for every height of the lift | `free_above`, `lifts` |
| The logic of Theorem 3 | `shaking_iff_walk` |

**Written only.** Lean does not know what a sector of a disc is, and it does not ask that a fan keeps its form while it turns. Its outlines are any sets of points, one for each angle, with the listed properties. The theorems hold for all of them, so also for rigid fans that have the properties. The instance `needles` in the file is not rigid: its needles appear and vanish. It only shows that the list of properties does not contradict itself. So without Lemmas 1 and 2 Lean would not give a box that can be made.

Lean uses four properties of the outline of a turned fan: a fan on the line covers it between the heights h - l and l, a fan that reaches into the column near the other fan is within the wider angle of the line, turning straight to a shown place brings no new height into the column, and a whole turn changes nothing. Lemmas 1 and 2 prove them for sectors. Filling the box from above uses a fifth: where a fan stands over the column, it also stands over it at every smaller height down to h - l. Sectors have it, because they hold with every point the whole stretch from the axis. The bound for play in the bearings in Theorem 3 is also written only.

## Not covered

- Hidden turns are free. Only changes of the picture are counted.
- How the picture is shown. For a puzzle from everyday life the box has switches and a table that says which position they stand for. It does not look like the puzzle.
- The box has idle loops. When all three wishes of a rule are met, its shaft can turn round and round. By [idle_loop.md](../bars/idle_loop.md) every machine has such loops if its parts have one coordinate each and meet in pairs, as soon as a rule forbids exactly one setting of three switches.
- How the space of all poses looks as a whole is not treated here. [crossbar_retract.md](crossbar_retract.md) shrinks such a space, with circles among its coordinates, onto the whole positions and the squares and cubes between them.
- Friction, force, bending and wear.

## Earlier work

- Vergis, Steiglitz and Dickinson, [The complexity of analog computation](https://www.cs.princeton.edu/~ken/MCS86.pdf) (1986), Section 7, describe a machine of turning shafts, gears and smooth cams for rules with three choices. Under an assumption about how such machines move, which they call the Downhill Principle, one shaft moves exactly when the rules can be satisfied. Which settings can be reached from which, and in how many moves, is not asked.
- Hopcroft, Joseph and Whitesides, [Movement problems for 2-dimensional linkages](https://epubs.siam.org/doi/abs/10.1137/0213038) (1984, read in summary), show that it is PSPACE-hard, so as hard as the hardest sliding puzzles, to tell whether a flat linkage of hinged bars can bring a joint to a given point. So hardness of moving parts that only turn about hinges is old. There the hinges move with the bars. Here every part has its own fixed axle and the result is about exact plays.
- The logic engine of Bhatt and Cosmadakis and of Eades and Whitesides, see [Tikhomirov](https://arxiv.org/abs/1710.05140), has rods on one axle with flags that can be flipped. It lies flat without collisions exactly when a list of rules with three choices has a solution. It asks whether a good setting exists, not how one gets from one to another.
- Merkle, Freitas, Hogg, Moore, Moses and Ryley, [Mechanical computing systems using only links and rotary joints](https://arxiv.org/abs/1801.03534) (2018), build logic from hinged links that move with the mechanism. There is no theorem about all puzzles.
- Gopalan, Kolaitis, Maneva and Papadimitriou, [The connectivity of Boolean satisfiability](https://arxiv.org/abs/cs/0609072) (2006), Definition 3.1, ask that hidden settings over one legal position are connected and that neighboring positions share one. Lemmas 5 and 6 are these two conditions for the places of a rule shaft.
- Old railway machines lock levers by turning parts that meet sliding bars, such as the gridirons of about 1874 and the twisted bars of the Great Western Railway, see [Tuttle](https://mysite.du.edu/~etuttle/rail/lock.htm).
- Interlocks for electric switches let turning shafts block each other through a third part. In [US 2568103](https://patents.google.com/patent/US2568103) the shafts may be at right angles and balls or a small sector in a block do the locking. In [US 2721236](https://patents.google.com/patent/US2721236A/en) sector-shaped cams on two parallel axes lock through a bar that slides. Both are rules for two shafts.
- In this library [Cam Bank](../puzzles/cam_bank.md) has the turning rule shaft with three places, over sliders as switches. [crossbar_retract.md](crossbar_retract.md) allows circles as coordinates. [PlatesOnRods.lean](../../proofs/PlatesOnRods.lean) is the theorem for loose parts that only slide. Its rods reach any choice from any other because they move in two directions.

No earlier result was found for boxes in which every part turns on its own fixed axle and which play every finite puzzle. The web searches were for universal boxes of turning parts, programmable camshafts and cam logic, state machines made of rotors, interlocks between crossed shafts, puzzles of turning discs and rods, and the hardness of moving pinned or turning parts. Two fans that block each other directly at a crossing are so simple that an older patent is likely. Only a few patents were read, and US 3637215, a puzzle of locking discs, and US 3233052, an interlock, could not be opened.

## Second reading

Every definition and main statement in Lean was read word by word, the file was run again, every lemma above was checked by hand, and the numbers were computed again.

| Claim | Verdict |
| --- | --- |
| Theorem 1, also with many shafts in borders at once and rule shafts between two wishes | right. A separate program with its own solid fans walked through all poses of 36 random boxes of four shafts on a grid of 7.5 degrees and found no exception |
| A rule names a switch twice, or a switch and its opposite | right. Lean leaves out a rule with both, and allows a repeated wish |
| "Exactly k changes" | right after repair. It was not said that k belongs to a record and that one motion has many records |
| Theorem 2 | right. In Lean it is a statement about every box with the listed fan properties, and the headline needs Lemmas 1 and 2. In Lean the statement is not empty and not always true: for "exactly one of two switches is on" it forbids every motion between the two settings |
| The instance of `Shapes` is a box | wrong as it could be read. It is not rigid. The text now says so |
| Four properties of a fan are used | right after repair. Lifting uses a fifth |
| Lifting by any amount in Lean | right after repair. It was only proved for whole numbers of units. `free_above` has every height |
| Fans hit no foreign fan or shaft | right, in Lean and by hand |
| Theorem 3 and its table | right after repair. 23.6 and 19.1 degrees were rounded up past the limit and are now 23.5 and 19.0 |
| Vergis, Steiglitz and Dickinson | right after repair. Their claim depends on an assumption |
| No earlier result found | fair after repair. Linkages, the logic engine and two switch interlocks are added |

Not checked: the walls and collars beyond the free distances in the list of parts, and the cited papers beyond the named sections or summaries.
