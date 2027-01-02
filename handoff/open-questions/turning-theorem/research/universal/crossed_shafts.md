# Parts that only turn play every puzzle

**Every finite puzzle whose moves can be reversed is a box in which nothing slides and nothing is loose. Every part is a straight shaft with a few flat fans on it, and it only turns in its own fixed bearings. There is one shaft for every switch of the puzzle and one for every rule. Solutions of the box and of the puzzle have the same lengths, also when many shafts turn at the same time.**

The puzzle is first written as switches with short rules. [UniversalPuzzle.lean](../../proofs/UniversalPuzzle.lean) does this for every finite puzzle whose moves can be reversed. This note turns the list of rules into shafts. [crossed_shafts.py](../../lab/crossed_shafts.py) prints the parts in millimeters, solves the finished box and states how exact the parts must be. [CrossedShafts.lean](../../proofs/CrossedShafts.lean) checks the motion, see [below](#what-lean-checks).

## The puzzle

There are finitely many switches. Switch i has q places around a circle, with q at least 2, and a move takes one switch to a neighboring place. With q = 2 this is an ordinary switch. A **wish** names a switch and a set of places. It is met when the switch is in one of them. A **rule** is a list of one to three wishes about different switches, and it asks that at least one of them is met. A setting of all switches is legal when it satisfies every rule. A **play** is a walk from one legal setting to another by moves with legal settings in between.

Two wishes about the same switch can be joined into one. If a joined wish allows every place, the rule always holds and gets no shaft.

A **reading** shows a picture for each setting. The player of the puzzle sees only the picture, and the length of a solution is the number of times that the picture changes.

## The box

| Part | Place |
| --- | --- |
| Switch shaft i | along x, at y = i L, z = 0 |
| Rule shaft r | along y, at x = r L, z = h |
| Fan of switch shaft i for rule r | sector of a disc around the shaft, in the slab of thickness w about the plane x = r L |
| Fan of rule shaft r for switch i | sector of a disc around the shaft, in the slab of thickness w about the plane y = i L |

There are fans at the crossing of i and r only when rule r names switch i. All fans have radius l and all shafts have radius a. The sizes satisfy

$$ h\le 2l,\qquad l+a<h,\qquad L>2l,\qquad w\le 2l . $$

The middle planes of the two fans at a crossing meet in one vertical line, the **crossing line**. Say that a fan **stands on the line** when it points straight at the other shaft, so a fan of a lower shaft points up and a fan of an upper shaft points down.

**Switch shaft.** Turned by 360 v / q degrees it stands at place v. It **shows** place v when it is at most σ degrees away from there. Here 180 / q < σ, so two neighboring places overlap in a border where both are shown. For a wish with the allowed set A, the fan stands on the line exactly when the shaft shows a place outside A.

**Rule shaft.** Turned by 120 k degrees it points at wish k, for k = 0, 1, 2. It shows wish k when it is at most β degrees away from there, and 60 ≤ β. So it always shows one or two wishes. A rule with one or two wishes repeats them. The fan at the crossing with switch i stands on the line exactly when the shaft shows a wish about i.

With two places and an ordinary wish the switch fan covers a sector of 2σ and leaves 360 - 2σ free. A rule fan covers 2β.

**Thickness.** Put

$$ \delta=\arctan\frac{w}{2(h-l)} . $$

The box needs σ + δ < 360 / q and β + δ < 120. For h = 20, l = 12, w = 2 this is δ = 7.2°. The program uses β = 85° and, for two places, σ = 130°.

## Only the two fans of one crossing can meet

- *Two fans of one layer.* They lie in the same slab only when they belong to neighboring shafts, and then their discs are L - 2l apart. Fans in different slabs of the same shaft belong to one part.
- *A fan and a shaft of its own layer.* They are at least L - l - a apart, and a < h - l ≤ l.
- *A fan and a shaft of the other layer.* The fan of shaft i stays below z = l, and every upper shaft is above h - a > l. The same holds upside down.
- *Two shafts.* Their axes are h > 2a apart.
- *The fan of i for r and the fan of r' for i', with r' different from r.* In x the first stays within w/2 of r L and the second within l of r' L. These ranges are disjoint because L > 2l ≥ l + w/2. If i' is different from i, use y in the same way.

So all contacts are between fan i for r and fan r for i. Two slabs at right angles meet in the **column** |x - r L| ≤ w/2, |y - i L| ≤ w/2. ∎

## The contact of two thick fans

**Lemma 1.** If both fans of a crossing stand on the line, they overlap. If they meet, both are less than δ away from an angle at which they stand on the line.

**Proof.** Inside the column the lower part (fan and shaft) does not depend on x, and the upper part does not depend on y. So the two parts have a common point in the column exactly when they have a common *height* there. The lower part inside the column, seen along x, is a union of a sector and a disc, cut to the strip |y - i L| ≤ w/2. It is star-shaped around the axis. So its heights form an interval from some value below 0 up to a greatest height t. In the same way the heights of the upper part run from h - t' up to some value above h. Hence

> the two parts meet exactly when t + t' ≥ h.

If the lower fan stands on the line, then t = l. Let g > 0 be the angle from the line to the nearest edge of the fan. A point of the fan at distance ρ from the axis and angle α ≥ g from the line lies in the strip only if ρ sin α ≤ w/2, so for g < 90° its height ρ cos α is at most (w/2) cot α ≤ (w/2) cot g. For g ≥ 90° no point of the fan is above the axis. Together with the shaft this gives

$$ t=\max\Big(a,\ \cos g\,\min\big(l,\tfrac{w}{2\sin g}\big)\Big)\quad(0<g<90^\circ),\qquad t=a\quad(g\ge 90^\circ). $$

If both stand on the line, t + t' = 2l ≥ h. If one is δ or more away, its t is at most max(a, (w/2) cot δ) = max(a, h - l) = h - l. This value is reached only at g = δ, and there cos g · l > h - l may hold, so ask for g > δ to have t < h - l and t + t' < h. ∎

At g = δ exactly the fans can touch. We only use angles with g > δ. So the blocked set of a crossing lies between two products of arcs, and the larger one is δ wider on each side.

**Lemma 2.** t does not increase when g grows. ∎ The formula shows it, since both cos g and cot g fall.

## Every motion is a play

A pose gives the angles of all shafts. It **fits** when no two parts meet. A setting is **shown** by a pose when every switch shaft shows its place. There can be several, because a shaft on a border shows two places.

**Lemma 3.** Every setting shown by a pose that fits is legal.

**Proof.** Take a rule. Its shaft shows some wish k, about switch i. So its fan at the crossing with i stands on the line. By Lemma 1 the fan of switch shaft i does not. So shaft i shows no place outside the allowed set, and every setting shown by the pose meets wish k. ∎

An **observer** watches a continuous motion and keeps a record of the places. The record must be right: at every time it is a setting shown by the pose. So on a border the observer may write either of the two places. He changes one switch at a time. If two switches have to be changed at the same moment, he writes one after the other.

**Lemma 4.** Every continuous motion has an observer who changes the record finitely often. The record of every observer is a play.

**Proof.** At every time t choose for each switch shaft a place nearest to its angle. Since σ > 180 / q, this place is still shown a little before and after t. So near t one record can stand still. At t itself the old record and the chosen setting are both shown, and so is every mixture of them. The observer can rewrite one switch at a time. Time has no gaps, so finitely many of these stretches cover the motion. For the second claim, every record is legal by Lemma 3. If one switch is changed, the pose shows its old and its new place. They are less than 720 / q degrees apart, so they are neighbors. ∎

Shafts may turn at any speeds and all at the same time, back and forth, and stop anywhere. Lemma 4 covers all of it. It also says that a stop between two places is harmless.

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

**Proof.** First turn every rule shaft straight to the middle of a wish k that it shows. The fan for the switch of wish k stands on the line during the whole turn. It did so before, so by Lemma 2 nothing gets worse at that crossing. The middle of any other wish is 120° away from the middle of wish k. During the turn the distance to it grows or is at least 120°. So the other fans move away from the line or are clear of it by more than δ. Now turn every switch shaft i straight to xᵢ. For a place v outside an allowed set the same holds. Either the shaft shows such a place xᵢ itself, then the fan stood on the line from the start and nothing gets worse. Or xᵢ is allowed, and during the turn the distance to v grows or is at least 360 / q. All the time the shaft shows xᵢ. By Lemma 3 the wish to which each rule shaft points is met at x. ∎

**Theorem 1.** Take two poses that fit, a setting x shown by the first and a setting y shown by the second. There is a continuous motion from the first pose to the second with a record that starts with x, ends with y and changes the picture exactly k times if and only if the list of rules has a play from x to y that changes the picture exactly k times.

**Proof.** Lemma 4 gives one direction. For the other, go to rest at x (Lemma 8), follow the play (Lemma 7), turn the rule shafts to the wishes that Lemma 8 chooses for the second pose (Lemma 6), and run the motion of Lemma 8 for the second pose backwards. ∎

So no pose is a dead end, and the least number of changes in the box is the length of a shortest solution.

**Theorem 2.** A finite puzzle is such a box, with some reading of its switches, if and only if each of its moves can be reversed.

**Proof.** `machine_iff_undoable` of UniversalPuzzle.lean writes every finite puzzle whose moves can be reversed as two-place switches with rules of at most three wishes, so that solutions with k moves match plays with k changes of the picture. Theorem 1 puts it into shafts. Conversely every motion of turning parts can be run backwards. Then the record runs backwards too. ∎

The second half holds for every box whose parts only turn, whatever their shapes are.

**Size.** n switches and m rules take n + m shafts and at most 6 m fans. For a puzzle whose positions are pictures of n bits, with a circuit of g NAND gates that tells which pictures are joined, `small_machine` gives 4n + 3g + 4 switches and 10n + 7g + 3 rules. So 14n + 10g + 7 shafts are enough. The box has width and length proportional to these numbers and a fixed height.

## Putting it together

**From any pose that fits, all upper shafts can be lifted straight up, one by one or together, while nothing turns.** Lift an upper shaft by s. The heights of the upper part in the column now begin at h + s - t'. They met nothing before, so t < h - t' ≤ h + s - t', and they meet nothing now. In all other pairs of parts at least one pair of shadows on the floor is disjoint, or the lower part stays below l and the upper one above h - a. Lifting changes neither. ∎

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

*An allowed pair stays clear.* Let one fan be at least δ_p away from the line after its error e. Suppose the displaced parts have a common point. Then there are points P of the lower and Q of the upper undisplaced part with distance at most 2p. Say that the lower fan is the one that is away from the line. Since Q is in the upper part, its height is at least h - l and |y| ≤ w/2. So P has height z ≥ h - l - 2p and |y| ≤ w/2 + 2p. This height is above the lower shaft, so P is in the fan, and there z is less than |y| cot δ_p when the fan is more than δ_p away. But |y| cot δ_p ≤ h - l - 2p. This is a contradiction. Lemmas 5 to 7 only use this. Their motions start and end at rest. All other pairs of parts stay more than 2p apart by the remaining conditions. ∎

| Play p in mm | δ_p | Angle error e that is still allowed, two places | Four places |
| ---: | ---: | ---: | ---: |
| 0 | 7.2° | 25.0° | 17.6° |
| 0.1 | 8.8° | 24.4° | 16.0° |
| 0.25 | 11.4° | 23.5° | 13.4° |
| 0.5 | 16.0° | 19.0° | 8.8° |

These are the numbers for h = 20, l = 12, w = 2, a = 3, L = 28 in millimeters. A player does not have to hit a place exactly. What is left of e is also the room for stopping beside it.

Play this large is easy to keep with bearings at the walls only if the shafts are short or stiff. A long box needs further bearings. There is room for them between two neighboring crossings.
