# A secret that loose parts cannot give away

**Status.** Theorem 1, Theorem 2(a), the record half of Theorem 2(b) and the sizes of the example for sliding parts: lean ([HiddenLoose.lean](../../proofs/HiddenLoose.lean)). The solid box of Theorem 2, the turning part of Theorem 3 and Propositions 4 to 7: written, no second reading. The example with play: computed ([hidden_loose.py](../../lab/hidden_loose.py)). No physical trial.

## 1. The question and the answer

The [closed box for hidden information](hidden_parts.md) needs ideal guides. Every hidden label then stops the player's handle at exactly the same line. If the parts are loose, the handle stops a little earlier or later, depending on how the hidden parts lie. Can the player read the label from that?

**In that drawing, yes. In a better drawing, no, and nothing has to be estimated.**

* Loosen the guides of the old box. Two labels that are stopped by two different hidden sliders can then be told apart by a small tilt of the plate (Proposition 4).
* A mirror symmetry of the box that swaps two labels does not help (Proposition 5). Nor does a player with coarse fingers (Proposition 6).
* What does help is one rule: **never move the secret, move the question.** Leave each hidden part in a closed room of its own. Let a visible part walk to the room that answers the next question. Until it enters that room it does not touch the hidden part, so its motion is literally the same for both answers. The play may have any size up to a stated bound, and all parts may turn.
* Every finite puzzle with a hidden state, commands that can be taken back and yes or no answers can be built this way (Theorem 2). The player can find out exactly what the rules tell.

The price is size. The box of Theorem 2 can need as many homes as there are rearrangements of the hidden states that the commands generate.

## 2. What the player feels

The **visible parts** are those the player sees or holds. Their position is v. The **hidden parts** have the position h. Positions include turns. The secret s decides which pairs (v,h) are **legal**, that is, no two solids overlap. Touching is allowed.

A **push** is a motion of the visible parts from their present position. It is carried out if the hidden parts can move along with it in some way without overlap. It is refused only if they cannot, whatever they do. This is the no-jam rule (NJ) of the old box. A push that goes on for a while and then stops is recorded as a push that was carried out, followed by a refused one.

A **record** is the list of all pushes that were carried out and all that were refused. It holds every visible position exactly, with all play. The player may choose each push after looking at the record so far. Hidden parts may drift between pushes.

A secret s is **possible** after a record if some legal motion of the hidden parts gives this record for s. What the player can work out is the set of possible secrets. To keep a secret therefore means: two secrets that the rules have not yet separated allow the same records. This is stronger than the theorem on the old box, which compares only what a player can be sure to achieve.

**Not in the model:** force and torque, friction, sound, weight, balance, speed, heat, looking inside. Rooms that are open should still have a plug of the same weight in a store, since a box without it is lighter.

## 3. When records agree

**Theorem 1** (lean, `Twins.possible`, `one_stopper`, `swap_hidden`, `plugs_keep`). Let any set of positions be legal and any class of hidden motions be allowed. Each of these conditions makes the records for two secrets equal.

1. **Twins.** The hidden positions can be paired so that paired positions allow and refuse the same pushes and lead to paired positions.
2. **Swap.** A rearrangement of the hidden positions turns the legal positions for one secret into those for the other *and leaves every visible position alone*. Exchanging two hidden parts of equal shape is an example. The secret may be a mark inside one of them.
3. **One stopper.** Visible parts are stopped only by the fixed box or by one hidden part, and the rule between these three is the same for both secrets. All other hidden parts give way: whatever the visible parts and the stopper do, the others can follow.
4. **Closed rooms.** The secret says which rooms hold a loose plug. Then any two secrets allow the same records as long as the visible parts enter only rooms about which the two secrets agree.

Condition 1 is the usual idea of bisimulation. The others are ways to see it in a drawing. In 4 the visible part does touch plugs and stops at places that depend on their play. This tells nothing, because for both secrets the same plug lies in the same room with the same play. Hidden parts that are the same for every secret may be counted as visible. A player who sees more cannot know less.

*Proof of 4.* Let the visible part follow a path for the secret s. For s' let the plugs in the rooms on which s and s' agree move as they did for s, and let all other plugs rest. The visible part meets none of the resting plugs, since it enters none of their rooms. So the same path is legal for s'. The same argument shows that a push is refused for both or for neither. ∎

## 4. Example: three doors

**The puzzle.** A hidden wheel stands at 0, 1 or 2. The command *turn* moves it one step on and is always allowed. The command *open* is allowed only at 0. The player does not see where the wheel starts.

**The box.** There is no wheel. A loose block, the runner, goes around a ring with three doors. One door is open. Behind each of the other two lies a loose plug. To turn the wheel is to walk to the next door.

```
      .--------.           .--------.
      | room 0 |           | room 1 |
      '--.  .--'           '--.  .--'
   .-----'  '-----------------'  '-----.
   |   R        ring corridor          |
   |   .---------------------------.   |
   |   |          island           |   |
   |   '---------------------------'   |
   |                                   |
   '--------------.  .-----------------'
               .--'  '--.
               | room 2 |
               '--------'
```

| Piece | Place, all lengths in one unit |
|---|---|
| Ring corridor | [0,24]×[0,14] without the island [4,20]×[4,10] |
| Room 0 | neck [4,8]×[14,17], chamber [3,9]×[17,23] |
| Room 1 | neck [16,20]×[14,17], chamber [15,21]×[17,23] |
| Room 2 | neck [10,14]×[−3,0], chamber [9,15]×[−9,−3] |
| Runner | square of side 3, at the start with its lower left corner at (4,10) |
| Plugs | squares of side 5, one in the chamber of each shut door |

Every part has one unit of play. If *turn* has been made g times and the wheel started at s, it stands at g+s. So door g is open exactly when g+s = 0 modulo 3.

**Theorem 3.** *(a)* A plug never leaves its room and never reaches the corridor. *(b)* The runner gets to the middle of the chamber of an open door and never to that of a shut one. *(c)* Take two secrets. As long as the runner does not enter the two doors about which they differ, they have the same records, with all play. So trying a shut door tells that this door is shut and nothing else.

For parts that only slide this needs the following sizes. The runner has side p, the corridor and the necks have width w, the plug has side q and the chamber side d, with p ≤ w < q ≤ d < p+q (lean, `three_doors_shut`, `three_doors_apart`).

*Proof for parts that slide and turn* (written). Let the runner be any rigid shape that contains a disc of diameter 3. Let the plug be any rigid shape that contains a disc of diameter 5 and lies in the disc of radius 4.5 around the same center z. Squares of side 3 and 5 are of this kind.

(a) Measure heights from the line between chamber and neck, upwards into the chamber. The opening in this line has width 4. If z is on the line, one end of the opening is at most 2 away from z. That end is a point of the wall, and the open disc of radius 2.5 around z cannot contain it. So z stays above the line. If z is above the opening, one end of it is at most 2 away sideways and at least 2.5 away in all, so the height of z is at least √(6.25−4) = 1.5. Otherwise the floor is below z and the height is at least 2.5. The lowest point of the plug is therefore at least 1.5−4.5 = −3 high, and the corridor begins at −3.

(b) Let the center of the runner's disc be at height 3, the middle of the chamber. Both centers keep their distance from the side walls, so they differ by at most 2 sideways. The plug's center has a height between 1.5 and 3.5, so they differ by at most 1.5 in height. Their distance is at most 2.5. Two discs of radii 1.5 and 2.5 that do not overlap have centers at least 4 apart. So the plug is not there. The path of a runner of side 3 into an open chamber is clear.

(c) By (a) the plugs stay in their rooms. Theorem 1, part 4, applies. Positions are now places and angles, which makes no difference to it. ∎

**Computed.** The program slides all parts by single units. For sliding solids this is the same as continuous motion (`grid_motion`). It follows all records for each pair of secrets, with every play of runner and plugs. They agree in 128 situations for each of the three pairs, and the first difference always comes from a door about which the two secrets differ. Three other sizes, with up to two units of play, agree as well. A control with a plug that hangs out into the corridor is caught.

## 5. Every puzzle with a hidden state

**The puzzle.** There are finitely many hidden states. A command a is allowed in the states of a set D_a and then moves them by a one-to-one rule f_a. Every command can also be taken back. The player knows the rules and a set of possible starts, tries commands in any order and is told each time whether the command was allowed. A question, such as "is the reading red?", is a command that changes nothing. The player may declare an end at any time.

Extend each f_a to an exchange of all states. This is possible since there are as many states outside D_a as outside its image. After a list of commands the start s has moved to g(s) for some exchange g, and **the player knows g**, having made the commands. So let g be visible.

* For every g that can occur there is a **home** g.
* From home g a corridor leads to home f_a∘g. It has a **gate**, which is open exactly when g(s) lies in D_a.

The secret s is the start. It is never changed. It only decides which gates are open.

**Theorem 2.** *(a)* (lean, `same_knowledge`) Every list of tries in the puzzle is a list of steps of the runner with the same answers for every s, and it has exactly two steps for each command that was carried out. Every list of steps that can happen leaves exactly those starts possible that some list of tries leaves possible.

*(b)* (the records: lean, `plugs_keep` and `puzzle_box`; the solids: written) There is a fixed box in space with one loose visible ball and loose hidden balls as plugs in which the following holds for all motions. Take any record. Two starts for which the rules give the same answers at all gates whose rooms were entered are both possible or both impossible. And every gate can be tried. So the player can find out exactly what the rules tell.

*(c)* (written, and computed for 300 random puzzles) Put a room at both ends of each corridor and measure only travel in the middle part. Then the least travel that is enough for every start is the least price in the puzzle in which a command costs its length and feeling whether a command is allowed is free.

*Proof of (b).* Draw the graph of homes and corridors with tubes along the three axes. Split a home with many corridors into a tree of crossings. The tubes are square with width 4, the runner is a ball of diameter 3, and distant tubes do not meet. A gate is a cube of side 6 between two tubes that end in the middle of opposite faces. If it is shut, it holds a ball of diameter 5. As in Theorem 3, the center of this ball stays at least 1.5 from both ends of the cube, so the ball sinks at most 1 into a tube. Count the first unit of both tubes to the room. Let the center of the runner be half way between the ends. The two centers then differ by at most 2, 2 and 1.5 along the three axes. Since 4+4+2.25 < 16, the balls would overlap. So a shut gate cannot be passed, an open one can, and a runner outside a room does not touch its plug. Theorem 1, part 4, gives the statement on records. ∎

*Proof of (c).* Entering a room from outside answers whether the command is allowed and costs nothing. Crossing a measured part costs its length and is carrying out the command. Turning back inside costs travel and brings nothing. So every plan on one side is a plan on the other with the same price, answer by answer. The travel is the variation of the position along the tube, cut off at the ends of the measured part. A full crossing has at least the length as its variation, and a straight one exactly that, in spite of the play. ∎

**The size.** With n states and k commands there are at most n! homes and 2k rooms for each home. Rooms can be shared when a more general visible machine takes the place of the runner. A gate asks whether s lies in the set g⁻¹(D_a), so one room for each *different* set of this kind is enough. If each D_a has at most c states, or misses at most c, this is about k·n^c rooms. For parts that only slide, the visible machine is a box of plates and rods (`plates_on_rods`). One plate for each room has an arm that reaches into the room in its second position. Its rods are the same for every secret, so they count as visible (written, sliding only).

**What is covered and what is not.**

* Chance and unseen hands are not covered. If someone turns the table while the player looks away, as in the [blind bartender's puzzle](hidden_parts.md), the player no longer knows g.
* The player has to ask. A reading that the rules show without being asked becomes a room that the player may enter for free. A window would show it from everywhere.
* A refused command may cost travel. Put the plug at the depth t from the left and t' from the right in a corridor of length w. This works exactly when t+t' ≤ w. For longer depths the plug on the right would be met first. The old box with guides allows all depths up to w.
* One-way commands are not covered, because every motion can be made backwards.

## 6. What fails

**Proposition 4 (same shadow).** Let a rigid visible part have play in all directions, turns included. For label i let it be stopped at the same position by a hidden part that cannot yield any further in any way, and by nothing else. Let the contact points be the corners of a region or a finite set P_i, all with the unit normal n, pointing away from the stop. If the parts can only slide, both stops allow the same small motions to first order. If they can also turn, the two labels can be told apart by arbitrarily small motions, unless P_1 and P_2 have the same shadow: seen along n, their convex hulls cover the same region.

*Proof.* A small motion with velocity u and turning rate ω is free for label i to first order when n·(u+ω×x) ≥ 0 for all x in P_i. Without turning this is n·u ≥ 0 for both. With turning, read the condition as a linear one on (ω,u) with the coefficients (x×n, n). The cone F_i of free motions determines the cone that these coefficients span, and its part with second entry n is the convex hull of the points x×n. The vector x×n determines x up to a shift along n. So equal cones mean equal shadows. If the shadows differ, one cone is not contained in the other, say F_1 in F_2. F_1 has interior points, for example u = n. So some motion is strictly free for label 1 and runs into the stop of label 2. A short piece of it is possible for label 1 and refused for label 2. ∎

*Example.* A plate has two tips 14 units apart. A hidden block lies under the left or under the right tip. Turn the plate about the tip that was stopped. The other tip goes down only if nothing is under it.

*The old box.* There, labels that are blocked at the same stop line are blocked by different sliders at different places of the plate. Loosen the plate, and the proposition applies, unless these places lie behind one another along the push. Loose guides in that drawing therefore give away which slider blocks. By Theorem 1, part 3, the repair is one stopper for all labels.

*Sliding only.* If parts only slide, equal stops at different places are harmless. Let plate and walls look the same around two pockets, as far as the block can reach. Then the records for "block in the first pocket" and "block in the second" are equal, with all play (lean, `stations_alike`). The program confirms this for the plate with two tips. One more unit of play in one pocket gives the secret away.

**Proposition 5 (mirrors).** Let an isometry of space carry the box with one label to the box with the other.

* The records for the second label are the mirrored records of the first (lean, `mirror`). That is all a symmetry gives.
* It can give the label away at once. In a slot a visible block has one unit of play to each side. A hidden loose block lies on its left or on its right. The mirror exchanges the two labels. One push to the right is refused in one case and carried out in the other (lean, `mirror_leaks`).
* No isometry except the identity leaves all positions of a visible part unchanged if this part has play in all directions.

*Proof of the last point.* Let c be the center of the smallest ball around the part. If the isometry carries the part in some position onto itself, it fixes the point where c is then. With play in all directions these points fill a small ball. An isometry that fixes a ball is the identity. ∎

So a symmetry keeps a secret only if it moves hidden parts and nothing else, as in Theorem 1, part 2.

**Proposition 6 (coarse fingers).** Let a visible part slide along a line from 0. It stops at 5 for one label and at 5+δ for the other, with δ > 0. Nothing else differs.

* Let every reading be off by at most e. However large e is and however small δ is, the reading 5+δ+e is possible only for the second label. So the label may leak. If δ ≤ 2e, the player can never be *sure* to learn it from this stop, because one reading fits both.
* Let the player read a fixed scale. Only the two marks around the part are noticed, and pushes can be aimed no better. If no mark lies between the two stops or on them, all records agree, since stretching the last interval turns one motion into the other.

So a promise about small errors is worth little, and a promise about a scale is exact. A maker should keep every stop, with its play, away from all marks and clicks.

## 7. What is known elsewhere

* Moore, [Gedanken-experiments on sequential machines](https://www.cs.cmu.edu/~cdm/resources/Moore1956-gedanken-experiments.pdf) (1956), treats machines that no experiment from outside can tell apart. Condition 1 of Theorem 1 is this idea with stops as answers.
* In control theory the same demand is called opacity. Zhang, Yin and Zamani, [Opacity of nondeterministic transition systems](https://arxiv.org/abs/1802.03321) (statements read), show that suitable pairings of states keep it (Theorems 3.7, 3.14 and 3.18). They do not treat solids.
* Erdmann, [Topology of privacy](https://arxiv.org/abs/1712.04130) (introduction and statements read), asks how long the order of revealed facts can delay an identification. Rooms that are tried one by one are such facts.
* O'Kane and LaValle, Almost-sensorless localization (2005, abstract only): a robot with a compass and a contact sensor can find out where it is in every simply connected polygon. Stops tell a lot unless the box is built against it. LaValle, [Planning algorithms, 12.5](https://lavalle.pl/planning/node633.html), is the general frame for plans with unknown positions.
* [Proofs with cards](https://arxiv.org/abs/1606.01045) that reveal only the truth of a claim rest on cards with equal backs, as in Theorem 1, part 2. They need a fair shuffle, which is not needed here.
* The [Hidden Crazy Maze](https://patents.google.com/patent/US5145174) of 1992 is a sealed case with fixed walls that are not seen and a ball. Its secret is a set of walls that never moves. Nothing is said there about what the player can work out.

No earlier result was found that keeps what a player can work out with loose rigid parts. That is not a priority claim.

## 8. What remains

* **Size.** Is there a box with loose turning parts and polynomially many rooms when commands are allowed in about half of the states? The old box has 6n+|O|+1 moving bodies but needs guides. Start with one stopper: before each stop line compute the answer in one hidden slider, and let only this slider carry the cliff. To use Theorem 1, part 3, show that all other sliders give way when they can tilt. That step is missing.
* **Visible machines that turn.** Theorem 2 needs a runner in a maze if parts may turn. For plates and rods turning is open, and this has nothing to do with the secret.
* **Hands.** When the map of homes can be drawn in the plane, a knob on the runner can go through a slot in the lid. In space the tubes may be clear and only the rooms opaque, and the ball is rolled by tilting. Sound and weight would then need care.
* **Friction.** If a refused push may also come from a jam, Theorem 1, part 1, still holds as long as paired positions jam alike. In closed rooms they do if jams depend only on parts that touch. This is not worked out.

## 9. Checks

`python3 -B lab/hidden_loose.py` takes about five seconds. The tests are in [test_hidden_loose.py](../../lab/test_hidden_loose.py).

| Check | Range | Result |
|---|---|---|
| Three doors, all pairs of secrets | four sizes, all play, whole steps | records agree until a door that differs is entered |
| Gate between two necks | 24 sizes with d < p+q, and larger rooms | a shut gate never lets the runner through. In larger rooms it can |
| Slot with a mirror | all positions | one push tells |
| Two tips, sliding | all play | records agree. They differ with unequal play or a small exact turn |
| Puzzle against runner | 300 random puzzles, 2 to 4 states, 1 or 2 commands | same pairs of known commands and possible starts, same least price. 91 prices are finite and positive |

Turning is proved and not searched. As a plain test, a square plug was shaken and turned at random 180,000 times and sank at most 0.8 into the neck, where the proof allows 3. For 5,000 random pairs of contact points a small turn told the two stops apart, as Proposition 4 says.
