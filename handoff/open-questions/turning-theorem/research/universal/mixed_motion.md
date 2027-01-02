# Sliding and turning together

**Stopping partway is just one more position. For finitely many rigid parts there are always only finitely many positions that matter, and the continuous motion between them holds no further choice. So a mechanism that slides, turns, tumbles or jams halfway is a finite puzzle. Blocks that only slide play the same puzzle, and so do shafts that only turn.**

Mixing the two kinds of motion therefore adds no puzzle. It can save parts, and it can add loops in which nothing happens. Both are measured below.

| Result | Status |
| --- | --- |
| [Every rigid mechanism is a finite reversible puzzle](#every-rigid-mechanism-is-a-finite-puzzle) | In Lean from a finite map on. That solids have a finite map is published |
| [Sliding alone plays all of them](#sliding-alone-and-turning-alone) | In Lean from a finite map on, for continuous motion of many parts at once |
| [Turning alone plays all of them](#sliding-alone-and-turning-alone) | In Lean from a finite map on. The outline of a turned fan is plane trigonometry, written |
| [What one hidden part can do](#what-one-hidden-part-can-do) | Written |
| [A dial that cannot go around is a slider](#loops-in-which-nothing-happens) | Written |
| [How many stops there can be](#how-many-stops) | Published bound, with numbers |

## Unfinished

- **Proved in Lean.** Theorem 1 without the clause about visited rooms in part 3, for every mechanism whose arrangements are cut into finitely many cells with three properties. Theorem 2 for the same mechanisms, for sliding blocks and for turning shafts.
- **Written.** The step from solids with polynomial shapes to such cells, with two published facts. The outline of a turned fan, in the [note on crossed shafts](crossed_shafts.md). Theorems 3, 4 and 5 and the key for four switches.
- **Published.** The bound of Theorem 6. The numbers in its table are our arithmetic.
- **Computed only.** The comparison of the 384 tests for blocks with linear programming, and the search over all contacts on short tracks. They support the text and prove nothing in general.
- **Next steps.**
  1. Prove in Lean that one dial serves at most three switches under continuous motion. The plan is the proof of Theorem 3 with a circle for Q.
  2. Prove in Lean that blocks made of cubes with polynomial joints have a finite map, so that Theorem 2 needs no assumption for them.
  3. Draw a real part that turns about two axes and serves seven bolts. Here only its contacts are prescribed.

## Words

A **mechanism** has finitely many rigid parts. An **arrangement** tells where every part is and how it is turned. An arrangement is **legal** when no two parts overlap, no part runs into the walls, and all joints hold. Parts may touch. Write X for the space of legal arrangements.

A **reading** r shows one of finitely many pictures for every legal arrangement. The player sees the picture.

A **motion** is a continuous path in X. Any number of parts may move at once and at any speeds.

**How changes are counted.** Look at a motion at finitely many times, one after the other. Count how often a picture differs from the picture of the look before. The motion **changes k times** when k is the largest number that can be seen in this way. If there is no largest number, it changes infinitely often. Nothing else is assumed about the motion.

A **room** is a largest set of arrangements that can be joined with each other by motions that change nothing. Two different rooms **touch** when one of them contains a limit of arrangements of the other.

Rooms are the positions of the puzzle. There is a move between two rooms when they touch. Call this the **puzzle of the mechanism**. Its moves can be reversed, because touching has no direction.

**The standing assumption.** Shapes, joints and readings are given by finitely many polynomial equations and inequalities. This covers solids with flat, round, conical or toroidal faces, and borders of every kind. A picture may belong to a region that contains its edge, or not, or only a part of it. An edge may have a picture of its own.

## Every rigid mechanism is a finite puzzle

**Theorem 1.** Let a mechanism satisfy the standing assumption.

1. It has finitely many rooms. Two touching rooms show different pictures.
2. Let x and y be legal arrangements. A motion from x to y that changes exactly k times exists if and only if the puzzle has a walk of exactly k moves from the room of x to the room of y. The rooms on the way are the same.
3. Suppose a motion changes infinitely often. Then another motion with the same ends changes finitely often and enters no other rooms.

**What is used.** A pose of a part is a shift and a rotation matrix, so it is 12 numbers that satisfy polynomial equations. "No two parts overlap" can be written with polynomials and quantifiers over points. By the theorem of Tarski and Seidenberg the quantifiers can be removed. So X and all sets on which r shows one picture are semialgebraic. That means that they are given by finitely many polynomial equations and inequalities. Two standard facts about such sets follow. See Basu, Pollack and Roy, *Algorithms in Real Algebraic Geometry*.

- *Finitely many pieces.* A semialgebraic set has finitely many connected pieces. Any two points of a piece are joined by a path inside it.
- *Straight in.* If x is a limit of points of a semialgebraic set D, then a path starts at x and lies in D from then on. This is the curve selection lemma.

**Proof of 1.** The rooms with picture p are the pieces of the set on which r shows p. There are finitely many pictures and finitely many pieces of each. Let two touching rooms A and B show the same picture, and let x in A be a limit of B. By the second fact a path leads from x into B and shows this picture all the time. So A = B.

**Proof of 2, from motions to walks.** Let a motion change exactly k times. For a time t let N(t) be the largest number of changes that can be seen by looks up to t.

- N never drops, and it takes every value from 0 to k.
- If N(s) = N(t), the pictures at s and t agree. Otherwise one more look would show one more change.
- If N(t) = N(s) + 1, the pictures at s and t differ. To see this, take looks up to t with N(t) changes. The look before the last one has the count N(s), so it shows the picture of s. The last look shows the picture of t.

So the times fall into k + 1 intervals, one after the other. Some may be single moments. The picture stays the same in each interval and differs between neighbors. During one interval the motion stays in one room. Take two neighboring intervals and the time c between them. It belongs to one of them and is a limit of times of the other. So the arrangement at c lies in one of the two rooms and is a limit of the other, and the rooms touch. This is a walk of k moves.

**From walks to motions.** Let A and B touch, and let z in A be a limit of B. Go from any arrangement of A to z inside A, then by the second fact into B. The picture changes once, right after z. Every motion can be run backward, so B leads to A in the same way. Put these motions together and add a path inside the last room. The changes add up, because the picture at each joint is the same before and after.

**Proof of 3.** Let the motion be at z at the time t. There are finitely many rooms. Those that do not have z as a limit or a member stay a positive distance away from z. So shortly before and after t the motion is only in rooms that touch the room of z or are equal to it. Time has no gaps, so finitely many such stretches cover the motion. They give a walk through visited rooms. Apply part 2. ∎

### Borders, corners and moments

The theorem needs no special care at borders, because every arrangement has one picture.

- *The edge belongs to one side.* Crossing it is one change. Touching it from the other side and turning back is two changes.
- *The edge has its own picture.* Crossing it is two changes, and stopping exactly on the edge is a position. A dial that shows something only at exactly 70.5 degrees is of this kind.
- *A corner.* If three pictures meet at a point, a motion may slip through this point from the first to the third. Then these rooms touch, and the puzzle has this move. A motion of several parts at once can do this on purpose. If a designer does not want it, the reading has to rule it out. The boxes below do.
- *Overlapping pictures.* If both pictures count as shown near an edge, let the picture be the set of everything that is shown. The theorem applies to the sets.

### What cannot be left out

- *Finitely many parts and tame shapes.* Let a slider show whether x sin(1/x) is positive. It has infinitely many rooms near x = 0.
- *A reading of the arrangement.* A dial that has turned once is in the same arrangement as before. Whoever counts full turns has infinitely many positions and needs another part, such as a counter.
- *Screws.* A thread links a shift to an angle, and no polynomial does this. With a limited travel the theorem still holds. The two facts above hold for all sets that can be described with polynomials and with analytic functions on bounded ranges, see van den Dries, *Tame Topology and O-minimal Structures*.
- *Forces.* Springs, friction, gravity and cords are not covered. With them a motion may be impossible to reverse.

## Sliding alone and turning alone

**The same puzzle.** Two mechanisms with the same pictures are the same puzzle when their rooms can be matched one to one, so that matched rooms show the same picture and touching rooms are matched with touching rooms. By Theorem 1 this says the following. Take two arrangements of the first mechanism and two in the matched rooms of the second. Then for every k the first has a motion with exactly k changes if and only if the second has one. The pictures come in the same order. So shortest solutions have the same length, and there are equally many different walks of every length.

**Theorem 2.** For every mechanism that satisfies the standing assumption and has a legal arrangement there are

- a closed box of finitely many loose blocks made of cubes, which only slide, and
- a box of finitely many shafts with flat fans, which only turn,

each with a reading, that are the same puzzle. The motions may be continuous, with many parts moving at once.

**Proof.** The puzzle of the mechanism is finite and its moves can be reversed.

*Switches with one pointer.* [UniversalPuzzle.lean](../../proofs/UniversalPuzzle.lean) turns the puzzle into switches with two places and rules on at most three switches. A play changes one switch at a time and stays legal. From one legal setting to another there is a play in which the position changes exactly k times if and only if the puzzle has a walk of exactly k moves between the two positions. One switch of this machine is the **pointer**. No other switch ever changes the position that is read, by `shown_stays` of that file. This has a useful consequence.

> (P) Let x and x' be two settings, and let every mixture of them be legal. A mixture takes each switch from x or from x'. Then x and x' read the same position, or positions joined by one move.

To see it, change the switches one by one from x to x'. The pointer is changed at most once.

*Sliding.* [PlatesOnRods.lean](../../proofs/PlatesOnRods.lean) builds a closed box with one plate for every switch and one rod for every rule. Plates slide along one axis, rods along the two others. In each of its four places a rod asks for one thing about one plate. Plates never meet each other, and rods never meet each other. To read an arrangement, round all places down to whole cubes and read the plates. Rounding gives a legal arrangement by [GridMotion.lean](../../proofs/GridMotion.lean).

Let a continuous motion be at a at the time t and at b shortly before or after. By `around_bond` of GridMotion.lean any two cubes of different parts keep one side on which they are apart. This is still so after rounding. So it remains legal to take the plates from the rounded b and the rods from the rounded a (`mix_legal` of the same file). Now the rods stand still, and each asks about one plate. So every mixture of the two plate settings is legal with these rods, and (P) applies. Hence the position read at b is equal to the position read at a or joined to it by a move.

Split the motion into intervals in which the position stays, as in the proof of Theorem 1. At the time between two intervals the positions on both sides are joined by a move. So a motion in which the position changes exactly k times gives a walk of k moves.

Conversely, `box_iff_undoable` turns a walk of k moves into slides of one part by one cube, with k changes. Each slide is a continuous motion. Rounding down changes once during the slide of a plate, when it arrives above or leaves from there. From an arrangement that is not whole, all parts can drop to their rounded places without any change of the rounding (`sink` in [MotionMap.lean](../../proofs/MotionMap.lean)).

*Turning.* [The note on crossed shafts](crossed_shafts.md) builds a box with one shaft for every switch and one for every rule. To read a pose, take the place nearest to the angle of each switch shaft, with a fixed choice in a tie. Let a motion be in some pose at the time t. Shortly before and after, the nearest places are still *shown* by the pose at t in the sense of that note, because neighboring places overlap. So every mixture of the two settings is shown by the pose at t and is legal by Lemma 3 there. Now (P) and the same argument give a walk of k moves. Conversely, Lemmas 5 to 8 there turn a play into a motion. A switch shaft then turns straight from one place to the next, so the nearest place changes once.

*Pictures.* So far the boxes read positions, and the positions are the rooms of the given mechanism. Let the box show the picture of the room. Rooms joined by a move show different pictures. So the picture changes exactly when the position changes. ∎

**Size.** Let the rooms be named by m bits, and let g NAND gates tell which two names belong to one room or to touching rooms. Both boxes have at most 14 m + 10 g + 7 moving parts. A list of N rooms and E touching pairs needs m about log₂ N and g at most a constant times (N + E) m. Names that are left over count as names of the first room.

**What Lean checks.** [MotionMap.lean](../../proofs/MotionMap.lean) starts with any space of arrangements, any reading and a finite list of cells with the properties used above: a cell shows one picture, its arrangements are joined inside it, and from a limit of a cell a motion leads straight into it. `moves_iff_route` is part 2 of Theorem 1, for all continuous motions. `tame` is part 3 without the clause about visited rooms. `sliding_twin` is Theorem 2 for sliding blocks. There the mechanism and the blocks both move continuously, with all parts at once.

For turning, `shafts_iff_undoable` in [CrossedShafts.lean](../../proofs/CrossedShafts.lean) says that a puzzle is played by a box of turning shafts exactly when its moves can be reversed. `turning_twin` in [TurningTwin.lean](../../proofs/TurningTwin.lean) joins the two files and is Theorem 2 for shafts. Changes of the shafts are counted there by an observer. He keeps a record of the switches that has to be right at every time, and near a border he may write either of the two places. The theorem holds for every such record. Reading the nearest place, as above, is one way to keep it. `slide_or_turn` puts both halves of Theorem 2 in one statement.

Not in Lean are the two facts about semialgebraic sets, and that a fan shaped like a sector of a disc has the outline that CrossedShafts.lean asks for.

**Loose blocks that may also tilt.** In the sliding box of Theorem 2 the parts are only asked to slide. [The plates and rods may also turn and tilt freely](plate_turns.md): at zero gap this adds no new way through, if the box is put together as drawn. [A bound on the gap](plate_turn_bounds.md) is known too.

**When whole clicks are enough.** The box of Theorem 2 is another machine with the same puzzle. Sometimes the given machine itself can be searched click by click, for example [parts around one shaft](one_shaft.md). Where a partial turn of a twisty puzzle can stop is the topic of [another note](turning_stops.md).

## What one hidden part can do

The puzzle "at least one of n switches is on" is the smallest test. All settings are legal except the one with every switch off. Let one hidden part enforce it. The hidden part touches the switches one at a time: whether it collides with switch i depends on its own place and on switch i alone. This always holds for rigid parts that collide in pairs and move relative to the box, so a hidden part that is carried along by a switch is not covered. The switches do not touch each other.

Write Q for the space of all places of the hidden part. Call it **tame** when it is bounded and given by finitely many polynomial equations and inequalities. For a straight slider Q is a segment. For a dial it is a circle. For a key that slides along its axis and turns about it, Q is a cylinder.

**Theorem 3.** Let Q be tame. One hidden part with places in Q can enforce "at least one of n switches is on" as the same puzzle if and only if some graph can be drawn in Q without crossings that can be shrunk to the complete graph on n points.

Here "shrunk" means that edges are contracted and superfluous parts are deleted. The complete graph joins every two of its n points. If Q is a surface, the condition says that the complete graph itself can be drawn on Q without crossings.

"Only if" holds for parts of any shape, for switches that stop anywhere, and when everything moves at once. For "if" we prescribe the places at which the hidden part collides with each switch and with the walls. Pins and slots can do this, with a layer for each switch. We draw real parts only for the key below.

| How the hidden part moves | Its places | Most switches |
| --- | --- | ---: |
| It slides along one line | segment | 2 |
| It turns about one axis | circle | 3 |
| It slides in two directions | square | 4 |
| It slides along an axis and turns about it, like a key | cylinder | 4 |
| It turns about two axes, one carried by the other | torus | 7 |
| It has three freedoms | solid region | no limit |

A different question is which puzzles one or two *visible* dials can play alone, without switches. [The note on two dials](two_dials.md) answers it with the same kind of drawing and finds the same number seven for two dials. There the drawing is made by the positions of the whole machine, here by the places of one hidden part.

So for three switches one dial is enough and one straight slider is not. For **four** switches one key is enough, and neither one straight slider nor one dial is. This is the smallest case in which a part that slides and turns beats both. But a plate that slides in two directions does the same. What counts is the number of freedoms and the holes of Q, and not the kind of motion.

**Proof that the graph is needed.** For switch i let Bᵢ be the set of places that the hidden part can have while i reads off, over all positions of switch i that read off. Let Cᵢ be the same for on. The switches do not touch each other. So the hidden part can be at q in the setting x exactly when q lies in Bᵢ for every switch that is off in x and in Cᵢ for every switch that is on. Since not all may be off, no place lies in all Bᵢ.

Let Fᵢ be the places for the setting in which only i is on, and Fᵢⱼ those for the setting in which only i and j are on. The same puzzle has one room for each setting. So each of these sets is connected by paths, and so is Gᵢⱼ = Fᵢ ∪ Fᵢⱼ ∪ Fⱼ, because one change leads from the first setting to the second and one to the third. For different i, j, k, l we have

- Fᵢ and Fⱼ are disjoint, Fᵢ and Gⱼₖ are disjoint, and Gᵢⱼ and Gₖₗ are disjoint. A common place would lie in every Bₘ.
- Gᵢⱼ and Gᵢₖ have only places of Fᵢ in common. A common place outside Fᵢ, Fⱼ and Fₖ lies in Bₘ for every m other than i, and in Cᵢ. So it lies in Fᵢ after all.

Choose a tame path cᵢⱼ in Gᵢⱼ from Fᵢ to Fⱼ that does not cross itself. In Fᵢ choose a connected graph Tᵢ that contains the ends in Fᵢ of all these paths and all points that two of them have in common there. It exists because Fᵢ is connected by paths, and the common points form finitely many connected pieces. Of cᵢⱼ keep only the piece between the last point in Tᵢ and the next point in Tⱼ. By the list above, these pieces meet neither each other nor the graphs Tₖ, except at their ends. Together they are a graph in Q without crossings. Shrink every Tᵢ to a point, and the complete graph is left. On a surface, shrinking an edge of a drawing gives a drawing.

**Proof that the graph is enough.** Let the graph be drawn in Q. Walls keep the hidden part on it. Every point i of the complete graph comes from a connected piece Tᵢ. Delete edges so that every Tᵢ is a tree and there is one path between any two of them. The **star** of i is Tᵢ with the first two thirds of every path that leaves it, without the far ends. The hidden part collides with switch i exactly when i is off and the hidden part is in the star of i. Every place is in a star, so not all switches can be off. Let S be the set of switches that are on, and let it not be empty. The free places are the trees of S, the whole paths between them, and the first third of the paths to all others. This set is connected. If a switch of S is turned off and another one stays on, the hidden part can wait at a tree of the other one. So every move is possible, and the setting decides the room.

**The table.** A segment contains no closed curve, and a circle contains only one, so 2 and 3 are right. A square and a cylinder can be drawn in the plane. Four points can be joined in the plane and five cannot. On a torus a graph with n points has at most 3 n edges. Eight points need 28, which is more than 24. Seven points can be joined on a torus, as Möbius and Heawood found. In three dimensions every graph can be drawn. ∎

**A real key for four switches.** Take a round shaft with one tooth in a round hole. Pulled out, the tooth is in an outer ring that has three sectors. Pushed in, it is in an inner ring and may turn freely. Bolt i, for i = 1, 2, 3, blocks sector i of the outer ring unless it is drawn back. Bolt 4 blocks the inner ring unless it is drawn back. At the border of two sectors, and on the way in, the tooth needs both bolts drawn. The three sectors meet in pairs around the circle, and each of them meets the inner ring. So the key always has a place as long as one bolt is drawn, and it can go from any allowed place to any other. Four bolts can therefore never be closed at the same time, and nothing else is forbidden. A fifth bolt cannot be added to the same key, whatever its shape is.

## Loops in which nothing happens

A dial can go around and come back. If nothing that is shown has changed, this is an **idle loop**. The puzzle does not have it.

**Theorem 4.** Let one hidden part with places Q enforce "at least one of n switches is on". Suppose that a switch that is fully on is out of its way, and that turning a switch on never blocks a place that was free. Then the space of all legal arrangements can be deformed to Q.

**Proof.** Push all switches steadily to on while the hidden part stands still. By the assumption every arrangement on the way is legal. In the end all switches are on and the hidden part can be anywhere in Q. ∎

The puzzle itself has no loop that cannot be shrunk, for the same reason. So the machine has exactly the shape of the puzzle when Q can be shrunk to a point, and every hole of Q is an idle loop. Together with Theorem 3 this gives the following.

- A straight slider has no idle loop, but it serves only two switches.
- A dial that serves three switches always has one. If its turning is stopped somewhere, it is a slider and fails.
- A part with two freedoms that serves four switches needs no idle loop. Let its places be a square with the region of switch 4 in the middle and the other three regions around it. A key that is stopped before a full turn has such places. The real key above goes around freely and has one idle loop.
- With two freedoms and five to seven switches an idle loop is unavoidable under the assumptions of Theorem 4. A closed piece of a surface in which every loop can be shrunk is a disc, a sphere or less, and there five points cannot be joined.

For many parts with one freedom each, [the idle loop](../bars/idle_loop.md) is unavoidable too. That note proves it for sliders and dials alike, if they touch in pairs and some rule forbids exactly one of the eight settings of three switches. So a box of shafts with rules on three switches never has exactly the loops of its puzzle. In the [crossed shafts](crossed_shafts.md) the extra loops are visible. A rule shaft can go around when all three of its wishes are met. To avoid this, a rule needs a hidden part with two freedoms. That can be a rod that slides in two directions, as in [LoopsKept.lean](../../proofs/LoopsKept.lean), or a lever on a joint that tips in two directions, which only turns.

**Theorem 5. A dial that cannot go around is a slider in disguise.** Take one connected piece X₀ of the space of legal arrangements of a mechanism, and one dial in it. Let X₀ be bounded and closed.

- Suppose some closed motion in X₀ turns the dial around a net number of times that is not zero. Then this motion cannot be shrunk.
- Suppose there is no such motion. Then the dial can be replaced by a straight bar whose contacts with the other parts are those of the dial, repeated over and over along the bar. The new mechanism has a piece of its space that matches X₀ point by point, and all other parts stand in the same places. This speaks of contacts only. The shape of the teeth may have to change.

**Proof.** The angle of the dial is a continuous function on X₀ with values on a circle. The net number of turns of a closed motion does not change when the motion is deformed, and it is zero for a motion that stands still. This is the first claim. If the number is zero for all closed motions, the angle can be followed along any path, and the result depends only on the end. So there is a continuous function s on X₀ with real values that gives the angle up to full turns. It is bounded. Let the bar stand at s. It touches the other parts at s exactly as the dial does at the angle of s. So every arrangement of X₀ gives a legal arrangement with the bar, and the arrangements of the bar that can be reached from there give back those of X₀. ∎

So what one dial adds to a sliding bar is exactly its loops.

## How many stops

Choose one arrangement in every room. By Theorem 1 every motion can be replaced by one with the same changes that goes from one chosen arrangement to the next. So this finite list contains every stop that is ever useful.

**Theorem 6** ([Basu, Pollack and Roy](https://www.math.purdue.edu/~sbasu/proc-ams.pdf), Theorem 1.1 for connected pieces). Let s polynomials of degree at most d in k variables be given, and a set V of dimension k' defined by polynomials of degree at most d. Cut V into pieces on which every polynomial keeps its sign, and count the connected pieces. Their number is at most

$$ \sum_{j=0}^{k'} \binom{s}{j}\,4^{j}\,d\,(2d-1)^{k-1}. $$

If legality and the reading depend only on these signs, every piece lies in one room. So there are at most as many rooms.

**The tests for blocks.** Two rectangular blocks that may slide and turn in space have disjoint interiors exactly when one of 15 directions separates them. These are the three edge directions of each block and the nine products of an edge of one with an edge of the other. Write the half lengths with both signs. This gives 384 polynomials of degree at most 3 for each pair of blocks, also when a block is one part of a larger piece. In the plane there are four directions and 32 polynomials of degree at most 2. The signs were compared with an independent test on 3000 random pairs of blocks.

| Example | Freedoms k' | Numbers k | Tests s | Bound on rooms |
| --- | ---: | ---: | ---: | ---: |
| A flat rectangular key among 10 fixed rectangles | 3 | 4 | 320 | 1.9 · 10¹⁰ |
| A burr of six pieces, each made of five blocks, one piece held still | 30 | 60 | 144,000 | about 10¹⁸² |

So a full list exists and can be computed, but the bound is useless as a plan for large mechanisms.

**If only one dial turns, the list is short.** Hold all other parts still. Each test becomes a polynomial of degree at most d in the cosine and sine of one angle. It has at most 2 d zeros on the circle or is zero everywhere. So at most 2 d s angles can matter. They are the zeros of the tests, and they can be listed for each pair of faces, edges and corners on its own.

**The number grows with the number of parts, and this cannot be avoided.**

- For a fixed number of freedoms the bound grows like the power k' of s, and this is the right order. Take k' sliders with m marks each. There are s = k' m tests and (m + 1)^k' rooms.
- With n parts the count can grow exponentially, and even a shortest solution may need exponentially many different stops. The Chinese rings with n rings are an old example. The shortest solution takes one third of 2ⁿ⁺¹ ring moves, rounded down, and no position comes twice ([a survey](https://arxiv.org/abs/1608.08245)). Ten rings need 682.
- The same holds for sliding blocks and for turning shafts. Let the positions be the numbers from 0 to 2ᵐ - 1, and let a move add or subtract one. For m at least 2, a circuit of 22 m - 9 NAND gates recognizes the moves. So Theorem 2 gives boxes with 234 m - 83 moving parts in which the only direct way from 0 to the last number has 2ᵐ - 1 changes. Counting to 1023 takes 2257 parts.

The bound of Theorem 6 is exponential in the number of parts as well. So the right answer to "how long can the list be" is exponential in the number of parts and polynomial in the number of faces when the number of parts is fixed.

## Earlier work

- *Finite maps.* [Schwartz and Sharir](https://www.math.tau.ac.il/~michas/ss2.pdf) cut the space of arrangements of finitely many algebraic bodies into finitely many cells with known neighbors (`finite_motion_map` in the index). Canny's roadmaps do the same with far fewer pieces (`motion_map_size`). They ask which arrangements can be joined. We add the reading, the exact count of its changes, and the step to sliding or turning parts.
- *Mechanisms as graphs of places.* [Faltings](https://ijcai.org/proceedings/1987/86) describes a pair of touching parts by a graph of places. [Sacks](https://www.qrg.northwestern.edu/papers/Files/qr-workshops/QR92/Sacks_1992_Model-Based_Kinematic_Simulation.pdf) cuts the space of arrangements of a machine into regions and follows a motion from region to region. These are the rooms of this note for one special reading. We found no theorem there about exact counts or about replacing one kind of joint by another.
- *Linkages.* Bars with turning joints only can have any compact real algebraic set as their space of arrangements, up to taking several copies ([Kapovich and Millson](https://arxiv.org/abs/math/9803150), [King](https://arxiv.org/abs/math/9807023)). The bars may pass through each other there. This is a strong statement about the whole space for turning alone. It has no reading, no size and no solids.
- *Computing with turning joints.* [Merkle, Freitas, Hogg and others](https://arxiv.org/abs/1801.03534) design logic from bars and turning joints only and compare it with sliding designs. It is a design with examples. It contains no theorem that one kind of joint can replace the other.
- *Whole steps.* Abrams' discretized configuration spaces and `hard_squares` in the index replace continuous motion of points or squares by steps and keep the full shape. Theorem 2 keeps rooms and counts, not the full shape.
- *One loose key.* `one_key` in [OneKey.lean](../../proofs/OneKey.lean) uses the same five points that cannot be joined in the plane. It is about solids made of cubes, pushes of one cell and another puzzle. Theorem 3 is about one rule, any shapes and any kind of motion.
- *Drawings of complete graphs.* The largest complete graph on each surface is the theorem of Ringel and Youngs. The table uses only the plane and the torus, where it is much older.

## Reproduce

~~~console
python -B lab/mixed_motion.py
python -B lab/test_mixed_motion.py
~~~

The test compares the signs for blocks with linear programming. It tries all contacts of one hidden part on short tracks: two switches are the most on a line of up to 6 places, and three on a ring of up to 5. It checks the key for four switches, the seven points on the torus, the length of the Chinese rings up to 12 and the counting circuit up to 5 bits.

## What was searched

No earlier result was found for Theorem 2 or for Theorem 3. We searched for equivalence of sliding and turning joints, universality of mechanisms with readings, graphs of places, crossings of cells by paths, and the number of hidden parts.
