# How loose may a crossed-bar puzzle be?

**Short answer.** Keep the 9 mm pitch and the 7 mm lane. Give every bar 0.5 mm of air on each side instead of 0.35 mm. In Flush also make the pins 5.6 mm thick and the round home place 4.8 mm in radius. Then stiff parts still slide when every printed side is up to 0.2 mm off, and no shaking, turning or moving of several bars at once gets a pin past a wall. This is proven for bars that shift and turn in the plane. The allowance for tilt is only checked with random samples. If test prints stay within 0.1 mm, the present 0.35 mm is enough. Beyond 0.17 mm a bar can bind.

Too little air and a bar binds. Too much and the bars can shift and turn together until a pin slips past a wall. [tolerance.py](tolerance.py) gives the distance to both in millimetres, for the sizes in [flush-parts.js](../flush-parts.js) and [drawers-parts.js](../drawers-parts.js) and for any others.

- **Cheat margin:** how much further every pin could still drift before the guarantee ends. Bending of the parts has to fit into it.
- **Jam margin:** the air that is left at the tightest place. Negative means that parts may not fit.

| Puzzle | Stops | Dimensions | Cheat, error 0.1 | Jam, error 0.1 | Cheat, error 0.2 | Jam, error 0.2 | Safe clearance, error 0.2 | Hold |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Flush 2x2 | 5 | now | 0.96 | 0.15 | 0.44 | -0.05 | 0.40 to 0.49 | 2.3 |
| Flush 2x2 | 5 | better | 0.95 | 0.30 | 0.43 | 0.10 | 0.40 to 0.70 | 2.3 |
| Flush 3x3 | 5 | now | 1.04 | 0.15 | 0.56 | -0.05 | 0.40 to 0.54 | 3.5 |
| Flush 3x3 | 5 | better | 1.05 | 0.30 | 0.57 | 0.10 | 0.40 to 0.78 | 3.5 |
| Flush 4x4 | 5 | now | 1.08 | 0.15 | 0.62 | -0.05 | 0.40 to 0.57 | 4.7 |
| Flush 4x4 | 5 | better | 1.11 | 0.30 | 0.64 | 0.10 | 0.40 to 0.82 | 4.7 |
| Drawers 3x3 | 4 | now | 1.34 | 0.15 | 0.93 | -0.05 | 0.40 to 1.05 | 2.7 |
| Drawers 3x3 | 4 | better | 1.14 | 0.20 | 0.73 | 0.10 | 0.40 to 1.05 | 2.7 |
| Drawers 3x3 | 5 | now | 1.35 | 0.15 | 0.94 | -0.05 | 0.40 to 1.05 | 2.7 |
| Drawers 3x3 | 5 | better | 1.15 | 0.20 | 0.74 | 0.10 | 0.40 to 1.05 | 2.7 |
| Drawers 4x4 | 4 | now | 1.39 | 0.15 | 1.00 | -0.05 | 0.40 to 1.16 | 3.8 |
| Drawers 4x4 | 4 | better | 1.21 | 0.20 | 0.82 | 0.10 | 0.40 to 1.16 | 3.8 |
| Drawers 4x4 | 5 | now | 1.41 | 0.15 | 1.02 | -0.05 | 0.40 to 1.16 | 3.7 |
| Drawers 4x4 | 5 | better | 1.22 | 0.20 | 0.83 | 0.10 | 0.40 to 1.16 | 3.8 |

*Now* is what the parts files use. *Better* is 0.5 mm of air on each side of the bars, in Flush together with lane 7, pin 5.6 and home radius 4.8. *Error* is how far a printed side may be off. Heights may be off by 0.05 mm. *Safe clearance* is the air on each side of a bar for which neither end is reached. *Hold* is explained under [Friction](#friction). Flush needs an odd number of stops, because home is the middle one.

Flush 3x3 is a size for the bound only. With three bars each way four of the eight hooks of the lid stand at a middle channel, where there is no wall. They have to move before such a puzzle can be built.

- **The jam end is the tighter one in every row.** With 0.35 mm of air and sides 0.2 mm off, a bar can be 0.1 mm too thick for its channel.
- **Do not raise `clear` alone in Flush.** Lane, pin and home radius follow it. At 0.5 mm and an error of 0.2 mm the guarantee is then gone (-0.02 mm for 2x2). The weakest spot is the wall beside the round home place. A smaller home place and a thicker pin repair it.
- More bars or more stops are a little safer, because longer bars are guided better.
- One part that shrinks 0.2 percent more than its neighbour costs up to 0.18 mm of the cheat margin (`scale` in the program).

```python
from tolerance import drawers, flush, margins
q = flush(2, 2, 5, clear=.5, lane=7, pin=5.6, socket=4.8)  # or drawers(3, 3, 4, clear=.5)
margins(q, error=.2)  # cheat 0.43, jam 0.10, and what they are made of
```

From another language, send JSON to `python tolerance.py -`. What `frame()` of a parts file returns can be used as `q`.

**Status words.** *Proven*: a complete written proof is below. None of them has been checked in Lean or by a second reader. *Checked*: [test_tolerance.py](test_tolerance.py) tests it up to the size given. *Open*: neither.

## The model

Upper bars slide along $x$ and carry the mazes. Lower bars slide along $y$ and carry one round pin for every maze. Every bar has a few *stops*. A *place* in a maze belongs to one stop of each of the two bars that cross there, and it is open or closed. Neighbouring open places are joined by a lane, four open places in a square form an open square, and the corners of the walls are round. A position is *legal* when every pin is in an open place. A *push* moves one bar by one stop, from a legal position to a legal position.

**Print error.** The drawing of a part can be laid on the real part so that every real surface is at most $e$ away from the drawn one. So the real part contains the drawn one shrunk by $e$ and lies in the drawn one grown by $e$. A wrong width, a pin in the wrong place and a warped wall all count, as long as they stay within $e$ together.

| Symbol | Meaning, in mm | Now | Better |
| --- | --- | --- | --- |
| $P$ | pitch, from stop to stop | 9 | 9 |
| $\lambda$ | half the width of a lane | 3.5 | 3.5 |
| $r$ | radius of a pin | 2.7 | 2.7, in Flush 2.8 |
| $\rho$ | radius of the wall corners | 1.8 | 1.8 |
| $h$ | radius of the round home place, Flush only | 5 | 4.8 |
| $c$ | air on each side of a bar | 0.35 | 0.5 |

$B$ is the width of a bar, $M$ half of its travel, and $C_x$, $C_y$ are the distances of the outermost crossings from the middle of the frame along $x$ and $y$. Two more numbers are used all the time: $p=c+2e$, how far the middle line of a bar can be off, and $R=M+\lambda-r+2e$, how far a pin can be from the middle of its maze along $x$ or along $y$.

## How far can a pin drift?

**Lemma 1, a bar in its channel. Proven.** Suppose that at two places, $G$ apart along the channel, both walls and both straight sides of the bar are present. Then the middle line of the bar is at most $p$ from the middle line of the channel at these places and everywhere in between. Its turn satisfies $\tan\theta\le 2p/G$. At a distance $d$ beyond these places it is at most $p+d\tan\theta$ off.

*Proof.* Cut across the channel at one of the places. The cut through the bar contains a segment of length $B-2e$ with the middle line in its middle. The walls are at most $B/2+c+e$ from the middle of the channel. So the middle line is at most $B/2+c+e-(B/2-e)=p$ off. It is straight, and the rest follows. ∎

$G$ is the shortest that the travel allows. In Flush that is the frame minus half the travel. In Drawers it runs from the first post between two lower drawers to the outside of the right wall, and for a lower drawer from the front of the cabinet to the back of the open drawer. Round corners are left out, and one more millimetre, because the two sides of a turned bar end $\tfrac B2\sin\theta$ before and behind the end of its middle line. A bar that starts straight never uses up this millimetre: at that moment the lemma would still hold and give a smaller turn. Where this argument does not apply the program reports infinite drift.

The lid of Flush has play too. Its outer hooks are $H$ apart and have air $g$, so it turns by at most $\psi$ with $\sin\psi\le 2(g+2e)/H$. In Drawers $\psi=0$.

**Lemma 2, the drift. Proven in the plane.** At every moment there are numbers $x_i$, one for each upper bar, and $y_j$, one for each lower bar, that change continuously, such that the pin of lower bar $j$ is at $(x_i+\delta,\ y_j+\varepsilon)$ in the maze of upper bar $i$, with

$$|\delta|\le D_x=\frac{p+R\sin\omega+C_x(1-\cos\omega)}{\cos\omega},$$

$$|\varepsilon|\le D_y=\frac{w}{\cos\psi}+p\tan\psi+C_y\Bigl(\frac1{\cos\psi}-\cos\varphi\Bigr)+R\Bigl(\frac1{\cos\omega}-1\Bigr).$$

Here $\varphi$ is the largest turn of a lower bar and $\omega=\theta+\psi$ that of an upper bar. $w=p$ where walls hold the upper bar on both sides of the pin, and $w=p+(b+p)\tan\theta$ where the crossing lies $b$ outside the held stretch. That happens only at the first lower drawer, with $b$ between 20 and 25 mm.

*Proof.* Lower bar $j$ is drawn at $x=X_j$, upper bar $i$ at $y=Y_i$.

Along $x$: by Lemma 1 the pin is at $X_j+\pi$ with $|\pi|\le p$. Let $\omega_i$ be the turn of the upper bar, $o_i$ the $x$ of its own middle and $\eta$ the distance of the pin from its middle line. Measured from the middle of the maze, the pin is at $(X_j+\pi-o_i)/\cos\omega_i+\eta\tan\omega_i-X_j$ along the bar. Take $x_i=-o_i/\cos\omega_i$, which is the same for all $j$. What remains is $X_j(1/\cos\omega_i-1)+\pi/\cos\omega_i+\eta\tan\omega_i$, and $|\eta|\le R$ because the outer walls of the maze hold the pin.

Along $y$: lower bar $j$ has slide $s_j$ and turn $\varphi_j$, so the pin is at $s_j+Y_i\cos\varphi_j$. The lid is turned by $\psi$ and its own middle line crosses $x=0$ at height $K$. The upper bar is off by $o$ in its channel, $|o|\le w$. Its middle line passes at $K+(Y_i+o)/\cos\psi+(X_j+\pi)\tan\psi$. Take $y_j=s_j-K-X_j\tan\psi$, which is the same for all $i$. The rest is $t=Y_i(\cos\varphi_j-1/\cos\psi)-\pi\tan\psi-o/\cos\psi$ with $|t|\le T$, where $T$ stands for the first three terms of $D_y$. The distance from the middle line is $\eta=(y_j+t)\cos\omega_i$, so $\eta-y_j=t\cos\omega_i-(1-\cos\omega_i)y_j$. With $|y_j|\le R/\cos\omega_i+T$ this is at most $T+R(1/\cos\omega_i-1)$. ∎

A shift of the lid and the slide of a bar drop out. That is why they do no harm.

**Tilt. Derived by hand and checked, not proven.** There is air above the bars, so they also roll and nod. All the air in the stack may lie above one lower bar. That is twice the air above a bar, 0.2 mm, the air of the hooks and six height errors. Rolling by that much moves the pins of the bar sideways at the height of the maze. This is added to $p$ where $p$ stands for the play of the pin itself. Nodding moves all pins of a bar alike except for small terms, which are added too. In Drawers a lifted maze can meet the tapered end of a pin, so the pin counts as 0.1 mm thinner. The program rounds all of this up. For the sizes in the table tilt adds 0.1 to 0.3 mm along $x$ and at most 0.05 mm along $y$.

*Example.* In the better Flush 2x2 with an error of 0.2 mm a pin drifts at most 1.67 mm along $x$ and 0.97 mm along $y$. A drift of 2.09 mm in both directions would still be harmless.

## When no cheat is possible

Let $k=P-\lambda-\rho$ and $q=\rho+r-2e$.

**Theorem. Proven in the plane.** Suppose that

1. $\lambda-r+2e+\max(D_x,D_y)<P/2$,
2. $\max(0,\tfrac P2+D_x-k)^2+\max(0,\tfrac P2+D_y-k)^2<q^2$,
3. and with a round home place of radius $h>\lambda$: $h+\rho\le\sqrt2(\lambda+\rho)$, $\max(D_x,D_y)<\tfrac P2-h+r-2e$, and condition 2 also with $\min\bigl(k,P-\sqrt{(h+\rho)^2-k^2}\bigr)$ in place of $k$ in either one of its two terms.

Round every $x_i$ and $y_j$ to the nearest stop. Then all positions that this can give are legal, and no motion of all parts at once leads from a legal position to one that pushes do not reach. No motion crosses fewer half-way lines between stops than the shortest solution has pushes.

With equal drift $D$ in both directions and no home place, condition 2 reads $D<\tfrac P2-\lambda-\rho+(\rho+r-2e)/\sqrt2$, which is $2.38-1.41\,e$ mm for the present sizes. With the home place of Flush the limit at $e=0$ is 2.17 mm now and 2.37 mm with the better sizes.

*Proof.* *The wall around a closed place.* Put the closed place at $(0,0)$. Every point of an open place, lane or open square has $|x|\ge P$ or $|y|\ge P$. The drawn hole is that set widened by $\lambda$, so the square $|x|,|y|<P-\lambda$ is wall. Rounding keeps every disc of radius $\rho$ that fits into the wall, so the wall still contains everything within $\rho$ of the *core* $|x|,|y|\le k$. The real wall contains everything within $\rho-e$ of the core, and the real pin contains a disc of radius $r-e$. So the middle of a pin keeps at least $q$ away from the core. But every point with $|x|\le P/2+D_x$ and $|y|\le P/2+D_y$ is closer than that: the distance to a convex set is largest at a corner of the rectangle, and there condition 2 says that it is less than $q$.

*Beside the home place.* A home place next to the closed one takes the disc of radius $h+\rho$ around home out of the core. A point level with the core then has at most $P/2+D_x-(P-h-\rho)<q$ to go straight across to it. For a point above or below the core the distance to the remaining edge is again largest at the corner, which gives the changed condition 2. A home place above or below the closed one is the same with $x$ and $y$ exchanged. A home place one diagonal step away does not reach the core, because $h+\rho\le\sqrt2(\lambda+\rho)$.

*Rounding.* Condition 1 keeps the nearest stops inside the maze, since a pin is at most $R$ from its middle. If a nearest stop of $x_i$ and one of $y_j$ met in a closed place, the pin would be in the rectangle around it, which is impossible. So all combinations of nearest stops are legal. A bar has two nearest stops only half-way between them. So the combinations at one moment form a box with sides of one or two stops, and pushes inside the box connect them. Shortly before and after, the nearest stops are among the same ones. So the group of positions that pushes connect never changes along a motion, and every change of a nearest stop is one crossing of a half-way line. ∎

**The puzzle still works. Proven in the plane.** If $c>2e$, $\lambda-r>2e$ and the air above a bar exceeds four height errors, every push can be made with straight bars in the middle of their channels, with $\lambda-r-2e$ to spare beside the pin. So real parts reach exactly the positions that the rules allow. Every motion can also run backwards, so loose parts never create a trap.

## Both ends are real

**A cheat that works. Proven and checked.** Take two upper and two lower bars with two stops each, and close one place in every maze: $(0,0)$ and $(1,0)$ in the two mazes of the first upper bar, $(0,1)$ and $(1,1)$ in those of the second, with the stop of the upper bar written first. Only two positions are legal. In one the upper bars are at $0,1$ and the lower bars at $1,0$. In the other all four are at their other stop. No push leads out of either.

Now let every bar have side play $c$, with no turn and no print error. First both upper bars set off by $c$ while the lower bars shift sideways by $c$, away from the closed places. Then the lower bars set off by $c$ while the upper bars shift in the same way. Now all four bars move together, and at the other stops the shifts are undone in the same manner. Half-way every pin is at $(P/2+c,\ P/2+c)$ from its closed place, which is $\sqrt2(P/2+c-k)$ from the core. That is the closest it gets, and it is enough exactly when $c\ge\tfrac P2-\lambda-\rho+(\rho+r)/\sqrt2=2.382$ mm, the bound of the theorem. So for side play alone the bound cannot be improved.

**Open:** whether the bound is exact when bars also turn and tilt. A negative cheat margin means that nothing is promised, not that a cheat exists.

**A bar that binds. Proven.** With $c=0.35$ and $e=0.2$ the bar can be 0.4 mm wider and its channel 0.4 mm narrower than drawn. Then it is 0.1 mm too thick. So $c$ has to be more than $2e$. The drift grows with $c$, so the safe clearances run from $2e$ up to one largest value.

## Friction

**Proven for stiff parts that touch at two corners, with Coulomb friction. Classical.** A push along the channel at distance $a$ from the middle line makes a bar lean on two opposite corners, $G$ apart along the channel and $B$ across. With friction number $\mu$ it can lock, however hard one pushes, when $G<\mu\max(2a,B)$, and it never locks when $G>\mu\max(2a,B)$.

*Proof.* Both walls press with the same force $N$, because nothing else acts across the channel. The friction forces $T_1,T_2$ lie between $-\mu N$ and $\mu N$, and $T_1+T_2$ is the push. The turning forces balance when $NG=T_1(a-B/2)+T_2(a+B/2)$. The right side is at most $\mu N\max(2a,B)$, and every smaller positive value occurs with $T_1+T_2>0$. Then $N$ grows in step with the push. ∎

*Hold* in the table is the smallest $G/B$. It is far above a friction number of 0.35, which is assumed here and not measured. So no push on the end of a bar can lock it the way a wide drawer locks. A push would have to be at least 160 mm off the middle line. Weight, springs and a pin pressed against the side of a lane are not covered.

**Open:** whether a pin that runs onto a round corner slides past or sticks. A rough calculation says that it slides where the wall is turned at least $2\arctan\mu$, about 39 degrees, away from facing the push.

## What was checked by computer

| Statement | Status | Check |
| --- | --- | --- |
| Lemma 1 | proven | 400 random bars in channels, cut exactly. None turns further than the bound. The worst reaches 97 percent of it. |
| Lemma 2 with tilt | proven in the plane, tilt only checked | About 40,000 random placements of solid bars in space, four sizes, each with three pairs of clearance and error. None drifts further. The worst reach 93 to 99 percent. |
| Theorem | proven in the plane | 25 random puzzles with 2 by 2 bars and three stops. All four bars move at once, every pin may drift 1.2 mm on its own, and rounding favours cheating. Groups of positions stay apart. |
| The real mazes have the walls that the proof uses | checked | The first two kits of each puzzle. No pin fits into the rectangle 0.05 mm below the bound, some do 0.05 mm above it. Every open lane is as wide as promised. |
| The bound is exact for side play | proven | The cheat works with 0.01 mm more and fails with 0.01 mm less. With a drift of 2.6 mm the search finds it too. |
| The bound is exact with turn and tilt | open | |
| Both sides of the friction rule | proven for two corner contacts | All friction forces on a grid, three guides, pushes up to 250 mm off the middle. |
| The sizes are those of the parts files | checked | 2 to 4 bars, 4 and 5 stops. |

The checks can fail. With $D_x$ made 10 percent too small all twelve cases of the second row fail. With condition 2 loosened by 0.1 mm the mazes and the cheat fail. Two checks need scipy and two need Node. They are skipped without.

## What only a print can show

How far surfaces are really off, the thick first layer, warping of long bars, friction, springs, wear, and how far pins and walls give when pushed hard. Every 0.1 mm that a pin gives way costs 0.1 mm of the cheat margin. In Flush every pin stands on four thin struts, so measure there first. Print one channel with a bar and one maze with a pin before a whole puzzle. The better dimensions have not been tried in the parts files, so strength, springs and looks must be checked again.

## Beside the other notes

- [crossbar_windows.md](../../../research/universal/crossbar_windows.md) uses the same rounding when every closed place blocks a square of half a pitch. Here that square is larger by the drift, and turning, tilt and print error become numbers. [crossbar_retract.md](../../../research/universal/crossbar_retract.md) assumes exact sliders.
- [cam_bank.md](../../../research/puzzles/cam_bank.md) and [guided_robustness.md](../../../research/universal/guided_robustness.md) do similar work for other mechanisms.
- [loose_path.md](../../../research/universal/loose_path.md) and [loose_dimension.md](../../../research/universal/loose_dimension.md) show that other devices keep the whole space of solutions when the looseness is small enough, without a size. Nothing here contradicts them or depends on them.
- `tolerance_topology` in [known.md](../../../index/known.md) answers a related question for discs. While the clearance grows, the shape of the space of positions can change only where no direction widens all tight gaps at once. That tells where to look for a change. The theorem above gives a size below which nothing changes for crossed bars, but only for which legal positions can be reached from each other, not for the whole shape of the space. `pair_spaces` and `toleranced_assembly` in the same list are earlier programs for tolerances.
- `printed_fits` in the same list collects measured fits of round joints, where 0.3 to 0.4 mm on each side slides but is loose. No measurement of flat sliding parts is known there. The 0.5 mm recommended here follows from the assumed error, not from prints.

## Related work

A short search, not a survey. No bound for crossed bars was found, and no novelty is claimed.

- Davis, [Kinematic Tolerance and the Topology of Configuration Space](https://cs.nyu.edu/~ed1/papers/path.pdf), 2007. For some positive tolerance slightly smaller shapes keep a nearby configuration space. Uniformly shrunk and grown shapes bound the rest, and small bumps can cut off islands. It gives no size and no statement for many bars. The same shrinking and growing is used here with a number.
- Joskowicz, Sacks and Srinivasan, [Kinematic tolerance analysis](https://cris.huji.ac.il/en/publications/kinematic-tolerance-analysis-14/), CAD 29(2), 1997, the [parametric version](https://cris.huji.ac.il/en/publications/parametric-kinematic-tolerance-analysis-of-planar-mechanisms/) (abstracts read), and Kyung and Sacks, [a later method](https://www.cs.purdue.edu/cgvlab/papers/eps/sacks-kyung03a.pdf). Programs that compute how far parts of a given mechanism can be off. They are a route to exact numbers with turning.
- Latombe, Wilson and Cazals, [Assembly sequencing with toleranced parts](https://members.loria.fr/HEverett/McGill-ISA/Bellairs-2009/background/assembly-latombe-wilson-cazals.pdf), CAD 29(2), 1997. Parts whose sides may shift, taken apart one by one.
- [Zhang and others, 2019](https://doi.org/10.1098/rsos.190476), on a peg in a hole, crediting Simunovic and Whitney. The turn of a bar in Lemma 1 and the balance at two corners are classical and used here as known.
- Slides and drawers in practice: [PBC Linear](https://pbclinear.com/Blog/2012/February/Cantilevered-Loads-and-the-2-1-Ratio), whose 2 to 1 rule is $a<G/(2\mu)$ with $\mu=0.25$, [a forum answer](https://www.polytechforum.com/mech/re-linear-slide-design-question-13-.htm) and [Accuride](https://help.accuride-europe.com/knowledge/potential-problems-of-using-slides-on-wide-and-deep-drawers-and-ball-migration-and-inching-issues).
- Parenti Castelli and Venanzi, [Kinetostatic modeling of the clearance-affected prismatic pair](https://doi.org/10.1002/rob.20081), Journal of Robotic Systems 22(9), 2005, and Venanzi's [thesis](https://amsdottorato.unibo.it/id/eprint/5152/1/venanzi_stefano_tesi.pdf) (summaries read). How far one loose slider can shift and turn in space under a load. A possible start for the tilt terms.
- Goldfarb, [Some geometric and topological data-driven methods in robot motion path planning](https://arxiv.org/abs/2403.12725), 2024, a survey (excerpt read). It warns that small changes of obstacles can change the homotopy type of the configuration space. So a theorem like the one above needs a size.

Searches made: joint clearance and tilt of a prismatic pair; kinematic tolerance space; sticking drawer guide ratio; jamming and wedging of a peg in a hole; "Schubladeneffekt"; assembly sequencing with toleranced parts; slider jams when pushed off axis; homotopy type of configuration spaces under perturbation; kinematic tolerance and topology.

## Still to do

1. Prove the tilt terms in space.
2. Compute how far pins, struts and thin walls bend under a hard push, and subtract it from the cheat margin.
3. Decide whether the bound is exact with turns.
4. Measure printed parts: error of a side, shrinkage of long bars, friction. A strip with flat slides at 0.3, 0.4 and 0.5 mm would do for a start.
5. Find the clearance at which pins no longer rub the lanes in normal play.
6. Rerun the tests whenever the parts files change. One of them compares the table above with the program.
