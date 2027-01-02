# Three families of plates in a closed triangle

**Yes, three crossing families lock for every choice of mazes.** Take plates that slide along x, along y and along z, any number of each. Every two plates of different families cross in their own field of studs, and that field carries any table of forbidden pairs of stops. All plates are connected solids. Nothing else touches, at any stop. With one plate in each family this is the ring of [Snug](../puzzles/puzzle_ideas_sliding.md#snug).

**There is one price, and it is paid at assembly.** With deep studs the small fingers that feel them must be separate pieces that go in last. If the fingers are part of the plates, some mazes can never be put together. The exact limit for the worst maze is: studs and fingers may overlap in height by at most twice the sideways play of a finger.

| Result | Status |
|---|---|
| Fit, connected parts, moves, assembly with separate fingers, for all tables and sizes | lean, [CrossbarTriangle.lean](../../proofs/CrossbarTriangle.lean) |
| Continuous sliding of all plates at once, and small gaps | lean, [CrossbarTriangleSmooth.lean](../../proofs/CrossbarTriangleSmooth.lean) |
| A gap below a quarter cube is enough for any number of plates, and a quarter is not | written, example computed exactly |
| Plates in one piece lock in pockets when the studs are one cube deep | lean |
| The limit of twice the sideways play | written, tested with exact boxes |
| The rules of Snug's published 21-click maze in this design | computed, 21 clicks |

Parts slide and do not turn. Tilt, friction, strength and what holds the fingers in are not treated. The program `snug_fit.py` of the original Snug is in `lab/engine/search/`. It tests pin heads only, not necks or slots, and was not used here. So this is a proof for the design below, which has the same plan, and not for the original drawing.

## The idea

Cut space into wedges. The plates that slide along x keep to the wedge $y\ge3,\ z\le1$. Those along y keep to $z\ge3,\ x\le1$, those along z to $x\ge3,\ y\le1$. The three wedges are disjoint, because the first two disagree about z, the next two about x and the last two about y. **Each wedge is carried to itself by its own slide.** So no amount of travel brings two plates together.

Only fingers leave their wedge. A plate of family y has a finger that points down, along z, to the plates of family x. Between the two lies a flat gap in which both can move, x-plates along x and y-plates along y. That gap is an ordinary [crossbar](crossbar.md) with studs below and fingers above. The other two gaps are the same picture with x, y, z exchanged in a ring.

*Example.* Two stops for each plate and one stud in each field, which says "this plate may be out only when the next one is out". Then only "all in" and "all out" are legal, and each plate waits for the next. The solids show exactly these two positions, and in whole steps nothing can move.

## The design in numbers

Lengths are in cubes, and one stop is one cube. Let every plate have stops $0,\dots,n-1$. Let there be $m$ plates in each family, and leave out those that are not needed. A plate with fewer stops gets the other ones forbidden in its tables. Let the walls be $g\ge1$ thick. Put

$$W=n+3,\quad e=n+4,\quad X=e+mW,\quad T=X+g,\quad D=2+mW.$$

Use the axes $u,v,w$ of a family: $u$ is its way, $v$ the next axis in the ring x, y, z and $w$ the one after. So $(u,v,w)$ is $(x,y,z)$, $(y,z,x)$ and $(z,x,y)$. Plates are numbered $i=0,\dots,m-1$. All ranges name whole cubes, ends included. At stop 0 plate $i$ consists of

| Part | $u$ | $v$ | $w$ |
|---|---|---|---|
| shelf | $-D$ to $T-1$ | $3$ to $e+iW+n$ | $-2-iW$ and $-1-iW$ |
| block | $-D$ to $0$ | $e-1+iW$ to $e+iW+n$ | $-2-iW$ to $-1$ |
| stud for a closed place $(s,t)$ against plate $j$ of the next family | $-2-jW-s$ | $e+iW+t$ | $0$ and $1$ |
| finger for plate $k$ of the family before | $e+kW$ | $1$ to $e+iW+n$ | $-2-iW$ |

A place $(s,t)$ with $-1\le s,t\le n$ is *closed* when the table forbids stops $s$ and $t$ together, or when $s$ or $t$ is $-1$ or $n$. The closed rim stops the plates at their last stops. A finger lies in a groove on the underside of its shelf and looks out by two cubes.

The fixed frame is three walls that meet in a corner. The wall of a family is $X\le u<T$, $2\le v<T$, $-D\le w<T$ without the slits $3\le v\le e+iW+n$, $w\in\{-2-iW,-1-iW\}$. Each shelf runs through its slit and sticks out at the far side by its stop number. That is where the hand reads and pushes it.

Everything stays in a cube with edge $2m(n+3)+2n+5+g$. Three plates with four stops need an edge of 28. If mazes have thin walls between neighboring places, as Snug's do, use every second stop as a place and the stops between as lanes. Four places then take seven stops.

## The theorem

Let stops $a$ be given for all plates. Write *allowed* when no table forbids a pair of them.

**Theorem 1 (lean, `triangle`).** For all $n$, $m$, $g\ge1$ and all $3m^2$ tables:

1. The parts are disjoint exactly when the stops are allowed.
2. From a legal position, exactly $k$ slides of one part by one cube lead to another one exactly when the puzzle has a play with $k$ moves between them. A move takes one plate to a neighboring stop.
3. Groups of plates may also slide together, in any of the six directions. They reach nothing more.
4. The frame and each plate are connected through faces, also while the fingers are missing.
5. Every legal position can be assembled. First the plates without fingers come in lengthwise, each from any distance and in any order. Then each finger is pushed in along $v$ from any distance, in any order. Nothing touches on the way.

*Proof.* **Different families.** Without fingers the first plate has $w\le1$. The partner in the next family has this same coordinate as its $v$, at least 3. So bodies never meet, wherever they are along their ways. A finger of the partner has $w\le-2$ in its own axes, and reaches height 1 in those of the first plate. At the heights 0 and 1 the first plate has only studs. At stops $a$ and $b$ the finger for plate $i$ meets the stud $(s,t)$ for plate $j'$ when

$$-2-j'W-s+a=-2-jW,\qquad e+iW+b=e+i'W+t .$$

Here $|s-a|\le n<W$ and $|t-b|\le n<W$, so $j'=j$, $i'=i$, $s=a$ and $t=b$. The stops lie in the range, so this stud stands there exactly when the table forbids $(a,b)$.

**One family.** Take plates $i\ne i'$ and compare only $v$ and $w$, which the slide does not change. A block of $i$ meets a shelf of $i'$ only if $i\le i'$ from $v$ and $i'\le i$ from $w$. Two shelves have different $w$, two blocks and their studs different $v$. A finger has $u\ge e=n+4$, beyond the blocks, which end at $u\le n-1$.

**The frame.** Each wall lies at $u\ge X$, where its own family has only shelves, and these are in their slits. The wall of the next family asks for $w\ge2$ in the axes of this plate, and the third wall for $w\ge X$. But bodies have $w\le1$ and fingers $w\le-2$.

**Nothing moves sideways.** A plate shifted by one cube along $v$ or $w$ meets the edge of its slit. Shifted along $u$ past its last stop, its studs on the rim meet a finger. So a step moves plates of one family only, each to the next stop. One at a time they pass only through legal positions, since each table sees just one of its two plates change.

**Assembly.** A finger on its way in has the same $u$ and $w$ as at its place. Beyond its own plate its line is free: blocks end before it, and other shelves have other $w$. At any pull of at least one cube it is above all studs. ∎

**Theorem 2 (lean, `smooth`, `with_gaps`, `printed`).** All plates may move at once, continuously and in all directions. They join two legal positions exactly when the puzzle does. The same holds with gaps of width $r$ between neighboring cubes when $(3m+1)r<1$, also for parts that are trimmed only on their outside. This is [`grid_motion`](../../proofs/GridMotion.lean) applied to Theorem 1.

For plates on ideal straight guides the studs and fingers may be any squares of side $\alpha$ with $1/2<\alpha<1$. The [retraction theorem](crossbar_retract.md) asks only for rules on pairs, so it covers the triangle as well, loops included.

## How much play is safe?

**Theorem 3 (written).** Move every face of the plates inward by at most $\delta$ and every face of the frame by at most $\omega$. If $3\delta+\omega<1/2$, motion with play joins two legal positions exactly when the puzzle does, for any number of plates. With equal trims $r/2$ this says that a gap $r<1/4$ is enough.

*Proof.* Every shelf stays in its slit, so it is off by at most $\delta+\omega$ along $v$ and along $w$. Let $\hat a$ be a nearest stop to the place of a plate along its way, for each plate. In the field of two plates the finger is off from the place $(\hat a,\hat b)$ by at most $1/2+\delta+\omega$ in both directions: half a cube from rounding, and the lean of the partner. Stud and finger have sides of at least $1-2\delta$. They overlap in height by at least $1-2\delta-2(\delta+\omega)>0$. If $(\hat a,\hat b)$ were closed they would overlap, since $1/2+\delta+\omega<1-2\delta$. So all nearest stops are allowed together, and no plate ever reaches half a cube beyond its range. At a moment when some plates are half way, all choices of their nearest stops are allowed, so single moves join them. Shortly before and after, the nearest stops are among the same ones. So the group of positions that plays join never changes during a motion. Conversely a play is carried out with all plates in the middle of their slits. ∎

The same number occurs for the [plate and rod box](plate_paths.md#a-sharp-bound-for-trimming-boxes), by a similar argument.

**A quarter is too much (computed exactly).** Take the example with two stops, where each plate waits for the next. At $r=1/4$ plate x stops half way. Plate y leans by 1/4 to one side and plate z by 1/4 to the other. Now y reads x at 1/4, close to "in", and z reads it at 3/4, close to "out". So z goes out, then y, then x. `split_reading` checks this route with exact boxes. It is free at $1/4$ and blocked at $0.249$. So in Theorem 3 and, for three moving parts, in `grid_motion` the strict bound cannot be replaced by a larger one.

## Why fingers cannot always be part of the plates

Consider one finished plate of each family, without frame, and let it slide freely. Studs and fingers have side $\alpha$, the play is $\gamma=1-\alpha<1/2$ to each side, and they overlap by the depth $h$.

**Lemma (two readings, written).** Each plate is read twice: by its own studs and by its own finger. The two readings of its stop differ by exactly the height to which the *other two* plates are lifted off each other.

*Proof.* Let the plates of families $F$, $F{+}1$, $F{+}2$ be shifted by $t_F$, $t_{F+1}$, $t_{F+2}$. Along the axis $F$, the studs of $F$ read $t_F-t_{F+1}$ and its finger reads $t_F-t_{F+2}$. The difference is $t_{F+2}-t_{F+1}$ along $F$. This is the direction in which $F{+}2$ is lifted off $F{+}1$. ∎

**Theorem 4 (written).** Let every finger sit in a pocket, with the four places around it closed.

- If $h>2\gamma$, the three plates can never be taken apart or put together by sliding, whatever moves at once.
- If $h\le2\gamma$, they always come apart, for every table and every legal position, by straight slides of one plate at a time. Each plate takes the piece of frame around its slit with it.

*Proof.* While a finger overlaps its studs in height it stays within $\gamma$ of the middle of its pocket in both directions, because $\alpha>1/2$ lets it pass between no two of the four studs. It cannot sink, since the block is below it. So as long as no pair is clear, both readings of each plate are within $\gamma$ of its stop. By the lemma every lift is at most $2\gamma<h$. To become clear a lift must pass continuously through $h$, so it never does.

If $h\le2\gamma$, raise the y-plate by $h/2$ along z and lower the x-plate by $h/2$. In the other two fields these are shifts of at most $\gamma$ to the side, and they touch nothing. Now x and y are clear of each other. The x-plate moves out along y, away from the z-plate, and then down. The y-plate leaves along $-x$ and the z-plate along $-y$. The frame is cut by the planes $x=2$, $y=2$ and $z=2$ into a corner and three pieces with slits. ∎

With full cubes and a gap $r$ we have $\gamma=r$ and $h=1-r$. So the plates are locked for $r<1/3$ and free at $1/3$. Lean checks the locked half in this form (`trio_locked`, `trio_smooth`, `pocket_example`), with one plate held still. It also shows that the bound $(\text{movers}+1)\,r<1$ of `grid_motion` is sharp for two movers.

**Between the extremes the maze decides.** The closed rim keeps every reading between $-\gamma$ and $n-1+\gamma$. So at depth $h>n-1+2\gamma$ no maze at all can be assembled from one-piece plates. With no studs inside the rim every depth up to this value works: let two plates pull the third one's readings to opposite ends. In general, assembly in one piece is possible exactly when some path in the three separate mazes, with the two readings of each plate free to differ by the lifts, brings one lift to $h$.

*For a print with 9 mm between stops and $\alpha=3/4$:* the sideways play is 2.25 mm. One-piece plates need an overlap of at most 4.5 mm. Deeper studs are fine with fingers pushed in last.

Known coordinate-motion puzzles need three or more pieces to move at once, see [Bell 2024](https://archive.bridgesmathart.org/2024/bridges2024-187.html). That does not happen here. In a pocket either one plate at a time is enough or nothing helps. Convex objects that [two hands cannot take apart](https://doi.org/10.1007/BF02574386) are known, but those come apart when every object has its own hand. Plates in pockets do not.

## Which puzzles are these?

Exactly those with one visible slider for each variable and any rule on each pair from different families. Nothing is hidden. In graph terms, sliders are the corners of a graph with three colors, and each edge carries any table.

- **Compared with two families.** The [crossbar](crossbar.md) leaves one of three pairs without a table of its own. For three sliders with two stops, two free tables give 158 sets of legal positions and three give 166. The eight others say "no two plates at their marked stop together". Parallel bars can still feel their difference. [Flush Cube](../../lab/flush-cube/README.md#what-three-directions-can-carry) gives a rule with three stops that two directions cannot carry at all. It states the three free tables with a reference to the crossbar. Theorem 1 supplies the solids and the proof.
- **Compared with rules on three pieces.** Solids that only slide overlap in pairs, so without hidden parts a rule like "not all three in" is impossible here. `plates_on_rods` carries such rules with one hidden loose rod for each rule, for pieces with two places. `universal_box` carries any set of settings with one exchanged key, whose size can grow like $2^n$. The triangle has no hidden part and any number of stops, and its size is polynomial, but it stays with pairs.
- **Four families** of straight slides along the axes do not exist, since space has three axes. Whether slanted directions help is not treated.

## Snug

Snug's example has four stops and lanes, so each plate gets seven stops here. The solids were compared with the mazes at all 343 positions. They fit at exactly the 125 allowed ones. The shortest way from fully out to closed has 42 half steps, which is the published 21 clicks. The design needs a cube of edge 41 with walls two thick. It is a proof of principle and much larger than a good toy.

## Checks

```
python -B lab/crossbar_triangle.py            random tables up to 5 stops or 3 plates a family
python -B lab/crossbar_triangle.py --snug     the 21-click maze
python -B -m unittest lab.test_crossbar_triangle
```

The program builds every solid as a list of whole boxes and compares boxes, so nothing is rounded. It tests the fit at every position or at a random sample, connected parts, slits, and all assembly ways. It also tests the depth limit at $\alpha=3/5,3/4,9/10$, and the route at a quarter gap. Tables with one stud missing or added are noticed. No print has been made.

## Earlier work

No earlier proof of this fit was found in a short search. Mechanisms with studs and channels between pieces that slide in three directions are old, for example [US 6241248](https://patents.google.com/patent/US6241248). The Rune Cube of Kagen Sound and the grooved board burrs, named in the [Flush Cube notes](../../lab/flush-cube/README.md), have mazes between neighboring plates. None of the sources read states a theorem for every table.
