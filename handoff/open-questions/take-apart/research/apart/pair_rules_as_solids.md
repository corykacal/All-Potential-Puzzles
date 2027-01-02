# Pair rules are solids

This note says how a list of rules about pairs of parts becomes a box with parts made of unit cubes.
It is the tool that the other notes on puzzles for taking apart use. First comes what does not work.

## What cannot be had

Put `n` plates one behind the other. For each pair name the relative places that are forbidden. One
would like solids with exactly these collisions, in which every plate can also be lifted out through
the top. For plates that never leave this is possible (below). For plates that leave it is not.

**Five plates.** There are no five connected solids such that

1. each of them can be lifted straight up and out while the other four stay where they are, and
2. any two of them have two cubes, one of each, that stand side by side at the same height.

Proof. Look at the shadows on the floor. If solids `p` and `q` both have a cube over the same floor
square, one of these two cubes is the higher one, and then the solid with the lower one cannot be lifted
straight out. So the five shadows have no square in common. The shadow of a connected solid is a
connected set of floor squares, because two cubes with a common face lie over the same square or over two
squares with a common side. By 2, any two shadows have two squares with a common side. So the grid of
floor squares, in which squares with a common side are joined, contains five disjoint connected sets
of squares, and any two of them are joined. Shrink each set to a point. This turns a drawing in the
plane without crossings into a drawing of five points that are all joined, without crossings. There is no
such drawing (Kuratowski 1930, Wagner 1937). ∎

Condition 2 says that a push to the side by one cube makes `p` and `q` collide. So the rules "no plate
stands one place to the left or right of another at the same height" for five plates are not made by any
solids in which every plate can leave straight up. Four plates are possible by this argument, because
four points can be joined without crossings.

In the picture with pins the reason is simple. A pin from `p` to `q` passes through the layer of a plate
`r` between them. When `r` goes up, the pin moves down as seen from `r`. When `p` goes up, it moves up as
seen from `r`. So `r` must be empty all along this line and falls into two parts.

The way out is to let rules between two plates that leave go through a plate that stays.

## The rules

There are `m` hidden plates, which stay in the box, and `n` loose plates, which can leave. The
window has the places `(x, z)` with `0 ≤ x ≤ X` and `0 ≤ z ≤ H`, where `H ≥ 1`. Choose

* for every plate any set of allowed places in the window. Hidden plates use only heights below `H`;
* for every hidden plate `h` and every other plate `q`, hidden or loose, any set `C(h, q)` of forbidden
  relative places (place of `h`) - (place of `q`).

An arrangement gives a place to each plate that is present. It is legal when all places are allowed and no
forbidden relative place occurs. In a step a group of plates moves by one place along x or z, and the new
arrangement has to be legal. There is one exception. A loose plate may go from height `H` to height
`H + 1`. The pair rules are checked there once more, and then the plate is gone.

One rule is left out. A hidden plate at height 0 cannot hold a plate at height `H + 1`. So relative heights
below `-H` are ignored. This has to be so. The window surrounds the parts at home. A part that holds
another one until it is wholly outside the window must itself reach out of the window at that moment, so it
must stand higher than at home.

## Theorem

For every choice of these rules there is a box of unit cubes, open at the top, and a solid for each plate
such that

1. the box is one connected piece, and so is every plate;
2. for every subset of the plates and all places in the window, the solids share no cube exactly when
   the arrangement is legal;
3. from a legal arrangement, a group of solids can make a step by one cube in one of the six directions
   exactly when the same group can make the same step by the rules. In particular no plate can move along
   y, also when its neighbours are gone. The same plates are gone afterwards, and gone means that all
   their cubes are outside the window, which is the block filled by the box and its inside;
4. the window measures `(2X + 2)(2m + 1)(m + n) + X + 2` by `4(m + n) + 1` by `2H + 2` cubes, and the box
   and all plates at height 0 lie in it;
5. the kit can be put together. Parallel flat cuts divide the box into `m + n + 1` slabs of one piece
   each, and slabs and whole plates can be put in one after the other by straight slides, in every legal
   arrangement.

With `n = 0` this is the closed case: every pair of plates can have every set of forbidden relative
places. A loose rod that runs through all plates is a hidden plate too, so rods need no extra lemma.

## The solids

`N = m + n`. Plates `0..m-1` are the hidden ones. Plate `r` gets four layers: `y = 4r` for its pattern,
`y = 4r + 1` for its sheet, and two layers of the box, `4r + 2` for its maze and `4r + 3` for a wall.

*Zones.* Along x there is a zone for each triple `(h, q, t)` with `h` hidden, `t = 0, 1`, and one zone
for each plate. Zone `k` has its middle at `Wk` with `W = 2X + 2`. Plates move by at most `X` along x. So
cubes of two parts that belong to different zones, and are drawn at most `X` from the middle, never meet.

*Pins.* For every plate `q` after the hidden plate `h` the plate `h` has two pins in the middles of the
zones `(h, q, 0)` and `(h, q, 1)`. Each starts at the sheet of `h`, runs along y at height 0 to the wall
just before `q` and ends in the pattern layer of `q`. The pin with `t = 0` ends at height 0. The pin
with `t = 1` first climbs in the wall layer `4q - 1` and ends at height `H`.

*Patterns.* For a forbidden relative place `(d, e)` of `h` and `q`, the pattern layer of `q` has a cube
at `d` from the middle of the zone. If `-H ≤ e ≤ 0`, it is in zone `(h, q, 1)` at height `H + e`. If
`1 ≤ e < H`, it is in zone `(h, q, 0)` at height `e`.

*Sheets.* The sheet covers all zones. For a hidden plate it has the heights `-H` to `H`, for a loose plate
`0` to `H`. In the zones of pins that pass through plate `r` (from `h < r` to `q > r`) only one row is
left. It is the bottom row of a hidden plate and the top row of a loose plate.

*Foot.* In its own zone plate `r` has one cube in front of the sheet and one behind it, both at height 0.
The one behind, in layer `4r + 2`, is its foot.

*Box.* It fills the block `-X-1 ≤ x ≤ W(2m+1)N`, `-1 ≤ y ≤ 4N - 1`, `-H-1 ≤ z ≤ H` except for this: the
layers `4r` and `4r + 1` are empty between the two end walls and above the floor; both wall layers of `r`
have windows, `X + 1` wide and open upward from height 0, for all pins that pass; and the maze layer is
empty where the foot of `r` may be.

## The proof

*Connected.* Each column of a sheet leads to the row that is never cut, without meeting a slot, and the
row joins everything. Pattern cubes, feet and pins start at the sheet, in zones in which the sheet of this
plate has no slot. In the wall layer `4r + 3` of the box every column leads down to the floor, because a
window is open upward. Each cube of the maze layer has a cube of the wall behind it. The rest is the
floor, the front wall and the two end walls.

*One plate and the box.* At `y = 0` only the foot can meet the box. Everything else lies in the empty
layers, in windows, or above the floor. The foot is free exactly at the allowed places, and above the
box. At height `H + 1` a loose plate has all its cubes above the box. A hidden plate never gets there. If
a plate at an allowed place moves by one along y, either its foot or the cube in front of the sheet
runs into a full wall. These two cubes are never above the box while the plate is present, so this does
not depend on other plates.

*Two plates.* Two loose plates lie in different layers. Let `h` be hidden and `q` a later plate. The
only cubes that can meet are the pins of `h` and the cubes of `q`. Pins to plates before `q` end before
`q`. Pins to plates after `q` pass the sheet of `q` at a relative height from `-H + 1` upward if `q` is
hidden, and at most `H - 1` if `q` is loose. Both lie in the slot. They pass other layers of `q` in zones
that `q` does not use. The tips of the two pins to `q` end in the pattern layer, and there they meet a
cube exactly if the relative place is forbidden. For `t = 1` this covers the relative heights `-H` to `0`
and for `t = 0` the heights `1` to `H - 1`. A lower relative height than `-H` only occurs with `h` at
height 0 and `q` at height `H + 1`, and then the tip is below all cubes of `q`.

*Steps.* After a step every plate is at a place that is at most one away from an allowed place. There the
two facts above decide everything. A present plate at a place in the window has its foot inside the window,
so it is not gone. ∎

*Putting together.* Cut the box by the planes in front of each pattern layer. Start with the front wall.
For `r = 0, 1, ...` put in plate `r` and then the slab with the layers `4r` to `4r + 3`. A hidden plate
comes along y from behind. The pins that are already there pass through its slots, which are open
upward, so also the climbing part of a pin passes. A loose plate is let down from above, one cube behind its
place. Pins pass it at height 0 only and go through its slots, which are open downward. The climbing parts
of the pins are at least one layer further back. At the right height the plate slides forward by one cube,
and only now the tips enter its pattern layer. A slab comes along y from behind. Its windows are open
upward and let all pins pass. ∎

## How to use it

* *A choice of reasons.* "Plate `p` may leave only when all of `A_1` are gone, or all of `A_2`, and so on."
  Take one hidden plate for `p` with a place for every choice and a resting place. At choice `i` it
  clashes with every member of `A_i`. At rest it clashes with `p` in the next place on the way out.
* *Leaving together.* "The members of `g` that are still there leave together through lane `g`." Take one
  hidden plate for `g` with an idle place and three armed places above each other. Armed, it clashes with
  every member of `g` at every relative place except one. So it can be armed only when all present members
  of `g` stand in lane `g` just below the top. Then they form one block with it, and as it goes up by two
  they are all gone in the same step. Idle, it does not let any member of `g` up to the top of the lane.
* *Relative places.* All rules are relative. If the places of two plates differ in such a way that each
  difference comes from one pair of places only, any rule about the two places can be written.

## Status and limits

The Lean proof is being written, in [PairSolids.lean](../../proofs/PairSolids.lean) as `pair_solids`. The
program [pair_solids.py](../../lab/apart/pair_solids.py) builds the solids for random small rules and
compares them with the rules by brute force. The result about five plates is a written proof. Parts slide
by whole cubes and never turn. Thin pins are weak, and the size is for proofs, not for printing. No
earlier result with this statement was found.
