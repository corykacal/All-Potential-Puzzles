# Putting parts into a box

A packing puzzle gives the player a box with an opening and loose parts. All parts must end inside. Parts are finite sets of unit cubes that slide by whole cells and never turn. Several parts may move together in one step. A part outside is never in the way.

This note is a draft without a second reading. Lean accepts Section 1, the last push, the full columns and the enough-half of Theorem 8 ([PuttingIn.lean](../../proofs/PuttingIn.lean)). The other proofs are written.

## 1. Taking a part out again never helps

A *packing* H gives every part a place inside. For a set S of parts let H|S be the partial packing in which the parts of S are at their places and all others are outside. A play is *inward* if no part goes from inside to outside in it.

**Theorem 1.** If some play leads from the empty box to H, then for every set S of parts an inward play leads from the empty box to H|S, with at most as many steps. So whoever plays perfectly never takes a part out, and every partial packing of H can be built.

*Proof.* Run the play backwards from H to the empty box. At each time keep only the parts of S that have not yet been outside, and put all others outside. A legal step stays legal when parts are sent outside, so this is a legal play. It starts at H|S, ends with the empty box and no part comes back in. Run it backwards again.

**Theorem 2.** Call S *alive* for H if an inward play leads from H|S to H. The alive sets contain the full set and are closed under intersection. They contain the empty set exactly when H can be packed at all.

*Proof.* Let S and T be alive. Run both plays backwards, so parts only leave. From H play to H|S. In the play from H to H|T put the parts outside S outside. This leads from H|S to H|(S and T), and parts only leave.

**Theorem 3 (dead ends).** Suppose H can be packed. Then each of the 2^n partial packings H|S can be built, and the dead ends among them are exactly the sets that are not alive. A part has to come out again before H can be finished from such a set.

**Theorem 4 (safe puzzles).** Every partial packing of H is alive exactly when every single part can be the last one, that is, when all parts but p form an alive set for every p. So n tests replace 2^n.

*Proof.* Every set of parts is the intersection of sets that miss one part each. Use Theorem 2.

**Corollary.** If a packing is not safe, then at least one in n of the n! orders of putting in the parts one at a time fails, namely every order that ends with the bad part. This is sharp: let p be the only part that cannot be last, and let it be free as soon as any other part is out.

**Several final packings.** Each packing has its own alive family, closed under intersection. Two packings that can be changed into each other with all parts inside have the same family. A set of parts is alive for the puzzle if it is alive for one of the packings. Such unions need not be closed under intersection. As names of sets, every family that contains the full set is such a union, since {S, all parts} is closed under intersection for every S.

## 2. Filled boxes

The box is a grid box without hollow space, closed at the bottom and at the sides. The opening is a set W of columns at the top. The full packing fills it.

**Theorem 5 (the last push is straight).** Every solution ends with a step straight down of a group G. Nothing outside G lies above a cube of G and all columns of G belong to W. The same group could have been pushed in from any height in one straight push while all other parts stay at their places.

*Proof.* Run the last step backwards. In a step sideways or down, follow a cube of the moving group in the direction of the step to the last cube of the group in that line. The next cell is filled by a resting part or by the wall. So the step goes up. A cube of the group then has only cubes of the group above it, up to the opening. Raising G by any height puts each cube of G at a place above, in its own column, where there were only cubes of G.

**Theorem 6 (last in with the others at rest).** In a filled box with a fully open top every single part can be pushed in last, with all others at their places, exactly when every part is a union of full columns. Such a puzzle is a flat puzzle.

*Proof.* Theorem 5 for the group {p} says that nothing lies above p, for every p. So all cubes of a column belong to one part. The converse is clear.

**The others may also step aside.** Then more is possible. Take a box 2 by 1 by 2 with cube p below cube q and a standing domino r beside them. All three parts can be last. For p, start with q and r inside and p outside. Lift r by one, so that it still reaches into the box. Let q down, move r over q, bring p down in the other column, move r ... in short, run this list backwards: r up 1, p right, q down 1, r left, p up and away, r right, q up 1, r down 1. So this filled box is safe although q lies above p. A part that sticks out of the opening still counts as inside here.

**Straight orders.** With straight pushes only, parts can go in one at a time exactly in the orders that respect "lies below in some column".

## 3. Plain blocks and the size of the opening

Blocks are rectangular. The box is W by D by H and the opening is a rectangle w by d in the top. A block is *admissible* if it fits through the opening.

**Theorem 7 (open top).** With a fully open top every arrangement of n disjoint blocks is packed with n straight pushes, in the order of the heights of their bottoms.

*Proof.* If block q is in the way of p going up, the bottom of q is at least as high as the top of p. So q has the higher bottom and comes later.

**Theorem 8 (exact size of the opening).** Let the box have width W, depth D and height H, and let the opening be [a, a+w) by [b, b+d) in the top. Every arrangement of disjoint admissible blocks can be packed exactly when both of these hold.

1. In each of the two directions the opening touches a wall or is one cell wide.
2. H = 1, or w = 1, or d = 1, or w = W, or d = D.

In that case three straight moves for each block are enough.

*Proof that the conditions are enough.* It is enough to find a block that can leave with at most three straight moves while all others rest. Then repeat.

(a) *A slot: w = W and the opening touches the wall at y = 0.* Call a block near if it starts at a depth less than d. If no block is near, the block that starts at the least depth slides to depth 0 and up. Otherwise let p be the near block with the highest bottom. Let p slide toward the wall until it lies under the opening, and then up. What could stop it on the way up starts at a depth less than d and has a higher bottom than p, so there is no such block. What could stop it in the slide is a block q beside p, at the same height in part, that ends where p starts or earlier. So q lies under the opening. A block that stops q on the way up would be near and would start at or above the top of q, which is higher than the bottom of p. There is none. So q goes straight up. At most two moves.

(b) *w = 1.* All blocks are one cell wide and lie in slices. Empty the slice of the opening with (a), or straight up in the order of heights if also d = 1. The other slices follow from near to far. Each block slides along the width into the empty slice and goes on as before. At most three moves.

(c) *w = W and d = 1.* As (b) with the two directions exchanged.

(d) *H = 1 and the opening lies in a corner.* Use Lemma 9. The block p found there slides to the first wall, then to the second, then up.

*Proof that they are needed.* If 0 < b, b + d < D and d > 1, fill the box with blocks on [b-1, b+d-1) and [b+d-1, b+d+1) in depth, one cell wide and high, and with unit cubes at the other depths. No block lies under the opening and the box is full, so nothing moves.

If 1 holds and 2 fails, the opening lies in a corner, say a = b = 0, and 2 <= w < W, 2 <= d < D, H >= 2. Leave the corner cell (0, 0, H-1) empty. Place

* A on x = 0, y in [0, 2), z = H-2,
* B on x in [0, w), y in [1, d+1), z = H-1,
* E on x in [1, w+1), y = 0, z in [H-2, H),

and unit cubes in all other cells. In the top layer all cells under the opening belong to B or E or are empty, and B and E reach beyond it. So nothing leaves. A moving group has to push a cube into the one empty cell. From below this is A, which carries B against the roof. From y = 1 it is B, which pushes E against the wall. From x = 1 it is E, which pushes A against the wall. So nothing moves at all.

**Lemma 9 (free corner).** Among finitely many disjoint rectangles in the plane there is one, p, such that no other rectangle q has both its left end left of the right end of p and its lower end below the upper end of p.

*Proof.* Say that q blocks p if it has both properties. Start with p of least left end. Every blocker q of p then overlaps p from left to right, so it lies below p. Keep the property "every blocker of p lies below p". If p has a blocker, let p' be the one with least left end. Let q block p'. If q starts before the right end of p then q blocks p too, since p' lies below p. Hence q does not start left of p'. Otherwise q starts at or after the right end of p, which is right of the start of p'. In both cases q and p' overlap from left to right and q lies below p'. So the property holds for p', which lies lower than p. This ends after finitely many steps.

The lemma fails in space: three dominoes in a cube of side two, one in each direction, block each other in a ring.

**Check by program.** `lab/apart/packing.cpp` lists all ways to fill small boxes with blocks and empties them. The counts of arrangements that cannot be packed are 0 in every case allowed by Theorem 8. For a box 3 by 3 by 2 with a 2 by 2 opening in the corner 83 of 182624 fillings cannot be packed.
