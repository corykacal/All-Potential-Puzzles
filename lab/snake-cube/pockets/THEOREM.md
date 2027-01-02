# Pockets: never stuck, and which boards can always be won

Three facts about the [rules](../README.md#pockets), for boards of any size and shape and up to six pegs.

- **You are never stuck.** If the start can be won, so can every position you can roll into.
- **A bare 2 × 3 block settles it.** If the cube can roll to one over bare cells, the board can be won exactly when no peg is walled off. Which shape lies where, and the first twist, make no difference.
- **2 × 3 is the smallest such shape.** A 2 × 2 block, a corridor and a ring around a post are not enough.

These are facts about the rules. Whether a printed cube tips cleanly and picks up its pegs is a separate question that only a print can answer.

**Words.** The *floor* is every cell without a post. A floor cell is *bare* when no peg lies on it. A *stance* is one of the 24 ways the cube can be turned. Two cells are *joined* if a path of floor cells connects them, pegs or not. A peg that is not joined to the cube is *cut off*.

## A. Never stuck

> If the start can be won in n rolls, then after any k legal rolls the game can still be won, in at most k + n more.

**Proof.** The cube always stands on a bare cell, and bare cells stay bare. So you can roll the whole way back to the start, and the pegs you took stay in the cube. Now play the winning rolls. Each of them was legal with all the pegs on the board. With some pegs gone it is still legal, since a missing peg only turns a guarded cell into a bare one. At the end no peg is left. ∎

So the order of pickups can never ruin a game, and a solver that takes any peg it can get never has to go back.

## B. The room theorem

A **room** is two different bare 2 × 2 blocks that share at least one cell. There are two kinds.

```text
ooo     oo.
ooo     ooo
        .oo
```

> If the cube can roll to a room over bare cells, then the board can be won exactly when no peg is cut off.

**Proof.** A cut-off peg can never be taken, so that direction is clear. For the other, let every peg be joined to the cube.

1. *A lap around a 2 × 2 block pins one corner.* All four rolls tip over edges that end at the center of the block. The corner of the cube that stands there never leaves the board.

   ```text
   +-----+-----+-----+
   |     |     |     |      The cube stands on the middle south cell.
   |     |     |     |      A lap around the left four cells pins its corner A.
   +-----A-----B-----+      A lap around the right four cells pins its corner B.
   |     |cube |     |
   |     |     |     |
   +-----+-----+-----+
   ```

   Back on its cell, the cube has made a third-turn about the long diagonal through that corner.
2. *Two laps give everything.* A and B belong to different diagonals. Third-turns about two different diagonals combine to 12 stances. There cannot be more, because every roll changes the parity of the stance, so half of the 24 never occur on a given cell. At most three laps, 12 rolls, reach any of the 12.
3. *The freedom travels.* Roll to the room, turn there, roll back. So all 12 stances can occur on every bare cell the cube can get to.
4. *Any pocket, any neighbor.* Among those 12 stances, two bring a given pocket down on a given neighboring cell.
5. *The region grows.* Follow a floor path to any peg. The first peg on that path lies beside the bare region, so it can be taken. Its cell is now bare, the room is still there, and one peg fewer remains. Repeat. ∎

Step 3 is all that matters, so the theorem holds for **every** bare region in which all 12 stances occur, with or without a room.

## C. The sharp version

Take the connected bare region around the cube. The number of stances it allows is the same on each of its cells. Call it the **order**. The closed routes from a cell form a subgroup of the 12 even rotations. That group has subgroups of 1, 2, 3, 4 and 12 elements and no others. A third-turn moves every pocket, in two sets of three. A half-turn keeps two pockets where they are and swaps the others in pairs. This gives the second column.

| Order | Pockets one side can bring down on a peg | Smallest region |
| ---: | --- | --- |
| 1 | 1 | one cell, any corridor or tree |
| 2 | 1 or 2 | 10 cells, the 3 × 4 ring |
| 3 | 3 | 4 cells, the 2 × 2 block |
| 4 | 2 | 17 cells, two holes, drawn below |
| **12** | **all 6** | **6 cells, the 2 × 3 block** |

A 2 × 2 block always gives a third-turn, so regions of order 2 or 4 contain none.

**When a peg touches the region on one side only, every shape can be taken there exactly when the order is 12.** With a smaller order at most three pockets can come down there, so at least two of the five loose shapes fail.

### Counterexamples

`@` is the cube with the star down, `P` the peg, `#` a post. In all three the peg is not cut off.

```text
oo.        ooo.        @oooP
@oP        o#o.
           @ooP
2x2 block  ring        corridor
```

- **Block.** Only disc, plus and pinwheel can be taken at `P`. Square and clover cannot.
- **Ring.** A lap around a single post brings the cube back exactly as it was. Only the pinwheel can be taken.
- **Corridor.** Only one pocket ever comes down on `P`. Here it is the star, already full, so no shape can be taken at all.

### Regions without holes

Give the four corners of the cube's cell four colors. When the cube tips over an edge, the two corners on that edge keep their colors and the other two colors swap sides. The colors are the four long diagonals. A hole is a set of other cells that the region surrounds completely, corners included. In a region without holes the order is

- **1** if there is no 2 × 2 block,
- **3** if the centers of all 2 × 2 blocks have one and the same color,
- **12** otherwise. Two blocks that share a cell always differ.

*Why.* Carry the colors along a spanning tree of the region. The unused edges join the blocks and the outside into a second tree, so some block has just one unused edge. A lap around it keeps its center color, so that color also agrees across the unused edge. Count the edge as used and repeat. If all centers have one color, every closed route keeps that diagonal, which leaves only third-turns about it. If two centers differ, step 2 above applies.

Two separate blocks can therefore fail. In the first picture both laps pin the same corner, and eight cells still give only three stances. The other two pictures are the smallest regions with order 4, and with order 12 but no 2 × 2 block.

```text
oo..      oooooo      oooooo
oooo      o..o.o      o.o..o
..oo      oooo.o      o.o..o
          ...ooo      oooooo
order 3   order 4     order 12
```

For two blocks at the ends of a straight corridor of L cells, the order is 12 except when L = 2, 6, 10, … with both blocks on the same side of the corridor, or L = 0, 4, 8, … with the blocks on opposite sides.

### Rings

A ring one cell wide and w × h cells outside has order 3 if both sides are even, order 2 if one is even and the other is 3, 7, 11, …, and order 1 otherwise. One ring alone never gives 12.

### A room is enough, not necessary

A peg that can be entered from two sides may accept every shape with order 3. Here `P` closes a 2 × 3 block, and the two sides offer three different pockets each.

```text
oP
oo
@o
```

Several pegs can also help one another, since not all of them can have a wrong shape. So some boards without a room are still won for every order of the shapes. No formula is claimed for those.

## D. How many rolls

> In a bare region of M cells with a 2 × 3 block, any two stances that parity allows are at most **2M** rolls apart, and a pickup beside the region takes at most **2M** rolls.

**Proof.** Outside the block there are M − 6 cells, so getting to it takes at most M − 6 rolls and getting from it to the target takes at most M − 6. Inside the block, 12 rolls are enough for any change. That makes 2M. For a pickup two stances will do, half a turn apart. Inside the block, one of two such stances can be had in 11 rolls. Add the final roll. ∎

The first bound is exact: a block with a straight corridor attains it. With N joined floor cells and k pegs, the whole game takes at most k(2N − k − 1) rolls. An open 4 × 4 board with five pegs gives 130, far above real solutions. Use it as a cap, not as an estimate.

## E. What the generator may use

1. Flood the floor from the star. If a peg is cut off, reject the board.
2. Flood the bare cells from the star. If two different 2 × 2 blocks in the flood share a cell, **the board can be won for every order of the shapes and all four twists. No check is needed.**
3. Otherwise test it greedily. Take any peg that can be had, flood again, never go back. By A this test is exact. It needs at most one flood per peg, over at most 12 stances per cell.
4. The shortest solution still needs the full solver. During play no dead-end warning is needed.

How often each case occurs on random 4 × 4 boards with five pegs, in percent, 300 boards per column:

| Posts | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Room at the start, always won | 46 | 22 | 10 | 5 | 0 | 0 | 0 |
| No room, still won for every order | 28 | 37 | 22 | 14 | 6 | 2 | 0 |
| Depends on which shape lies where | 26 | 41 | 67 | 68 | 60 | 38 | 19 |
| No peg cut off, lost for every order | 0 | 0 | 0 | 7 | 14 | 22 | 19 |
| A peg is cut off | 0 | 0 | 1 | 6 | 19 | 38 | 63 |

**Rooms belong to easy boards.** Of 24 boards made by `pockets.js` over its four levels, as it stood at the time of writing, only 2 had a room at the start. For boards with posts, expect to use step 3.

## What was checked, and how

| Claim | Lean | Script | In words |
| --- | --- | --- | --- |
| A, with k + n | every board | 4,000 random boards, all 2.4 million positions | yes |
| B, for rooms and for any region with order 12 | every board | rooms: the same boards, and by the greedy test all 3 × 3 layouts with every order of the shapes | yes |
| At most 2D + 12 rolls per peg, if the cube and all pegs are within D steps of a cell shared by the two blocks | every board | the same boards | no |
| 2M and k(2N − k − 1) | no | all regions to 9 cells, corridors to M = 18, the random boards | yes |
| Block and ring counterexamples | those two boards | yes | yes |
| Orders 1, 2, 3, 4, 12 and pockets per side | no | all 50,148 regions to 10 cells. Order 4 only on its 17-cell example | yes |
| One-sided pegs need order 12 | no | 9,988 boards, regions to 7 cells | yes |
| Smallest regions | no | all regions to 10 cells, and with `--deep` all regions without a 2 × 2 block to 18 cells | no |
| Color rule without holes | no | all such regions to 10 cells | yes |
| Rings and straight corridors | no | rings to 14 × 14, corridors to L = 20 | no |

The two main statements as Lean accepted them:

```lean
theorem never_stuck {k n : Nat} {s t : State} (F : Fair floor s) (win : WinsIn floor n s)
    (h : Play floor k s t) : WinsIn floor (k + n) t

theorem block_theorem {s : State} (F : Fair floor s) (x y w h : Int)
    (size : (w = 3 ∧ h = 2) ∨ (w = 2 ∧ h = 3))
    (bare : ∀ i j : Int, 0 ≤ i → i < w → 0 ≤ j → j < h → Bare floor s.pegs (x + i, y + j))
    (near : Joined (Bare floor s.pegs) s.pos (x, y)) :
    CanWin floor s ↔ ∀ g ∈ s.pegs, Joined floor s.pos g.cell
```

`Fair` says that the set-up is legal: the cube stands on a bare cell, and the pegs have different cells, different shapes and empty pockets waiting for them. `room_theorem` says the same for both kinds of room, `turning_theorem` for every region in which all 12 stances occur.

[Pockets.lean](../../../proofs/Pockets.lean) needs only core Lean 4.12.0 and has no `sorry`. Its last lines print the axioms: `propext`, `Quot.sound` and, for B, `Classical.choice`. The board there is any predicate on ℤ × ℤ, so infinite boards are included, and the pegs are any finite list with different cells and different shapes.

[check_theorem.py](check_theorem.py) has its own exact solver over cell, stance and pegs left, which knows nothing of the theorem. In a separate one-time comparison it gave the same shortest solutions as `pockets.js` on 24 boards with all four twists.

```sh
lean ../../../proofs/Pockets.lean        # under a minute
python3 -B check_theorem.py              # about half a minute
python3 -B check_theorem.py --deep       # about a minute, needs g++
```

## Prior work

The parity of rolls and the 12 stances per cell are standard and already used in [rolling_mission](../../../research/puzzles/rolling_mission.md). Short web searches found these relatives.

- Simon Tatham's [Cube](https://www.chiark.greenend.org.uk/~sgtatham/puzzles/doc/cube.html) rolls a cube to gather six blue squares. Any face can take any square and can lose it again.
- De Biasi, [Rolling a Cube can be Tricky](https://www.nearly42.org/vdisk/cstheory/rollingcubenpc3.pdf), shows that rolling a die over a labeled board with blocked cells and no free cells is NP-complete. Here it is easy to decide whether a board can be won, because a cell is free for good once its peg is gone.
- Holzer and Jakobi, [On the complexity of rolling block and Alice mazes](https://jlupub.ub.uni-giessen.de/bitstream/jlupub/7581/1/Ifig_report1202.pdf), Theorem 3, note that mazes for a rolling cube without labels are trivial. Here the faces matter.
- Baes and others, [Rolling Polyhedra on Tessellations](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FUN.2022.6), study which part of the plane a rolling polyhedron can reach. Only the abstract was read.
- [Path planning for the Platonic solids on prescribed grids by edge-rolling](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC8171926/) treats open grids without obstacles.

None of these states the room theorem or the table of orders in the parts that were read. They were skimmed, not studied, so this is weak evidence. No priority is claimed.
