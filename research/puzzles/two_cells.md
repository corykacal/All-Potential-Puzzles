# Two Cells

Can you return every piece to its starting footprint with just the domino upside down? On the right board you can. On the left board you can turn over any pair of marked pieces, yet you can never turn over just one. **The boards differ in only two cells.**

## 1. Player rules

Use the seven Ferry pieces on a fixed 5 × 5 tray. D is the domino, A the straight tromino, B the bent tromino, L, O and T the corresponding tetrominoes, and P the pentomino. Put a dot on one face of each of **D, A and O**. Use flat parts that work on either face. All dots start up.

~~~text
Left       Right
PPOOA      PPOOA
PPOOA      PPOOA
PTBBA      PTBBA
DTTBL      TTTBL
DTLLL      DDLLL
~~~

1. Lift any one piece.
2. While it is out, slide one remaining piece at a time by one cell horizontally or vertically. You may make as many slides as needed. All pieces in the tray must stay flat, within bounds, and keep their orientations.
3. Return the lifted piece to fill the empty cells. Its new set of cells must differ from the one it left. Partial overlap is fine. If it carries a dot, turn it over exactly once. Otherwise either face may be up. You may rotate the lifted piece.
4. Repeat from the full tray. You may lift the same piece again on the next turn.

Restore the starting letters in **every** cell, with exactly the requested dots down. A lift, one unit slide and a return each cost one action. Reorienting the lifted piece is included in its return. Try DO on the left, O on the right, then D on both. Keep the tray fixed. Turning the whole board over is outside the rules.

The different-footprint rule is essential. Without it, a lift and immediate return can flip a dot in place. The dots record a rule players enforce. The kit needs no latch or extra part. Physical handling and printed clearances remain untested.

## 2. Results and route notation

The following minima come from exhaustive search of the grid rules. The second half of this note explains how to reproduce them.

| Dots down on return | Left | Right |
|---|---:|---:|
| None | 0 | 0 |
| D | Impossible | 67 |
| A | Impossible | 32 |
| O | Impossible | 24 |
| DA | 45 | 73 |
| DO | 29 | 61 |
| AO | 46 | 38 |
| DAO | Impossible | 67 |

In `P[DuDu]`, lift P, move D up twice, then return P. The lowercase letters `u d l r` refer to the diagrams as printed. Every uppercase letter inside the brackets identifies one piece for one slide. At the end of a bracket the empty cells determine the returning footprint.

## 3. Why the left board has a parity lock

From the left start there are just five full layouts reachable when we ignore the dots. They form a chain. Each row below gives the complete board and **all choices of lifted piece** that lead to the next row. Each bracket shows a shortest realization of that choice. Reverse a bracket by keeping the outer letter, reversing the inner pairs and inverting each direction.

~~~text
0  PPOOA/PPOOA/PTBBA/DTTBL/DTLLL    P[DuDuDuOlTlBlLlAdAd]    11
1  DOOPP/DOOPP/TBBPA/TTBLA/TLLLA    D[Ol] or O[DrDr]          3 or 4
2  OODPP/OODPP/TBBPA/TTBLA/TLLLA    P[DrDr]                   4
3  OOPPD/OOPPD/TBBPA/TTBLA/TLLLA    D[AuAu] or A[DdDdDd]      4 or 5
4  OOPPA/OOPPA/TBBPA/TTBLD/TLLLD    end
~~~

Completeness of the chain is a finite enumeration claim, checked as in section 5. Given the chain, the rest follows by hand.

Every closed walk crosses each link evenly often. Only the links 1–2 and 3–4 change a dot, and each such traversal changes exactly one. Thus the total number of dots down on return is even. Crossing 1–2 one way with D and back with O changes DO. The analogous round trip on 3–4 changes DA. Together these generate AO as well.

To change O, the 1–2 link must use both alternatives an odd number of times, costing at least 7. To change A, the 3–4 link similarly costs at least 9. Entering and leaving the chain costs 22. Reaching 3–4 and returning adds 8 on 2–3. To reach 3–4 without changing O, cross 1–2 twice with D for 6. These bounds are attained by walking straight out and back, choosing the indicated alternatives. The totals are 29 for DO, 45 for DA and 46 for AO.

## 4. Why two changed cells release the lock

The right start has 57 reachable full layouts before accounting for dots. These three closed walks can change the dots independently. They also give upper bounds for the three singleton costs.

~~~text
D    O[BuBuTrTuDuLlLl] A[BrBd] P[AlAlBuTrDuDuDr] T[DrDdDr]
     D[Ou] O[DuDu] T[DlDuDl] P[DlDdDdTlBdArAr] A[BuBl]
     O[LrDrLrDr] O[DlDlDdTdBdTlBd]

A    O[BuBuTrTuDuLlLl] A[BrBd] A[BuTrPr] A[PlTlBl] O[LrLrDdTdBdTlBd]

O    O[BuBuTrTuDuDrDr] O[DlDlLlLl] O[LrLrDdTdBdTlBd]
~~~

The optimal compound routes can share work. In particular DAO costs the same as D alone. Here are shortest witnesses.

~~~text
DA   O[BuBuTrTuDuDrDr] A[BrBd] O[DlDlLlLl] P[AlAlBuTrDuDuDr]
     T[DrDdDr] D[Ou] O[DuDu] T[DlDuDl] P[DlDdDdTlBdArAr]
     A[BuTrPr] A[PlTlBl] O[LrLrDdTdBdTlBd]

DO   O[BuBuTrTuDuLlLl] A[BrBd] P[AlAlBuTrDuDuDr] T[DrDdDr]
     D[Ou] O[DuDu] T[DlDuDl] P[DlDdDdTlBdArAr] A[BuBl]
     O[LrLrDdTdBdTlBd]

AO   O[BuBuTrTuDuLlLl] A[BrBd] A[BuTrPr] A[PlTlBl]
     O[LrDrLrDr] O[DlDlDdTdBdTlBd]

DAO  O[BuBuTrTuDuLlLl] A[BrBd] P[AlAlBuTrDuDuDr] T[DrDdDr]
     D[Ou] O[DuDu] T[DlDuDl] P[DlDdDdTlBdArAr] A[BuTrPr]
     A[PlTlBl] O[LrLrDdTdBdTlBd]
~~~

## 5. Reproduce the finite search

**Packing census.** Generate all translations of all eight square symmetries of each tile, deduplicating coincident footprints. In D, A, B, L, O, T, P order there are 40, 30, 64, 96, 16, 48 and 96 placements. Choose exactly one per piece with no overlap. Their areas sum to 25, so they cover the board. This is an [exact cover problem](https://arxiv.org/abs/cs/0011047). There are 5,120 full labeled boards, or 640 classes under rotations and reflections of the entire setup. Keep fixed coordinates while playing.

**Weighted graph.** For every full board and each possible lift, search all arrangements of the six remaining tiles by breadth-first search. A translation is legal when every destination cell is empty or belongs to the moving tile. Whenever the empty cells form the lifted tile in a new footprint, record the resulting full board, lifted tile and least number of slides plus two. Continue searching even past possible returns. The full graph has 12,704 directed records, counting different lifted pieces separately. Every record has a reverse. Carry three bits, toggling the bit for a lifted D, A or O. Search by increasing total cost on these augmented full boards. Longer routes with identical endpoints and lifted tile can be discarded because no slide changes a bit.

**Unit-action cross-check.** Independently search at unit cost using the 25 cell letters and three bits. While a piece is out, remember its identity and its original footprint. A return is legal exactly when the blank cells match an allowed new footprint. Toggle the corresponding bit on return. Complete breadth-first searches from the two layouts visit 1,184 and 26,712 states respectively, counting both full and in-hand states. The first visit to each full target gives the reported minimum. Exhausting the component rules out the missing targets. Both approaches yielded the same table in memory. No printer test or formal proof assistant check is implied.

## 6. How to search for more pairs

Give each graph edge a three-bit label recording the dot it toggles, or zero. The bitwise exclusive-or of labels along a route gives its net face change. This applies the idea behind [signed graph balance](https://people.math.binghamton.edu/zaslav/Oldcourses/510.S18/npc.pdf) to three independent marks.

In each connected component choose a spanning tree. Let `b(v)` be the exclusive-or from its root to v. For each edge from u to v with label e, form `b(u) XOR e XOR b(v)`. These vectors generate exactly the achievable changes on closed walks. Each is realized by going out along the tree, traversing the edge, then returning along the tree. Conversely, summing these vectors around a closed walk cancels every tree term. Changing the base board within a component leaves this set unchanged, since a trip to the root and back cancels itself.

| Number of achievable masks, including zero | Full boards |
|---:|---:|
| 1 | 2,168 |
| 2 | 928 |
| 4 | 400 |
| 8 | 1,624 |

Compare boards whose exact set is `{none, DA, DO, AO}` with boards admitting all eight masks. Count unequal letters cell by cell. A one-cell change cannot preserve the tile areas. Exactly eight ordered left-to-right pairs attain two changed cells, all images of the pair in section 1 under the same square symmetry on both boards. This uniqueness claim is specific to the kit, marks, movement rules and two requested sets.

Packing followed by sliding has precedent in [Detour, IPP 2022 entry 11](https://puzzleworld.org/DesignCompetition/2022/IDC22Guide.pdf#page=11). The search here asks a different question about the face changes induced by returning to the same packing. See [Search design](../background/search_design.md) for the more general method.
