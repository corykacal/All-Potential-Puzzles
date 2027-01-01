# Ferry Relay · Transform one packing into another

**A single P silhouette specifies each end.** The start clue accepts 13 packings. The finish clue accepts 21. Exactly one pair connects. The minimum is **68 actions** across 13 turns. This pair attains the largest finite minimum found across all pairs of full packings for this kit and these rules.

## Pieces and play

Use a 5 × 5 square tray and one each of the seven pieces below. Rows run from top to bottom. A slash separates rows, a hash marks material and a dot marks empty space. The examples fix the shapes. Any rotation or reflection is allowed when placing a loose piece.

| Piece | Example footprint | Cells | Distinct placements in the tray |
|---|---|---:|---:|
| D, domino | `##` | 2 | 40 |
| A, straight tromino | `###` | 3 | 30 |
| B, bent tromino | `##/.#` | 3 | 64 |
| L, long L | `###/..#` | 4 | 96 |
| O, square | `##/##` | 4 | 16 |
| T, tee | `###/.#.` | 4 | 48 |
| P, key | `##/##/.#` | 5 | 96 |

Begin fully packed with P covering the start clue. Choosing the initial packing is part of the puzzle and costs nothing. End fully packed with P covering the finish clue. No other positions are specified. Fix the tray orientation throughout.

```text
Start P   Finish P
..P..     .....
.PP..     ..PP.
.PP..     .PPP.
.....     .....
.....     .....
```

A turn begins by lifting **any one** piece. While it is out, slide the others one at a time. Each slide translates one piece by one grid cell horizontally or vertically inside the tray, without overlap. No turning or flipping a piece inside the tray. Return the lifted piece into the entire vacancy, allowing a rotation or flip. Complete that return before lifting another piece.

A lift, a unit slide and a return each cost one action. Reorienting the loose piece costs nothing. A three-cell straight push counts as three slides. A legal move between adjacent grid placements can be realized by straight translation of ideal unit-square tiles because the swept area is contained in the union of the two placements. Other continuous moves, diagonal motion and simultaneous pushes are outside the rules. The tray alone does not prevent them.

## How to reconstruct the search

1. Generate every rotation and reflection of each shape, translate it into the board, and deduplicate by occupied cells. A placement selects one piece and the cells it covers. Enumerate exact covers of the seven piece columns and 25 cell columns by these 390 placement rows. There are **5,120 full packings** with the board axes fixed. No board symmetries were divided out. The placement encoding follows [Donald Knuth, *Dancing Links*, p. 3](https://arxiv.org/pdf/cs/0011047#page=3).
2. For the action graph store the occupied cells of each labeled piece in order D, A, B, L, O, T, P. Use an empty set for a lifted piece. From a full board, allow seven lifts. From a partial board, allow each legal unit translation or the return of the absent piece if its footprint can equal the vacancy. This exhausts the rulebook. Every action has its reverse.
3. Start a breadth-first search from all 13 full packings with the first P silhouette. Keep the first distance assigned to each state. Count shortest paths by adding counts only along edges from layer i to layer i+1. Repeat from the 21 finishes. These two searches isolate the unique connected pair. Distances lower-bound every path because an edge can increase the source distance by at most one. The witness below attains the bound.
4. Independently, hold the lifted piece identity fixed and partition the six-piece boards into translation components. Within each component connect all distinct full packings that can be restored, recording the piece and shortest slide count. A full turn costs that count plus two. A turn between the same endpoints can always use the shortest such slide sequence. Conversely each compressed edge expands to a legal turn. Loops returning to the same packing cannot improve these nonnegative distances. This gives a second test of the optimum.

### Search totals

| Starting set | Reachable states | Full packings reached | Undirected action edges | Opposite clue packings reached | First opposite clue |
|---|---:|---:|---:|---:|---:|
| All 13 starts | 3,863 | 80 | 4,929 | 1 | 68 |
| All 21 finishes | 4,654 | 97 | 5,923 | 1 | 68 |
| Winning start only | 3,150 | 62 | 4,049 | 1 | 68 |

The compressed search visited 196,856 distinct partial states across all possible lifts from full boards and their translation closures. It produced 12,768 directed turn transitions between distinct packings. Every recorded transition replayed legally and had a reverse for the same piece with equal slide distance and equal shortest-slide multiplicity. The 5,120 full boards split into 1,952 components, including 1,224 singleton boards. The largest component has 62 full boards.

All-source searches on this graph gave a maximum finite turn distance of 13 and a maximum finite action distance of 68. There were 79,552 ordered reachable full-board pairs including identity pairs. These extrema apply to this specific kit and cost model. They say nothing about universal puzzle difficulty.

### Where the 68 comes from

- Ignoring slide cost, every winning route needs at least **13 turns**. There are 13 shortest turn sequences when each transition records the lifted piece and endpoint packing.
- Ignoring lift and return cost, at least **42 slides** are necessary even if additional turns are allowed.
- The witness attains both minima together. Therefore 2 × 13 + 42 = **68**. Four shortest sequences of labeled turn transitions expand into 16 shortest action sequences. The count ignores equivalent ways to handle a loose piece.
- Forbidding flips of L alone breaks connectivity. Forbidding flips of P alone also breaks it. P changes handedness between clues. L has the same handedness at the winning endpoints, yet it must temporarily reverse. Both pieces must be usable on both faces.

## Spoiler · A complete witness

The only connecting pair is shown here.

```text
Start     Finish
LLPAD     ADLLL
LPPAD     ADPPL
LPPAT     APPPT
OOBTT     OOBTT
OOBBT     OOBBT
```

For each row lift the indicated piece, perform the slides, and return it to match the resulting board. Each two-letter token names a piece followed by U, D, L or R for up, down, left or right. For example, `LL` means slide the L left and `DD` means slide the domino down. The flip column marks a necessary change of handedness relative to the lifted footprint. Rotations are read from the board.

| Turn | Lift | Slides in order | Flip | Board after return | Actions so far |
|---:|---|---|---|---|---:|
| 1 | A | `PR LR` | no | `ALLPD/ALPPD/ALPPT/OOBTT/OOBBT` | 4 |
| 2 | P | `DL DD DL` | no | `ALLPP/ALDPP/ALDPT/OOBTT/OOBBT` | 9 |
| 3 | A | `LL DL` | no | `LLAPP/LDAPP/LDAPT/OOBTT/OOBBT` | 13 |
| 4 | L | `DU` | yes | `LDAPP/LDAPP/LLAPT/OOBTT/OOBBT` | 16 |
| 5 | P | `TU BR AD AD` | yes | `LDPPP/LDPPT/LLATT/OOABT/OOABB` | 22 |
| 6 | A | `BL BU` | no | `LDPPP/LDPPT/LLBTT/OOBBT/OOAAA` | 26 |
| 7 | D | `PL TU BR` | no | `LPPPT/LPPTT/LLDBT/OODBB/OOAAA` | 31 |
| 8 | A | `DD BD TD PR LR` | no | `ALPPP/ALPPT/ALLTT/OODBT/OODBB` | 38 |
| 9 | D | `OR AD AD` | no | `DLPPP/DLPPT/ALLTT/AOOBT/AOOBB` | 43 |
| 10 | L | `DR AU AU OL` | no | `ADPPP/ADPPT/ALLTT/OOLBT/OOLBB` | 49 |
| 11 | P | `DR DR LU LU BL TD DR LR` | no | `APLLD/APPLD/APPLT/OOBTT/OOBBT` | 59 |
| 12 | L | `DL DD` | yes | `APLLL/APPDL/APPDT/OOBTT/OOBBT` | 63 |
| 13 | P | `DL DL DU` | no | `ADLLL/ADPPL/APPPT/OOBTT/OOBBT` | 68 |

## Control case · Original Ferry

For the simpler challenge, remove P once and hold it out. The remaining pieces retain their orientations. With origin at the upper left and x increasing rightward, start P at {(2,0),(3,0),(2,1),(3,1),(3,2)}. Its destination is {(0,2),(0,3),(1,3),(0,4),(1,4)}.

There are 66 initial packings and 178 final packings. Exactly one start reaches a finish. Its translation component contains 61 states and five shortest slide sequences. The initial board is `OOPPA/OOPPA/LLTPA/LDTTB/LDTBB`. After removing P, the sequence below reaches `DLLOO/DLTOO/.LTTA/..TBA/..BBA`, where dots mark the destination.

```text
OR OR LU LU DL TL BL AD AD OR TU TR LR DU DU DU
```

The original count is **16 slides**. Charging the initial lift and final return as in Ferry Relay would give 18 actions. The longer puzzle changes both the clues and the allowed turns.
