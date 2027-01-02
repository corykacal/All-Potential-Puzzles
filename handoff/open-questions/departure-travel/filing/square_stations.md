# Filing text for the station count with vanishing cup products

Files: `research/boards/square_stations.md`, `proofs/SquareStations.lean`, `lab/test_square_stations.py`.

## research/open_questions.md

The row "Minimum stations when cup products are short" is answered as posed. Replace it, in the same section, by this row.

```
| [Minimum stations beyond dimension four](boards/square_stations.md) | For simply connected finite types of dimension at most four the count is three, four or five, decided by torsion in the second homology and by Pontryagin squares. The suspension of projective three-space has no cup products and needs five. In higher dimensions spaces of category two can need as many stations as the dimension allows. | (C) Decide the three-sphere with a seven-cell attached by a class of order three, where the count lies between five and eight and no degree-two class exists. Find which operations on degree-three classes vanish on five and six stations. Separately decide six or seven for the suspension of projective five-space. |
```

## research/boards/station_gap.md

Replace the last sentence, "The general gap between category and dimension remains open here when cup products are short.", by

```
When cup products vanish the count can still be larger than this bound. [Pontryagin and Steenrod squares](square_stations.md) give the exact rule through dimension four.
```

## research/families.csv

Two rows, next to `station_gap`.

```
square_stations,Station count when all cup products vanish,boards/square_stations.md,Theorem 2,motion,ideal face atlas with switch missions,transfer a diagram to a board,single and paired stations,minimize stations for a required whole type,station count,proof,three four or five stations exactly for simply connected types through dimension four and dimension plus one for suspensions of projective spaces of dimension a power of two,arbitrary pair missions and homotopy type only with dimension five open beyond examples,station_gap face_three atlas_cover square_stations_lean
square_stations_lean,Nonzero square cochains on explicit colored cycles in Lean,../proofs/SquareStations.lean,theorem pontryagin_survives,abstract,colored cells of two suspended projective spaces,restrict to fewer stations,cell words,evaluate a square on a cycle,cells,lean,the Pontryagin cochain is two modulo four on five stations and a Steenrod square is odd on six,finite evaluations only with boards homotopy types and the lower bound in the note,square_stations
```

## index/lean.csv

One row, in alphabetical place.

```
SquareStations,pontryagin_survives steenrod_survives models_closed,On an explicit five-station cell model the Pontryagin square of a degree-two class is two modulo four on a cycle where its ordinary square is even and on a six-station model a Steenrod square is odd; only these finite evaluations are covered,,bound
```

## index/known.md

Under "Shapes made by mechanisms".

```
### quadratic_group
- cite: Eilenberg and Mac Lane, On the groups H(Π,n), II, Theorem 21.1, quoted as Proposition 1.1 of https://arxiv.org/abs/2007.11177. Whitehead, A certain exact sequence, Annals of Mathematics 52 (1950), restated as Theorem 2.2 of https://arxiv.org/abs/1802.09867
- says: The fourth integral homology of K(A,2) is the quadratic group of A, and simply connected four-dimensional complexes are classified by their homology with one map into this group.
- gives: The full list of degree-four operations on degree-two classes. With it the station count is exact through dimension four. It says nothing about boards or stations.
- for: bound
- read: secondary, the two restatements
- where: research/boards/square_stations.md
```

## index/dead_ends.md

```
### cup_products_count_stations
- tried: Read the number of stations off the longest nonzero cup product, or off the number of contractible pieces that cover the space.
- why: The suspension of projective three-space has no cup products and is covered by two contractible pieces, yet it needs five stations. Suspensions of larger projective spaces need arbitrarily many. Testing for a suspension does not help, since every simply connected four-complex without cup products is one.
- where: research/boards/square_stations.md
- instead: All cohomology operations on degree-two classes, which must vanish from degree m on with m stations. In dimension four this means Pontryagin squares.
- for: bound
```

## research/README.md

After the row "How many stations realize higher sphere products?".

```
| How many stations are needed when no cup product survives? | [Exact rule through dimension four](boards/square_stations.md) · [Checks](../lab/test_square_stations.py) · [Lean evaluations](../proofs/SquareStations.lean) |
```

`index/theorems.md` needs no entry, since this result does not serve a step of the universal goal.
