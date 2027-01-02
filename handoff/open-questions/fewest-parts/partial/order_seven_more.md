# Order seven with more vertices

The open row about 9 vertices, 34 edges and 25 triangles is settled in [seven_excess.md](../research/spaces/seven_excess.md). A separate proof and a separate program agree.

**Second check (computed).** A program that grows patches triangle by triangle, for any genus, gives for seven extra incidences:

| Vertices | Edges | Triangles | Supports |
|---|---|---|---|
| 9 | 34 | 25 | none |
| 10 | 37 | 27 | none |
| 10 | 40 | 29 | none |
| 11 | 37 | 27 | exist |
| 10 | 43 | 31 | search not finished |

The least numbers of ordinary edges per patch are (10,10,10) or (9,10,8), as in the proof by hand.

## Next

Finish 10 vertices with 43 edges and 31 triangles, then excess eight at nine vertices with 35 edges and 26 triangles. Program: `raw/seven_bounds_b/patch.cpp`.
