# Ring Census · changing a puzzle with one sheet

**Working paper and printable experiment.** A solver that records every move type, counts every solution at every length and sees the start and end can still miss a change of puzzle. One ring of six stations and two rings of three give the same counts for every such record. Requiring the player to traverse all rows exposes an exact difference of one move. In the [Channel construction](../universal/realization.md) four of the five printed parts are identical between these designs. The fifth is a flat sheet of openings.

## Try it

1. [Download the offline Research Kit](https://github.com/corykacal/All-Potential-Puzzles/raw/refs/heads/main/downloads/Puzzle-Research-Kit.zip), extract it and open the HTML. Select **Channel** and **One ring**. Download the kit. It contains the five layers, the row legend and a solution.
2. Select **Two rings**. Choose **Save just this port sheet**. Keep the same 6 mm ball and the other four layers. To play both versions, exchange layer 3 after opening the taped stack. Check alignment before resealing. The two layouts have 14 numbered rows, with the first two reserved for entry and exit.
3. Start at Start and finish at Goal. Each complete transfer between a row's ports costs one. Same-port retreats and motion within an upper column are free. Try to cross every numbered row at least once. Track hits with a pencil on the printed row legend. Use the app for the route under each insert.

The nominal sheets measure 98.2 × 158.2 mm. Layer 3 is 2.4 mm thick. Supply a smooth 6 mm ball. The 0.4 mm stylus example has only 0.10 mm ideal axial margin at the slot ends. Check access, seating, opacity and shrinkage on a prototype before relying on this play method. The mathematical rings are connections between stations. The physical channels are straight.

## Family and interface

Take even n ≥ 4 and partition it into cycle lengths at least three. Two leaf stations S and T connect to a hub H. H also connects by one spoke to each of the n core stations. Within the core place disjoint simple cycles of the specified lengths. Every row is reversible. Call an S–H crossing a gate, H–T an exit, H–core a spoke, and every cycle edge a ring. These names ignore direction and hide row identity.

The coarse observer hears only these four labels. The coverage observer also remembers which numbered physical rows have been traversed. A player who looks through the board, chooses specific columns, or records turns has more information than the coarse observer. The two devices need not *feel* the same. This experiment compares the exact answers of two declared mathematical questions.

## Theorem 1 · all record counts agree

Fix n. For every finite word over the four labels the number of walks from S to T depends only on n. This remains true if T is terminal on its first visit.

**Proof.** Collapse all core stations to one class C. Every member of each class has exactly these outgoing multiplicities.

| Source | Gate | Exit | Spoke | Ring |
|---|---|---|---|---|
| S | H | — | — | — |
| H | S | T | n choices in C | — |
| T | — | H | — | — |
| C | — | — | H | 2 choices in C |

To count, put mass one at S and zero elsewhere. For each letter, multiply the current class counts by the corresponding column of possibilities and add into the target classes. This is exact by induction because the number of permitted continuations into each class is independent of the hidden station. At the end read the mass at T. For a terminal target erase the T row. No cycle length entered the recurrence. ∎

This is a labelled [equitable partition](https://www.math.uwaterloo.ca/~cgodsil/quagmire/QuantumWalks/pdfs/GrfSpc3.pdf#page=64). The result covers the entire language with multiplicities, including repeated visits. It immediately extends to any score or filter computed solely from the word. Actual row coverage uses information absent from the word.

## Theorem 2 · the exact price of seeing every row

Let o be the number of odd cycles. The least number of row crossings in a walk from S to T visiting every row is

$$
2n+2+\frac{n+o}{2}.
$$

**Proof.** There are 2n+2 rows. Take one mandatory copy of each. Only the n degree-three core stations need their parities fixed. H has even degree because n is even. The two leaves already have the required odd degrees.

In the extra edge multiset each core station must receive an odd number of endpoints, hence at least one. Each odd cycle needs an odd number of extra spokes because internal edges contribute an even number of endpoints there. Thus at least o extra endpoints lie at the hub. At least (n+o)/2 extra edges are necessary.

In each even cycle duplicate alternating edges. In an odd cycle leave one vertex out of an alternating matching and duplicate its spoke. There are an even number of odd cycles. The hub therefore remains even. The connected augmented graph has exactly two odd vertices, S and T. An Euler trail attains the bound and uses the exit only at the end. ∎

This specializes the matching approach to route inspection from [Edmonds and Johnson](https://web.eecs.umich.edu/~pettie/matching/Edmonds-Johnson-chinese-postman.pdf). The new design question is how much a second mission can separate two instances while every coarse word count and almost all printed parts remain unchanged.

## Sharp range and a local construction

For fixed even n the minimum o is zero. The largest o is the largest even integer at most n/3. It is attained by triangles, adding any leftover even number of vertices to one of them, or a single even cycle when n<6. Every intermediate even value works the same way. The largest gap in coverage optimum within this family is therefore ⌊n/6⌋, unbounded despite identical coarse observations.

Split a cycle into two contiguous cycles with at least three vertices each. Replace two connections at the cuts. Orient every ring row from the earlier to the later column, keeping the forward-entry mark on the same side. This is legitimate because the edge label is the same in both directions. Only the port sheet changes. One altered row could not change the undirected graph while preserving each station's degree, since the unchanged rows determine both remaining endpoints. Thus two changed rows are necessary and sufficient for the six-station example.

| Core cycles | Rows | Ordinary optimum | Cover every row |
|---|---:|---:|---:|
| 6 | 14 | 2 | 17 |
| 3 + 3 | 14 | 2 | 18 |
| 8 | 18 | 2 | 22 |
| 3 + 5 | 18 | 2 | 23 |
| 4 + 4 | 18 | 2 | 22 |

## Reproduction and a failure that mattered

Run `node tests/rings.test.js` from the repository root. The [test](../../tests/rings.test.js) enumerates partitions at n = 4, 6, 8 and 10 and all three ball sizes, for 33 generated boards. It checks the four-class transition counts, the two optimal costs, the [compiler](../../maker/channel.js) and the single-part change. For the smallest boards it independently searches (current station, set of covered rows). The [constructor](../../maker/rings.js) takes an ordered list of cycle lengths.

The first attempt oriented every cycle consistently around the ring. Splitting a ring then moved one directional mark on the underside, which forced a second part to change. Comparing the binary STL files caught this. Orienting all ring rows from left to right removed the difference while preserving the observable labels. In the six-station pair only rows 11 and 14 change port locations.

The kit caps the construction at 11 core stations because its general graph editor accepts up to 24 rows. The theorem has no such limit. No printed kit, measured play trace or historical priority is claimed.
