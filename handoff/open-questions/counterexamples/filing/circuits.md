# The compact compiler: three claims tested

Claims: `clause_splitting`, `compact_topology` and `compact_circuit` in `index/theorems.md`, proved in
`research/universal/compact_compiler.md`. Checker for everything marked (C): `lab/test_compact_circuits.py`, about 10 seconds.
It compiles the machine from the text of the note and shares no code with the older checkers.

Reading of the proofs: every step of Lemma 1, Theorem 1 and Theorem 2 was followed by hand. One step fails, the count of hidden bits
in Theorem 2. It has a short repair. No legal set was found for which a machine shows the wrong settings, connections or shape.

## clause_splitting: WRONGLY STATED (the index entry, not the note)

The entry says that splitting a long clause is a homotopy equivalence. It leaves out the condition of Lemma 1 that the literals are
on distinct variables. Without a condition it is false.

**Smallest example.** One variable p and the clause (p or p or not p or not p). It allows both values, so the complex is one edge.
Splitting gives (p or p or u) and (not u or not p or not p). The solutions (p,u) are (0,1) and (1,0). They differ in two places, so
the complex is two separate points. With three different literals at the front, (p or q or not p or s) fails in the same way over the
fixed reading q = s = 0.

**Confirmed** by hand as above and by program (C).

**The exact line.** Repeated literals do no harm. Only a literal together with its opposite does. For all ordered clauses of length
4 and 5 on one or two variables and of length 4 on three variables, the preimage of every closed legal face was computed. All 650
clauses without an opposite pair keep a contractible preimage. Of the 1974 with an opposite pair, 982 do not. The proof of Lemma 1
needs only that all free literals can be made false at once, which holds exactly when there is no opposite pair. Dropping a clause
with an opposite pair is always correct, because it is always true.

**What depends on it.** Theorems 1 and 2 stay true. Only the clauses of a gate with two equal inputs can hold an opposite pair, and
each of them also holds "not a_i". If a_i = 0 on a face that literal is true on the face. Otherwise the stored bits are locked and one
literal of the pair is true on the whole face. Then put u = 1 before the place of a literal that is true on the whole face and u = 0
after it. This choice is allowed on the face, and on each smaller face the other allowed choices slide to it one bit at a time.
The triangle selector (`research/universal/triangle_selector.md`) asks for distinct bars on each plate, so clauses must be
cleaned before they become plates.

**Index entry `clause_splitting`, field `says`.**

Old: Splitting a long clause into clauses of three literals with new hidden bits is a homotopy equivalence of the cubical complexes, also over every fixed reading.

New: Splitting a long clause that does not contain a literal and its opposite into clauses of three literals with new hidden bits is a homotopy equivalence of the cubical complexes, also over every fixed reading. Repeated literals are allowed. With an opposite pair it can fail: (p or p or not p or not p) is an edge and its split is two points, so drop such clauses first.

**Note, Lemma 1.**

Old: Replace (l1 or ... or lk), on distinct variables, by (l1 or l2 or u) and (not u or l3 or ... or lk).

New: Let (l1 or ... or lk) contain no literal together with its opposite. Repeats are allowed. Replace it by (l1 or l2 or u) and (not u or l3 or ... or lk).

**Note, end of the paragraph "Inactive copies are unconstrained" in Construction.**

Old: Split wide clauses by Lemma 1.

New: First drop each clause that contains a literal and its opposite, and write repeated literals once. Such clauses come from gates with equal inputs. Then split wide clauses by Lemma 1.

## compact_topology: GAP in the count of hidden bits, repaired. The shape claim SURVIVED

**The gap.** Theorem 2 and the entry promise O(m(n+|D|)) hidden bits and O(m(n+|D|)+m^2 n) clauses. The containment rule for two
active copies i < j gives clauses such as (not a_i or not a_j or not y^j_k or y^i_k). They have four literals, and there are
n m(m-1) of them. Lemma 1 adds one hidden bit for each. So the construction as written has order m(n+|D|) + m^2 n hidden bits.

**Smallest clean family.** Let every setting be legal, so D has constant size, and take m = n+1. The promise is order n^2 and the
construction gives order n^3. Counted by program and equal to the formulas m(4n+1) + n m(m-1) + max(m-3,0) as written and
m(4n+1) + 2n(m-1) + max(m-3,0) after the repair (C):

| n | m | hidden bits as written | after the repair | m(n+1) |
|---|---|---|---|---|
| 4 | 5 | 167 | 119 | 25 |
| 8 | 9 | 879 | 431 | 81 |
| 16 | 17 | 5471 | 1631 | 289 |
| 32 | 33 | 38079 | 6335 | 1089 |

**Repair.** Let all later copies j share one new bit. For copy i and place k use u with (not a_i or y^i_k or u), and for every j > i
use (not u or not a_j or not y^j_k). Do the same for z. This adds 2n(m-1) bits and keeps the promised bounds.

*Proof.* Take clauses (A or B_j) for j in J, where no literal of A is the opposite of a literal of a B_j and no single clause holds an
opposite pair. Replace them by (A or u) and all (not u or B_j). Over a legal face, suppose no literal of A is true on the
whole face and the same holds for some B_j. Since (A or B_j) has no opposite pair, all its free literals can be made false at once, and
that corner breaks the clause. So either A has a literal that is true on the whole face, or every B_j has one. Hence u = 0 or u = 1 is allowed, and the allowed values form {0}, {1} or [0,1]. The rest is the proof of Lemma 1. QED

The bound is therefore true and only its derivation was incomplete. Nothing that uses it fails: `compact_solid` needs only polynomial
size.

**Note, Theorem 2, construction.** After "if a_i and a_j with i<j: [y^i,z^i] is contained in [y^j,z^j]." add:

New: Write this with shared bits. For each i < m and each place k take hidden bits u and v with (not a_i or y^i_k or u), (not a_i or not z^i_k or v), and for every j > i (not u or not a_j or not y^j_k), (not v or not a_j or z^j_k). Splitting each of the n m(m-1) clauses of four literals alone would cost a hidden bit each and exceed the stated bound. The proof of Lemma 1 covers a shared bit: over a legal face either the common part has a literal that is true on the whole face, or each of the other parts has one.

**Note, Theorem 2, hypothesis.**

Old: If a circuit D(y,z) decides whether

New: If a circuit D(y,z) with bounded fan-in decides whether

**Searched for the shape claim.**

- One switch, two copies, full split 3-CNF, no gates, both ways of splitting the containment clauses: all nonempty legal sets (C).
- One switch, three copies, which is one more than needed, full split 3-CNF. With the shared bit: all three nonempty legal sets, whole space and
  both fibers. With separate bits: both fibers of the full set and everything for {1}. The other cases were too large. Every
  complex collapses to one point. These runs used a compiled program that is not filed.
- Copies with their switches, each inactive copy shrunk to one state as in steps 1 and 2 of the proof: all legal sets for n = 1, 2
  with m = dim+1 and dim+2, and a random 24 legal sets for n = 3 with m = dim+1. The preimage of each closed legal face collapses
  to a point, 280 in all (C). By Quillen's lemma this proves for these cases that the reading itself is the equivalence.
- m = dim X(R) is too few for all 10 legal sets of positive dimension with n = 1, 2 (C).
- Not searched: the unshrunk bit machine with three copies for n = 2.

**"For each fixed dimension a circuit for the legal settings is enough": SURVIVED.** A face test was built from 500 random circuits with
up to four inputs and seven gates, dimensions 0 to 3, including no gates, unused inputs, gates with equal inputs and empty legal
sets. It was right on every face. It had at most 4.5 (2^k(|C|+1) + n(k+1)) gates (C), which fits the stated O(2^k|C| + poly(n)).

## compact_circuit: the note SURVIVED, the index entry is WRONGLY STATED by one missing hypothesis

**Missing words.** Theorem 1 asks for bounded fan-in. The entry does not. If |C| counts gates and a gate may read any number of wires,
the bound O(n+|C|) is false. Let n be even and take an AND of n^2 different ORs, each of n/2 inputs. Different choices of the ORs give
different legal sets, because none of the OR sets contains another. That is at least 2^(c n^3) legal sets from n^2+1 gates. A list of
O(n^2) clauses of three literals on O(n^2) bits can be chosen in only 2^(O(n^2 log n)) ways. So most of these sets have no such
machine. This is a counting proof and not a single example. If |C| counts wires, or fan-in is bounded, the entry is right.

**Index entry `compact_circuit`, field `says`.**

Old: If a circuit C decides which settings of n switches are legal,

New: If a circuit C with bounded fan-in decides which settings of n switches are legal,

**Index entry `compact_topology`, field `says`.**

Old: If a circuit D decides which faces [y,z] of the cube are legal

New: If a circuit D with bounded fan-in decides which faces [y,z] of the cube are legal

**Searched.** Complexes were built with stored gate bits, duplicates and all faces, then collapsed. These runs used the compiled program
that is not filed. A complex that collapses to one cell is contractible, so this settles homotopy type and not only homology.

- n = 1, two copies, full split 3-CNF, four orders of the literals: output equal to an input with no gates, constant output with
  and without a gate, NOT, two NOTs, an unused gate, a gate with a constant input, and AND, OR, NAND, XOR of an input with itself.
  Legal sets empty, {0}, {1} and {0,1}. Whole space and both fibers are points, or empty where they should be. With full truth
  tables for the gates, the larger circuits passed the limits of 31 bits or three million faces and were not finished.
- n = 1, a single gate with equal inputs (AND, NAND, XOR, XNOR), its always true clauses split as they stand, four orders: the same result.
- n = 2, two copies, clauses not split: all 16 legal sets, once with the face test as one gate of fan-in four and once with separate
  gates for C(y) and C(z). All 48 preimages of closed faces of the move graph collapse to a point in both versions. Readings
  outside the legal set are empty.
- For the full square, whose move graph is a 4-cycle, the whole space collapses to a connected graph with 82 vertices and 82 edges.
  So it is a circle, and its fundamental group is Z as claimed.
- n = 2 with the shared bit of the repair: {00,01,11} and {01,10}, whole space and fibers, and the four fibers of the full square. All as claimed.
- Two switches with disconnected legal sets {00,11} and {01,10}: exactly two contractible pieces.
- Equal counts of visible moves were not searched by themselves. They follow from connected fibers and from the preimage of each edge,
  which were checked.
