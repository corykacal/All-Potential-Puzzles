# The shape of the space of plays from a circuit, at polynomial size

Status of this file: draft. The step from simple facts about the pieces to "hidden parts add no loops" is in Lean (`classes_bijection` in [LoopsCompact.lean](../../proofs/LoopsCompact.lean)). The program [loops_compact.py](../../lab/loops_compact.py) computes the holes of small cases and they agree. The proof that the construction has the simple facts is the draft below.

## The question

A puzzle has positions, coded as strings of n bits, and a symmetric step relation E(p,q), given by a Boolean circuit with g gates that reads 2n bits. The graph G of the puzzle has one point for each position and one edge for each move {p,q} with p different from q and E(p,q) true.

We want a system of pieces, each with two or three rest positions on a line, and local rules (each rule reads at most three pieces), such that the full continuous space of motions of the system is homotopy equivalent to G, with a number of pieces polynomial in n and g. In words: hidden parts add no loops. Two plays with the same shown moves can be deformed into each other, and no others can.

## The construction (draft)

Pieces.
- Register A: n two-position pieces a_1..a_n.
- Register B: n two-position pieces b_1..b_n.
- Flag f: one two-position piece.
- Gates: one three-position piece for each gate of a circuit C that reads (A,B). The rest positions of a gate are 0, U, 1 in this order on its line. U means "not evaluated".

The circuit C computes C(A,B) = [A = B] or [A < B and E(A,B)], where A < B compares the codes as binary numbers. It has g + O(n) gates.

Rules (closed rules, one for each gate and 2n+1 for the flag).
- Gate rule: a gate may be away from U (at its value position or moving between U and it) only if each of its inputs rests at a rest position that is not U, and the gate operation applied to the input values gives that value.
- a_i may be away from a rest position (moving) only while f rests at 1.
- b_i may be moving only while f rests at 0.
- f may be moving only while the output gate rests at 1.

The position shown is A when f rests at 0 and B when f rests at 1.

## Why it works (draft of the written proof)

1. The allowed set is a cubical subcomplex of the product of the piece tracks, exactly, because every rule is a closed condition that is a union of products of cells.
2. Over position p with f at 0, the fibre (B free, gates) deformation retracts onto the cube of B values with all gates at U: retract gates one by one to U in an order where every gate comes before its inputs. So each fibre is contractible, whatever E does.
3. While f moves, A and B rest, and the output gate rests at 1, hence every gate rests at its evaluated value. So the moving part for a pair (p,q) with C(p,q) = 1 is a single segment.
4. Collapsing each contractible fibre to a point gives a graph with points (0,p), (1,q) and an edge for each C(p,q) = 1. The pairs p = q give a matching, the copy edges. Collapsing these gives G with one edge for each p < q with E(p,q): no double count.
5. A homotopy equivalence induces a bijection on classes of paths with fixed ends, so motions are classified by reduced move words.

Piece count: 2n + 1 + g + O(n). Each rule reads at most three pieces.
