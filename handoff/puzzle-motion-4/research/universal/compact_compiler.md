# A compact machine for any checkable rule

Definitions and labels are in [levels](levels.md). Checker: [check_compact_compiler.py](../../lab/check_compact_compiler.py).
Status: written proof by one author plus finite checks. No independent review, no Lean, no physical
trial, no priority search.

## Statements

Let R be a nonempty subset of {0,1}^n and X(R) its cubical complex. Write a face as [y,z] with y<=z,
the set of positions between y and z. Let P be the set of legal faces ordered by inclusion.

**Theorem 1 (connectivity, PROVED).** If a circuit C with bounded fan-in decides R, there is a 3-CNF
on the n registered bits and O(n+|C|) hidden bits, with O(n+|C|) clauses, such that
1. the registered readings of its solutions are exactly R (F);
2. hidden states over one reading are connected by hidden moves alone, and two readings are joined
   exactly when they are joined in the move graph of R (C);
3. the least number of registered moves between two readings is unchanged. Hidden moves are not charged;
4. its cubical complex is homotopy equivalent to the move graph of R.

**Theorem 2 (topology, PROVED).** If a circuit D(y,z) decides whether [y,z] is a legal face of R, and
m >= dim X(R)+1, there is a 3-CNF with O(m(n+|D|)) hidden bits and O(m(n+|D|)+m^2 n) clauses whose
complex is homotopy equivalent to X(R) through the reading map (F+C+H). Always m <= n+1.

For dim X(R) <= k one may test all corners, so |D| = O(2^k |C| + poly(n)). Hence a circuit for R is
enough for full topology at each fixed dimension k. For loops this is checked in Lean with explicit numbers, see
[three copies](three_copies.md).

**Corollary (mechanism).** Feed the 3-CNF to the [triangle selector](triangle_selector.md):
one sliding bar per bit, one translating plate per clause, fixed contact sizes. Given that note's theorem
and its ideal guides, every rule with a polynomial circuit has a polynomial size mechanism with constant
clearance, F and C. Under Theorem 2 it also has H. This step relies on that note and was not rechecked here.

## Construction

Use m copies. Copy i has an active bit a_i, a stored face (y^i,z^i), a duplicate (y'^i,z'^i) of every
stored bit, and one bit per gate of D. Impose:

- at least one a_i is 1;
- if a_i: duplicates agree, every gate is correct, y^i<=z^i, D(y^i,z^i)=1, and y^i <= x <= z^i;
- if a_i and a_j with i<j: [y^i,z^i] is contained in [y^j,z^j].

Inactive copies are unconstrained. For Theorem 1 take m=2 and D(y,z) = C(y) and C(z) and
"y,z differ in at most one place", which has O(n+|C|) gates. Every condition is a set of clauses of
bounded width, except the first, which has width m. Split wide clauses by Lemma 1.

**Why it moves.** To flip x from r to r', switch off copy 2, load the edge {r,r'} into it, switch it on,
switch off copy 1, flip x. Ordinary gate bits fail because they freeze the inputs they certify. Here one
copy holds the rule while the other is rewritten.

**Locking.** While a_i=1 no stored bit can change. Changing one stored bit breaks agreement with its
duplicate, and a gate bit is determined by its inputs. So along any legal cube in which a_i is 1 at some
corner, the data of copy i are constant.

## Lemma 1. Splitting clauses keeps the topology

Replace (l1 or ... or lk), on distinct variables, by (l1 or l2 or u) and (not u or l3 or ... or lk).
Over a legal face of the old complex some literal is true on the whole face, since otherwise every free
literal can be made false at once. If it is among l1,l2 then u=0 works on the face, otherwise u=1 works.
So the permitted u form a nonempty set {0}, {1} or [0,1]. Every point preimage of the projection is that
set, hence contractible, and the same holds over every face. By Quillen's fibre lemma for face posets the
projection is a homotopy equivalence. The argument is unchanged when some variables are held fixed, so
fibres over a reading keep their homotopy type. Iterate. QED

## Proof of Theorem 2

**Cells.** For a legal cube c let T(c) be the set of copies whose active bit is 1 or free on c. By locking
each i in T(c) carries one fixed legal face F_i, and these increase with i. Since each i in T(c) is active
at some corner for every value of x in c, x stays inside F_min, the face of the least index in T(c).
Conversely all such data give legal cubes, provided the active bits are not all 0 at any corner.

**Chains.** Let K be the simplicial complex whose simplices are sets {(i,F_i) : i in T} with T nonempty
and F_i legal and weakly increasing in i. Then c -> {(i,F_i) : i in T(c)} is an order preserving map from
cubes to simplices. We show that the preimage W of all faces of a fixed simplex t={(i,F_i): i in T} is
contractible. W is a subcomplex. In it:

1. copies outside T are inactive, so their free data form a cube factor that contracts;
2. for i in T, data differing from F_i occur only at a_i=0. Slide them straight to F_i;
3. x lies in the least active face, which contains G=F_min(T). Move x straight to a corner of G. It stays
   in that convex face;
4. what remains is the union of faces of [0,1]^T that avoid the all-zero corner, that is, points with some
   coordinate equal to 1. This is star shaped about the all-one corner.

Quillen's fibre lemma gives X(machine) ~ K.

**Enough copies.** Send a simplex of K to the chain of its distinct faces in P. The preimage of all
subchains of a chain with k elements is the order complex of Q(m,k) = {1..m} x {1..k}, where
(i,j)<(i',j') means i<i' and j<=j'. Claim: this is contractible when m>=k. If k=1 it is a chain. For k>1,
each (i,k) with i<m has a least element above it, namely (i+1,k), so these points can be removed one at a
time in order of i without changing homotopy type. Now (m,k) remains, and the elements below it form
Q(m-1,k-1), contractible by induction. So (m,k) can be removed, leaving Q(m,k-1), contractible by
induction. Chains in P have at most dim X(R)+1 <= m elements. Quillen again gives K ~ order complex of P,
the barycentric subdivision of X(R).

**The reading map is the equivalence.** Assign to a cube c the largest face F_max in its T(c). This grows
with c. Both the reading of c and the image of c built above lie in that convex face, so the two maps are
homotopic by straight lines. Hence x itself gives the equivalence.

**Fit and fibres.** An active face contains x, so the reading is legal. A legal r is realised by storing
the face {r} in every copy. With x fixed at r the same proof applies using only faces containing r. They
form a poset with least element {r}, which is contractible, so the fibre is contractible, hence connected.
QED

**Theorem 1.** The chosen D describes the move graph, whose dimension is at most 1, so m=2 suffices and
item 4 follows. Any registered flip joins two legal readings, giving one direction of 2 and the lower bound
in 3. The reverse direction and the upper bound are the exchange described above, with connected fibres
between flips. QED

## CHECKED

`py -3 -B lab/check_compact_compiler.py`, about 15 s, no files written.

- Chain complex against X(R), all Betti numbers over GF(2): all 3, 15 and 255 nonempty R for n=1,2,3.
- Bit machine with two copies, edges certified by direct clauses (no gate bits): fit, connected fibres and
  components for all 3 and 15 nonempty R at n=1,2. Euler characteristic at n=1.
- Clause splitting: 200 seeded random clause sets on five bits.
- Controls that must fail, and do: two copies for a full square, and an ordinary stored gate bit.

Not checked by machine: the whole construction with gate bits, n=3, or m=3.

## Limits

- Theorem 2 needs a test for legal faces. For a general circuit, face legality is a coNP condition. Whether
  full topology is possible at polynomial size from C alone is OPEN here.
- Explicit arbitrary rules still need large circuits. Compact means compact relative to the circuit.
- "Polynomial" is not "printable". Each registered move can need order n+|C| hidden moves, and a machine
  has one plate per clause. Hidden work is not part of the preserved length.
- Level O is untouched. The hidden bars must be visible or operable by the player for these routes.
- Rigid reversible motion only. One-way moves are not covered.
