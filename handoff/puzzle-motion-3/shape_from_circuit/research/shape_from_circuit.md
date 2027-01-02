# Shape from a circuit alone, with a hidden checker in every copy

**Theorem A (written).** Let Y be a cubical subcomplex of [0,1]^n and let m >= dim Y + 1. Give each of m
copies an active bit and a hidden gadget W whose part reachable from its blank state has a contractible cube
complex, and in which the states allowed while the copy is active store a face of Y, form a contractible set
for each face of Y, and never change the stored face by one move (conditions G1 to G3 below). Couple the
copies as in Theorem 2 of the [compact compiler](compact_compiler.md). Then on the poses whose copies lie in
their blank components the reading is a homotopy equivalence onto Y, the hidden poses over each setting form
a contractible set, and plays with exactly k visible moves between two such poses match walks with exactly k
moves in Y. In particular the poses reachable from a start pose are homotopy equivalent, through the reading,
to the piece of Y that holds the start setting.

**Theorem B (draft: rests on the statement on paper in the header of
[NoIdleLoops.lean](../../proofs/NoIdleLoops.lean)).** Let C be a circuit with s gates on n switches and
R = C^{-1}(1) nonempty. A deterministic checker whose configuration is a picture of 5n+2 bits types a face,
then runs through the 2^n values of a counter, evaluates C at the corresponding corner and halts in ACC or REJ.
Each copy is the exact machine of `small_exact_pictures` for the graph of this checker. With m = n+1 copies
(or dim X(R)+1) this gives three-piece rules on two-position pieces of polynomial size,
N = n + m(95n + 3g + 58) + n m(m-1) + m - 3 pieces and m(227n + 7g + 131) + 2n m(m-1) + m - 2 rules,
where g = 2s + O(n) gates recognise a move of the checker. The poses reachable from a start pose over r are
homotopy equivalent through the reading to the component of X(R) that holds r, hidden poses over each setting
are connected, and visible move counts are those of R. No circuit for legal faces is used.

**Theorem C (forward direction draft as B, converse written).** The rules whose settings can be read off the
reachable poses of machines of polynomial size are exactly the rules in PSPACE/poly (nonuniform) and in PSPACE
(machines computable in polynomial time). Whenever such a machine exists, one exists that also keeps the full
shape.

**Theorem D (written, conditional on Yap 1983).** No family of machines of polynomial size for the universal
rule "circuit code and input, the circuit accepts the input" can have both properties on all legal poses,
reachable or not: every legal pose reads a legal setting, and every legal face is the reading of a set of poses
in which all its switches are free at once over one hidden state. Otherwise coNP lies in NP/poly and the
polynomial hierarchy collapses to its third level.

So the missing theorem of step M holds on the reachable poses, at polynomial size from the circuit alone, once
the statement on paper about `small_exact_pictures` is confirmed; and it cannot hold in the strong form on all
legal poses unless the hierarchy collapses.

## Try by hand

Take n = 2 and R = {00, 01, 10}, a path of two edges, and two copies. Copy 1 is active at ACC of the face
{00}. To reach 01: type the edge [00,01] into copy 2 one digit at a time, let its checker run over the two
corners (two steps, both accepted), switch copy 2 on (its face contains x = 00, and {00} lies in [00,01]),
switch copy 1 off, flip x. Now run copy 1's checker back to its start, erase the face and type [00,11]: its
checker meets the corner 11, halts in REJ, and copy 1 can never be switched on there. The program below floods all 417 reachable poses of this machine and
finds a contractible complex, like the path.

## Definitions

A set S of bit vectors has the cube complex X(S): the union of the closed faces of the cube all of whose
corners lie in S. A machine is a set L of legal states of n visible bits x and hidden bits. A pose is a legal
state, a move flips one bit, and the reading π sends a state to x; it is cellular and linear on every cube.
Two poses are joined by moves exactly when they lie in one component of X(L). A face of [0,1]^n is written
[y,z] with y <= z. For a cubical subcomplex Y of [0,1]^n let P be its set of faces, ordered by inclusion.
For Y = X(R) these are the legal faces of R.

**Gadget.** A set W of bit vectors of length h, a blank state w0 in W, the vertex set W0 of the component of
X(W) that holds w0, a set A of accepting states and a map φ from A to faces of [0,1]^n given by fixed bits of
the state. For a face F let B(F) be the set of states of A ∩ W0 with φ = F. Conditions:

- (G1) X(W0) is contractible.
- (G2) Two states of A ∩ W0 that differ in one bit have the same face.
- (G3) For F in P, B(F) is nonempty and X(B(F)) is contractible. For F not in P, B(F) is empty.

**Machine M(W, m).** Bits x, a_1..a_m and states w^1..w^m of W. Legal when

- (L1) every w^i is in W;
- (L2) a_i = 1 implies w^i in A;
- (L3) a_i = 1 implies x in φ(w^i);
- (L4) a_i = a_j = 1 with i < j implies φ(w^i) ⊆ φ(w^j);
- (L5) some a_i is 1.

Good poses: the legal states with every w^i in W0. Call their set L0.

## Proof of Theorem A

**Step 0. Good poses are closed under moves.** The projection of a cube of X(L) to copy i is a cube of X(W),
and a cube of X(W) lies in one component. So a cube of X(L) with one good corner has only good corners, and
X(L0) is a union of components of X(L). Every pose reachable from a good pose is good.

**Step 1. Cells carry faces.** Write a cube c of X(L0) as c_x × Π_i (α_i × c_i), with c_x a face of the x
cube, α_i one of {0}, {1}, [0,1], and c_i a cube of X(W0). Let T(c) be the set of i with 1 in α_i. For i in
T(c) every corner of c_i appears at a corner of c with a_i = 1, so every corner of c_i is in A (L2). By (G2)
applied along the edges of c_i, φ is constant on c_i; call this face F_i(c). For i < j in T(c) some corner has
a_i = a_j = 1, so F_i ⊆ F_j (L4). Every point of c_x appears at a corner with a_i = 1, so c_x ⊆ F_i (L3).
Some α_i is {1}, since the corner with all free active bits at 0 is legal (L5). Each F_i(c) lies in P because
B(F_i) is not empty only for faces of P (G3).

**Step 2. The chain complex K.** Its vertices are pairs (i,F) with F in P, its simplices the sets
{(i,F_i) : i in T} with T nonempty and F_i weakly increasing in i. The map f(c) = {(i,F_i(c)) : i in T(c)}
sends cubes to simplices and keeps inclusion: a face of c has a smaller T and the same faces. By Quillen's
fibre lemma (Quillen 1978, Proposition 1.6: an order preserving map of finite posets whose preimages of all
lower sets Q_{<=q} have contractible order complexes induces a homotopy equivalence of order complexes) it
suffices that W_t = f^{-1}(K_{<=t}) is contractible for each simplex t = {(i,F_i) : i in T}.

**Step 3. The fibre W_t.** A cube c is in W_t when α_i = {0} for i outside T, and for i in T either α_i = {0}
and c_i is any cube of X(W0), or 1 is in α_i and c_i is a cube of X(B(F_i)); moreover c_x ⊆ F_i whenever 1 is
in α_i, and some α_i is {1}. Copies outside T carry no condition, so W_t = X(W0)^(m-|T|) × W'_t with W'_t
the part on x and the copies in T. The first factor is contractible by (G1).

Let q forget the hidden states: q maps W'_t onto the complex Z_t of cells c_x × Π_{i in T} α_i with some
α_i = {1} and c_x ⊆ F_i whenever 1 is in α_i. Z_t is closed under faces (a face of {1} is {1}). For a cell e
of Z_t the preimage of its lower set is a product c_x × Π_{i in T} Y_i, where Y_i is X(W0) if α_i = {0},
X(B(F_i)) if α_i = {1}, and {0} × X(W0) ∪ [0,1] × X(B(F_i)) if α_i = [0,1]. The conditions of L3 to L5 hold
on all these cells because they hold on e. The last space is the mapping cylinder of an inclusion and retracts
onto X(W0). All factors are contractible by (G1) and (G3), so by the fibre lemma q is a homotopy equivalence.

As a set, Z_t is {(x,a) : some a_i = 1, x in F_j where j is the least i with a_i > 0}. Let g be a corner of
the smallest face F_{min T}, which lies in every F_i. Moving x straight to g keeps x in the convex face F_j,
so Z_t retracts onto {g} × U with U = {a in [0,1]^T : some a_i = 1}. U is star shaped about the all one
point, since the segment to it keeps a coordinate that equals 1. So W_t is contractible and f is a homotopy
equivalence X(L0) → K.

**Step 4. K against P.** Send a simplex of K to the set of its faces, a chain of P. A chain with k elements
has as preimage of its lower set the order complex of Q(m,k) = {1..m} × {1..k} with (i,j) < (i',j') when
i < i' and j <= j'; its chains are exactly the simplices of K whose faces lie in the chain. Q(m,k) is
contractible when m >= k: for k = 1 it is a chain. For k > 1, the elements above (i,k) with i < m form the chain
(i+1,k) < ... < (m,k), which has a least element, so (1,k), ..., (m-1,k) can be removed in this order without
changing the homotopy type. Below (m,k) there remains Q(m-1,k-1), contractible by induction, and nothing is
above it, so (m,k) can be removed too. What remains is Q(m,k-1), contractible by induction. Chains of P have
at most dim Y + 1 <= m elements. So K is homotopy equivalent to the order complex of P, the barycentric
subdivision of Y.

**Step 5. The reading is the equivalence.** For a cube c let F_max(c) be the largest face F_i(c). It grows
with c. The composed map sends a point of the open simplex of a chain c_0 < ... < c_r of cubes into the convex
face F_max(c_r), and π sends it into c_r's x part, which lies in F_min(c_r) ⊆ F_max(c_r). The straight line
homotopy between the two maps stays in Y, so π: X(L0) → Y is a homotopy equivalence. It is a bijection on
components and an equivalence of each component with its image component.

**Step 6. Fibres and counts.** Fix x = r. The same steps, using only faces that contain r, show that the full
subcomplex of X(L0) over r is homotopy equivalent to the order complex of {F in P : r in F}, which has the
least element {r} and is a cone. So the hidden poses over r form a contractible, nonempty, connected set. A
visible move changes x in one bit, and both ends are vertices of Y by Step 1, so every play of the machine
shows a walk in the move graph of Y with as many steps as the play has visible moves. Conversely an edge E of
Y from r to r' lifts: the pose with x = r, copy 1 active in B(E) and the other copies blank and inactive is
good, and x can flip to r'. Fibres are connected, so every walk with k steps lifts from every good pose over
its start to every good pose over its end, with exactly k visible moves. QED

**Splitting wide rules.** (L4) and (L5) have width 4 and m. Replace (l1 or ... or lk) by (l1 or l2 or u) and
(not u or l3 or ... or lk) with a new hidden bit u. Over a cube c of the old complex some literal is true on
all of c (otherwise all free literals could be made false at once), so the permitted values of u on c are
{0}, {1} or [0,1], and a face of c permits at least what c permits. The preimage of the lower set of c is
therefore c × {0}, c × {1} or c × [0,1] with some faces widened, and moving u straight to a value permitted
on all of c is a deformation onto c. By the fibre lemma the projection is a homotopy equivalence, with x held
fixed as well. This is Lemma 1 of the [compact compiler](compact_compiler.md).

## The checker gadget

**Configuration graph.** A deterministic checker has configurations c and a next step next(c) != c, defined
except at halting configurations. Its graph Γ has an edge {c, next(c)} for every configuration that does not
halt. A component of Γ that contains a halting configuration is a tree with exactly one halting
configuration: it has at most one edge for each configuration that does not halt, so with V vertices and at
least one halting one it has at most V-1 edges, and being connected it has exactly V-1.

**Typing.** The stored face is typed in as a growing prefix. Configurations of kind TYPE hold a prefix of the
face code and nothing else; a TYPE edge appends or removes the last digit. The full prefix F is the start
configuration START(F) of the run. The input F is read only, so the components T_F of START(F) are disjoint
for different F and meet the trie only in START(F). Hence the component of the blank (empty prefix) is one
tree T: the trie with the tree T_F hung at each leaf. If the checker halts from START(F), T_F has exactly one
halting configuration, the one reached, and it is ACC(F) exactly when every corner of F satisfies C. Other
components of Γ may contain cycles, and some contain accepting configurations with illegal faces; none of them
is reachable, because moves never leave a component (Step 0).

**The corner checker.** Configuration: typing mask u (2n bits, of the form 1...10...0), face code y, z (2n bits),
counter t (n bits), status (2 bits: TYPE, RUN, ACC, REJ), 5n+2 bits in all. From RUN with counter t it reads
the corner v with v_k = y_k or (t_k and z_k). If y_k > z_k for some k, or C(v) = 0, it moves to REJ; else
if t is all ones it moves to ACC; else it adds one to t. It halts after at most 2^n steps. It uses polynomial
space and exponential time, which costs nothing here: only its one step must be a small circuit. A move of Γ
is recognised by a circuit of g = 2s + O(n) gates (next applied to each side, an equality test, and the test
for typing edges).

**Two realisations.**

1. *Path code, exponential size (used in the program).* Root each component of Γ, give each configuration
   the set of non-root vertices on its path to the root, and add the number of its component with every bit
   written twice. The Hamming graph of the codes is exactly Γ, and Γ is a forest, so X(W) = Γ as a graph.
   (G1) holds because T is a tree. (G2) holds because accepting configurations halt and Γ has no edge between
   two halting configurations. (G3) holds with B(F) = {ACC(F)} for legal F and B(F) empty otherwise.
2. *Polynomial size.* Let the copy be the machine of `small_exact_pictures` for the puzzle whose positions
   are the 2^(5n+2) pictures and whose moves are the edges of Γ (every move can be undone). It has
   19p + 3g + 19 pieces and 45p + 7g + 38 rules with p = 5n+2. Let A be the states whose pointer is on side
   false and whose picture on that side has status ACC, and let φ read the face bits of that picture. The
   active rules are then (not a_i or not pointer), two rules for the status bits, and (not a_i or not y_k or
   x_k), (not a_i or z_k or not x_k), all of width at most three.
   - (G2) follows from `Exact.sound` in Lean: if two such states differ in one piece and show different
     pictures, that step shows a move between two halting configurations, and Γ has none.
   - B(F) is the room of the picture ACC(F) with pointer side false. It lies in W0: by `Exact.full` the
     states showing ACC(F) are joined without changing the reading, and one of them is reached from the blank.
   - (G1) and the contractibility in (G3) are NOT proved in Lean. They are exactly the statement on paper in
     the header of NoIdleLoops.lean: (H1) the whole complex of the machine deforms onto the graph of accepted
     pairs through the reading, so the component of the blank is contractible because T is a tree; (H2) each
     room (pointer side and shown picture fixed) is contractible, and the room with pointer side false is not
     empty. Lean gives only the loops: the blank component is simply connected.

**Sizes in Theorem B.** Per copy 19(5n+2) + 3g + 19 pieces plus the active bit, 45(5n+2) + 7g + 38 rules plus
3 + 2n coupling rules. Each pair i < j has 2n rules of width four (y^j_k implies y^i_k, z^i_k implies z^j_k,
under a_i and a_j), each split into two rules with one new bit. (L5) splits into m-2 rules with m-3 new bits.
This gives the totals stated, O(n^3 + n s) pieces and rules for m = n+1.

## Theorem C, the exact reach

*Forward.* If membership in R_n is decided in space poly(n) with advice of length poly(n), so is face
legality: run through the corners and reuse the space. A deterministic machine in bounded space may loop;
a step counter with as many bits as the configuration forces it to halt. Its configuration is a picture of
poly(n) bits with the advice built into a step circuit of poly(n) gates. The checker gadget and Theorem A
(with Theorem B's dependency) give a machine of polynomial size whose good poses are homotopy equivalent to
X(R_n) through the reading, with connected fibres and the same visible counts. From r in R_n a start pose
over r is computed in polynomial time: x = r, copy 1 active at ACC({r}) (whose picture is explicit), the
others blank.

*Converse.* For a machine of N pieces with a given start pose, the readings of reachable poses form a set
decidable in space O(N^2) by Savitch's theorem. So readings of polynomial-size machines are in PSPACE/poly,
and in PSPACE when the machines and start poses are computable in polynomial time.

*Statement.* For rules with X(R_n) connected: R has machines of polynomial size that show exactly R_n on the
poses reachable from one start pose if and only if R is in PSPACE/poly; uniformly, with machines computable in
polynomial time and a start pose computable in polynomial time from any given r in R_n, if and only if R is in
PSPACE. In both cases the machine can be chosen to keep the full shape. For general R each component of
X(R_n) is read from a start pose in it.

## Theorem D, the barrier on all legal poses

Let U_n be the set of pairs (κ, u) where κ, a string of fixed length, encodes a circuit with n inputs and u is
an input it accepts (every string is read as some circuit, out-of-range wires as 0). U_n has a circuit of
polynomial size. For the face F_κ = {κ} × [0,1]^n, F_κ is legal exactly when κ is a tautology, a coNP-complete
question.

Suppose machines M_n of size poly(n) have, on all legal poses:

- (FIT) every legal pose reads a setting of U_n;
- (FACE) for every legal face F there is a hidden state w with F × {w} inside the legal set.

Then: a set of clauses holds on the whole subcube F × {w} exactly when each clause has a literal on a fixed
coordinate with its true value, or two opposite literals, because otherwise all its free literals can be made
false at once. This is checked in polynomial time. So with M_n as advice, w is a certificate that κ is a
tautology: if the check passes, every (κ, u) is read by a legal pose and lies in U_n by (FIT); if κ is a
tautology, (FACE) provides w. Hence coNP ⊆ NP/poly, and by Yap (1983) the polynomial hierarchy collapses to
Σ3. The argument uses FIT on the certifying poses only and FACE only for faces of the form F_κ.

The machines of Theorem B have FACE on good poses and FIT on good poses, but not FIT on all legal poses: a
checker started in the middle of a run can halt in ACC with an illegal face (the control in the program
reaches the setting 11 of the path rule this way).

*Homotopy equivalence does not give the certificate.* If FACE is weakened to "the reading is a homotopy
equivalence onto X(R) on all legal poses", the argument fails: a full square and a path around three of its
sides are both contractible, so such a machine may show a legal face only through lower cells, and a
certificate would have to name every corner. Whether a polynomial machine with this weaker property on all
legal poses exists for every circuit is open.

## Solid parts

`plates_on_rods` (Lean) makes every list of rules on at most three two-position pieces a closed box of unit
cube solids whose arrangements are exactly the legal states, with plays of exactly k visible slides matching
plays with exactly k visible moves. Applied to the rules of Theorem B (with its size) it gives a box whose
arrangements reachable from the start arrangement show exactly the component of the start setting, with the
same visible counts and connected hidden arrangements over each setting. What is not covered: the shape of
the space of continuous motions of the box. `plates_on_rods` does not treat loops, and `grid_motion` gives only
connectivity, so the shape statement holds for the cube complex of discrete arrangements, not for the solid
configuration space. The unreachable arrangements of garbage checkers exist physically, so the box must be
assembled in a good arrangement. Turning, tolerance and friction are as in `plates_on_rods`.

## Reproduce

```
cd lab
python3 -B shape_from_circuit.py          # about 16 s
python3 -B -m unittest test_shape_from_circuit
```

The program builds the checker's configuration graph for each rule, checks that it is a forest and that the
path code embeds it exactly, floods the poses reachable from x = min R, copy 1 active at ACC({x}), lists every
cube with all corners reachable, collapses free faces and computes Betti numbers over GF(2).

| Rule | m | Poses | Cubes | Betti reachable | Betti X(R) component |
|---|---|---|---|---|---|
| path 00, 01, 10 | 2 | 417 | 1065 | 1 | 1 |
| two points 00, 11 | 2 | 51 | 101 | 1 | 1 |
| full square | 3 | 43564 | 269379 | 1 | 1 |
| hexagon in the 3-cube | 2 | 3162 | 8412 | 1, 1 | 1, 1 |
| control: full square | 2 | | | 1, 8 | 1 |
| control: path, checker replaced by a guess | 2 | | | 1, 44, reads 11 | 1 |
| control: path, all legal poses counted | 2 | | | 281 components, reads 11 | 1 |

The tests also check that the blank component accepts exactly the legal faces, that hidden fibres are
connected, that the visible moves of reachable poses are exactly the edges of the move graph of R, and that
the order complex of Q(m,k) is contractible exactly when m >= k for k <= 3, m <= 4 (Q(2,3) has a loop).
The tests take about 8 seconds.

## Limits

- Theorem B rests on (H1) and (H2), which are stated on paper in NoIdleLoops.lean and not checked here. Lean
  gives (G2) and the loops. A direct exact embedding of the checker graph at polynomial size with a complete
  proof would remove this dependency.
- Only poses reachable from a good start pose are covered. Theorem D shows why some restriction is needed.
- Hidden moves are many: a copy may need about 2^n checker steps before it can be switched on. Visible counts
  are kept; hidden work is not bounded polynomially. Some such cost is forced: if a machine of polynomial size
  for U_n had FIT on reachable poses, showed every legal face F_κ with all switches free over one hidden state
  at a reachable pose, and reached such a pose from the start by a play of polynomial length, then that play
  with the subcube check of Theorem D would certify tautologies, and again coNP ⊆ NP/poly.
- The program uses the path code, whose size is exponential, and n <= 3, m <= 3.
- Theorem D is conditional on the hierarchy not collapsing, and the homotopy version is open.

## Prior work

- D. Quillen, Homotopy properties of the poset of nontrivial p-subgroups of a group, Adv. Math. 28 (1978),
  Proposition 1.6 (fibre lemma).
- M. Sipser, Halting space-bounded computations, Theoretical Computer Science 10 (1980), and K.-J. Lange,
  P. McKenzie, A. Tapp, Reversible space equals deterministic space, J. Comput. System Sci. 60 (2000): the
  component of a halting configuration in the undirected configuration graph of a deterministic machine is a
  tree. The use of this tree as a contractible hidden space is ours here.
- C. K. Yap, Some consequences of non-uniform conditions on uniform classes, Theoretical Computer Science 26
  (1983) 287-300: coNP ⊆ NP/poly implies that the polynomial hierarchy collapses to Σ3.
- P. Schnider, S. Weber, A topological version of Schaefer's dichotomy theorem, SoCG 2024,
  https://arxiv.org/abs/2307.03446: every compact semialgebraic set is, up to homotopy, the solution space of
  some 3-CNF. It does not treat readings, reachability or the size of the formula for a given circuit.
