# To integrate: shape_from_circuit

Files: `research/shape_from_circuit.md` goes to `research/universal/shape_from_circuit.md`;
`lab/shape_from_circuit.py` and `lab/test_shape_from_circuit.py` go to `lab/`. No Lean file.

## (a) index/theorems.md

### checker_copies
- status: written
- where: research/universal/shape_from_circuit.md (Theorem A); lab/shape_from_circuit.py
- says: Couple m >= dim Y + 1 copies as in compact_topology, but give each copy a hidden gadget whose blank component has a contractible cube complex, whose accepting states store a face of Y, form a contractible set for each face and never change the face by one move. Then on poses whose copies lie in their blank components the reading is a homotopy equivalence onto Y, hidden fibres are contractible and visible counts are kept. The stored-face copies of compact_topology are the case where the gadget is the whole cube.
- limits: Only poses reachable from a good start pose. Checked by program for n <= 3 and m <= 3 with an exponential gadget.
- for: M
- needs: quillen_fibre clause_splitting

### shape_from_circuit
- status: written
- where: research/universal/shape_from_circuit.md (Theorem B); lab/shape_from_circuit.py
- says: From a circuit with s gates on n switches alone, with no test for faces, m = n+1 copies give rules of at most three pieces with n + m(55n+4d+25) + n m(m-1) + m - 3 pieces and m(92n+8d+41) + 2n m(m-1) + m - 2 rules, d = s + O(n), whose poses reachable from a start pose are homotopy equivalent to the component of X(R) through the reading, with contractible hidden fibres and the same visible counts. Each copy holds a two-copy machine (as in compact_circuit) over the graph of a corner checker whose every step flips one bit of a code of 5n+2 bits; seen from the blank that graph is a tree, because the checker is deterministic and halts.
- limits: Only reachable poses; unreachable poses read illegal settings. Hidden work is exponential (2^n checker steps). d is described, not counted gate by gate. Program checks n <= 3, m <= 3, and the inner machine only for n = 1.
- for: M
- needs: checker_copies compact_topology clause_splitting quillen_fibre

### pspace_reach
- status: written
- where: research/universal/shape_from_circuit.md (Theorem C)
- says: The rules whose settings are read off the poses reachable from one start pose of machines of polynomial size are exactly PSPACE/poly, and exactly PSPACE for machines computable in polynomial time, when X(R) is connected. Whenever such a machine exists, one with the full shape exists.
- limits: The forward direction turns a polynomial-space decider into one-bit steps with two registers and four phases and then uses shape_from_circuit. The converse is Savitch's theorem. A start pose over r may need the advice when the accepting configuration of {r} is not explicit.
- for: M limit
- needs: shape_from_circuit

### all_poses_barrier
- status: written
- where: research/universal/shape_from_circuit.md (Theorem D)
- says: No family of machines of polynomial size for the universal rule (circuit code, input) can have, on all legal poses, both: every pose reads a legal setting, and every legal face is shown with all switches free over one hidden state, unless coNP is in NP/poly and the hierarchy collapses to Sigma3 (Yap 1983). The same holds on reachable poses if every face is reached by a play of polynomial length.
- limits: Conditional. Says nothing when faces are kept only up to homotopy on all legal poses, which is open.
- for: M limit
- needs: yap_nonuniform

## (b) index/lean.csv

No rows (no Lean file).

## (c) research/families.csv

checker_copies,Copies with hidden deterministic checkers keep the shape,universal/shape_from_circuit.md,Which hidden spaces may replace a face circuit?,logic,m copies with a hidden checker gadget and an active bit,one bit,reading of the visible bits,homotopy equivalence on reachable poses,copies and gadget size,proof and program,contractible blank component and contractible accepting sets give the full shape with m >= dim+1,only reachable poses and exponential hidden work,compact_topology compact_circuit
all_poses_barrier,All legal poses cannot show every face cheaply,universal/shape_from_circuit.md,Why restrict to reachable poses?,logic,polynomial machines for the universal rule,one bit,reading of the visible bits,fit and faces on all legal poses,polynomial size,proof,coNP in NP/poly would follow,conditional and silent about homotopy only,compact_topology

## (d) index/known.md

### yap_nonuniform
- source: C. K. Yap, Some consequences of non-uniform conditions on uniform classes, Theoretical Computer Science 26 (1983) 287-300
- gives: If coNP is contained in NP/poly (equivalently NP in coNP/poly) the polynomial hierarchy collapses to its third level. Cai, Chakaravarthy, Hemaspaandra and Ogihara (2003) improve the level to S2 of P^NP.
- leaves: Nothing about machines; used for all_poses_barrier.

### halting_trees
- source: M. Sipser, Halting space-bounded computations, Theoretical Computer Science 10 (1980); K.-J. Lange, P. McKenzie, A. Tapp, Reversible space equals deterministic space, J. Comput. System Sci. 60 (2000)
- gives: In the undirected configuration graph of a deterministic machine the component of a halting configuration is a tree, which can be walked in the same space.
- leaves: Nothing about cube complexes or readings; used for the checker gadget.

## (e) research/README.md topic table line

| Can the shape come from a circuit alone? | [Shape from a circuit alone](universal/shape_from_circuit.md) |

## (f) research/open_questions.md

Replace the first row of the universal table ("The solution space from a circuit alone") by:

| [The solution space from a circuit alone](universal/shape_from_circuit.md) | Copies with hidden deterministic checkers keep the full shape on the poses reachable from a start pose at polynomial size from the circuit alone (`shape_from_circuit`, written, no second reading). On all legal poses the strong form would put coNP in NP/poly (`all_poses_barrier`). | (M) Second reading of Theorems A and B, then count the gates of the circuit for Y. Ask whether the reading can be a homotopy equivalence on all legal poses, and whether hidden work can be polynomial when faces are kept only up to homotopy. |

Add a row:

| [Hidden work of the shape compiler](universal/shape_from_circuit.md) | Visible counts are kept, but a copy may need 2^n hidden steps. With polynomial hidden distance and faces shown with all switches free, coNP would lie in NP/poly. | (M cost) Is there a lower bound on hidden work when faces are kept only up to homotopy? |

## (g) index/dead_ends.md

### face_circuit_from_rule_circuit
- tried: Build the face tester D of compact_topology from the circuit C, or require every legal pose to read a legal setting and show every legal face with all switches free.
- fails: Face legality is coNP-complete, and the strong form on all legal poses would put coNP in NP/poly.
- instead: shape_from_circuit, with a hidden deterministic checker in each copy and the claim restricted to reachable poses.

### guessed_acceptance
- tried: Let a copy switch on at a face that its checker has not verified, or count unreachable checker states.
- fails: The program reads the illegal setting 11 of the path rule and gets wrong Betti numbers (1, 44) and 281 components.
- instead: Active only at the halting configuration of the run from the typed face, on poses reachable from the blank.
