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
- status: draft
- where: research/universal/shape_from_circuit.md (Theorem B); lab/shape_from_circuit.py
- says: From a circuit with s gates on n switches alone, n+1 copies, each the exact machine of small_exact_pictures for the configuration graph of a corner checker on pictures of 5n+2 bits, give three-piece rules with O(n^3 + n s) pieces whose poses reachable from a start pose are homotopy equivalent to the component of X(R) through the reading, with connected hidden fibres and the same visible counts. The hidden space of a copy seen from the blank is one tree because the checker is deterministic and halts.
- limits: Rests on the statement on paper in the header of NoIdleLoops.lean (the whole complex deforms onto the graph; rooms are contractible). Lean gives only the locking and the loops. Hidden work is exponential. Unreachable poses read illegal settings.
- for: M
- needs: checker_copies no_idle_loops_lean clause_splitting

### pspace_reach
- status: draft
- where: research/universal/shape_from_circuit.md (Theorem C)
- says: The rules whose settings are read off the poses reachable from one start pose of machines of polynomial size are exactly PSPACE/poly, and exactly PSPACE for machines computable in polynomial time, when X(R) is connected. Whenever such a machine exists, one with the full shape exists.
- limits: The forward direction has the dependency of shape_from_circuit. The converse is Savitch's theorem.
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

checker_copies,Copies with hidden deterministic checkers keep the shape,universal/shape_from_circuit.md,Which hidden spaces may replace a face circuit?,logic,m copies with a hidden checker gadget and an active bit,one bit,reading of the visible bits,homotopy equivalence on reachable poses,copies and gadget size,proof and program,contractible blank component and contractible accepting sets give the full shape with m >= dim+1,only reachable poses and exponential hidden work,compact_topology small_exact_pictures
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

| [The solution space from a circuit alone](universal/shape_from_circuit.md) | Copies with hidden deterministic checkers keep the full shape on the poses reachable from a start pose at polynomial size from the circuit alone, provided the statement on paper in NoIdleLoops.lean holds (`shape_from_circuit`, draft). On all legal poses the strong form would put coNP in NP/poly (`all_poses_barrier`). | (M) Prove (H1) and (H2) for the machine of `small_exact_pictures`, or embed the checker graph in a cube of bits at polynomial size with a direct proof that the Hamming graph of the codes is a subdivision of it. Then ask whether the reading can be a homotopy equivalence on all legal poses. |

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
