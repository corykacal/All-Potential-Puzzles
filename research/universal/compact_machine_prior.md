Status: PARTIAL. This is a literature check, not a new theorem. Verdicts: claim 1 (fit, connectivity and length at
polynomial size from a circuit) is PARTLY KNOWN; claim 2 (full homotopy type at polynomial size) has NO SOURCE FOUND
at polynomial size, although the same statement with no size bound is published; claim 3 (constant clearance rigid body
realization) is PARTLY KNOWN, and only at the level of reachability.

# P1. Prior work for the compact compiler: encodings that keep connectivity or topology, and universality for mechanisms



Subject: /home/user/unified/PC_universal/compact_compiler.md (Theorems 1 and 2, Lemma 1, mechanism Corollary) and the
note it relies on, research/universal/triangle_selector.md. I copied that note from the PC, read only, because it is not in the
snapshot.

## How the sources were read (read this first)

Papers were opened through a fetch tool that returns a model-written digest of the full text, together with short
verbatim fragments. So the theorem numbers and fragments below come from the full texts, but I did not read every line
myself. Before any of these is cited in print, a person should check each number against the PDF. Three reading levels:

- **Full text** (PDF or HTML fetched, targeted questions asked, theorem numbers returned). For long papers only the
  first 100,000 characters were read; those are marked "(first 100k)".
- **Abstract** (landing page only).
- **Secondary** (known to me or seen only as a search result or a citation; not opened).

arXiv downloads through curl are blocked in this container (proxy 403). The fetch tool worked for arxiv.org.

## Question 1. Encodings into 3-CNF that keep connectivity or topology

### 1a. Gopalan, Kolaitis, Maneva, Papadimitriou (GKMP). Full text.
"The connectivity of Boolean satisfiability: computational and structural dichotomies", ICALP 2006; SIAM J. Comput. 38(6),
2009. https://arxiv.org/abs/cs/0609072

- **Definition 3.1 (faithful expressibility).** R is faithfully expressible from S if some CNF(S) formula phi(x,y) has
  (i) R = {a : exists y, phi(a,y)}; (ii) for each a in R the witness graph G(phi(a,.)) is connected; (iii) if a, b in R
  differ in one coordinate, some w has phi(a,w) and phi(b,w). Later papers call this *structural expressibility*.
  **These three conditions are exactly items 1 and 2 of compact_compiler Theorem 1 (F and C).** Item 3 (registered
  length) follows from them: a path of solutions projects to a path of readings with no more registered flips, and
  (ii) with (iii) lift every reading path of length d to a solution path with exactly d registered flips.
- **Lemma 3.2 (composition).** Projections of paths in G(phi) are no longer. Connected pairs lift for every pair of
  witnesses. Corollary 3.3: CONN and ST-CONN reduce, and the diameter does not decrease.
- **Lemma 3.4.** If S is not tight, S3 (all 3-clauses) is faithfully expressible from S. Step 4 uses a gadget adapted
  from Hearn and Demaine.
- **Lemma 3.5 (splitting).** Every relation is faithfully expressible from S3. A k-clause becomes
  (x1 or x2 or y) and (not y or x3 or ... or xk). **This is compact_compiler Lemma 1 at the level of connectivity.** The
  expression starts from a CNF of R, so its size is at least the CNF size of R, which can be exponential in the arity.
- **Lemma 3.6 (PSPACE-hardness of ST-CONN and CONN for 3-CNF).** Reduction from a deterministic space-bounded Turing
  machine. Variables x(i,a), y(i), z(q) give a one-hot configuration. Each transition gets a transition variable t that
  relaxes the uniqueness clauses while t = 1. Pairwise clauses allow at most one t = 1. A clause forces the six changing
  variables through a fixed sequence of seven patterns while t = 1. Long clauses are then split by Lemma 3.5.
  **This is a connectivity-preserving encoding of one specific graph, the configuration graph, in which a legal step
  changes six variables. It is not an encoding of an arbitrary relation R on registered bits given by a circuit, and it
  does not keep single-bit registered adjacency.**
- **Lemma 3.7.** 3-CNFs on n variables with O(n^2) clauses whose solution graph is a path of length more than 2^(n/2).
- **Theorems 2.8, 2.9, 2.10.** Dichotomies: CONN in coNP or PSPACE-complete, ST-CONN in P or PSPACE-complete, diameter
  linear or exponential, according to tightness.
- The paper contains no circuit-to-CNF lemma and never mentions homotopy, topology or cubical complexes.

### 1b. Schwerdtfeger. Full text.
"A computational trichotomy for connectivity of Boolean satisfiability", https://arxiv.org/abs/1312.4524 (JSAT 2016,
venue from memory). Thesis "Connectivity of Boolean satisfiability", https://arxiv.org/abs/1510.06700 (first 100k).
"The connectivity of Boolean satisfiability: dichotomies for formulas and circuits", https://arxiv.org/abs/1312.6679.

- Section 3.1 of 1312.4524: **GKMP Lemma 3.2 "is only correct for formulas without constants, where no variable is used
  more than once in any constraint"** (Example 10 is a counterexample). Corollary 3.3 and Lemma 3.4 are revised.
  Theorem 2.7 (corrected): if S is not safely tight, every relation is structurally expressible from S. Theorem 13: the
  trichotomy P / coNP-complete / PSPACE-complete.
  *Relevance:* compact_compiler Lemma 1 already assumes distinct variables in each clause. Any later use of composition
  must check this restriction too.
- 1312.6679, Theorem 5: connectivity for B-circuits and B-formulas (Post's lattice) is in P with linear diameter when
  B is contained in M, L or S0. Otherwise it is PSPACE-complete and some functions have exponential diameter. **It studies the
  solution graph of the function a circuit computes on its input variables. It has no circuit-to-CNF encoding.**
  Tseitin is not mentioned. Hardness goes from 3-CNF to circuits, the opposite direction to compact_compiler.

### 1c. Mouawad, Nishimura, Pathak, Raman. Full text.
"Shortest reconfiguration paths in the solution space of Boolean formulas", ICALP 2015; SIAM J. Discrete Math. 2017,
https://arxiv.org/abs/1404.3801, https://epubs.siam.org/doi/10.1137/16M1065288

- Theorem 1: the shortest path problem is in P for navigable S, NP-complete for tight but not navigable S, and otherwise
  PSPACE-complete. The example R = {000,001,101,111,110} has distance 4 between assignments at Hamming distance 2.
- There is no distance-preserving notion of expressibility, no circuits and no homotopy. *Relevance to L:* preserving
  registered length, as Theorem 1 item 3 does, does not make shortest solutions easy to find in the compiled 3-CNF.

### 1d. Other reconfiguration work
- Ito, Demaine, Harvey, Papadimitriou, Sideri, Uehara, Uno, "On the complexity of reconfiguration problems", TCS 412
  (2011), ISAAC 2008. Full text (TCS preprint):
  https://www.cs.ubc.ca/~nickhar/papers/Reconfiguration/Reconfiguration-TCS.pdf . Theorem 1 (power supply) reduces from
  SAT reconfiguration, citing GKMP. Theorem 2 (independent set, clique, vertex cover, set cover, integer programming) is
  PSPACE-complete. Its reductions preserve existence of a path; they are not presented as general encodings.
- Bonsma and Cereceda, "Finding paths between graph colourings: PSPACE-completeness and superpolynomial distances",
  MFCS 2007; TCS 410 (2009) (venue from memory). Full text (2007 preprint): https://core.ac.uk/download/484089653.pdf .
  Theorem 1.3: k-Colour Path is PSPACE-complete for k >= 4, also bipartite, planar 4 <= k <= 6, bipartite planar k = 4.
  Theorem 1.4: colourings at distance Omega(2^N) in graphs of size O(N^2). Reduction from Sliding Tokens (NCL).
- **Hirahara and Ohsaka**, "Probabilistically checkable reconfiguration proofs and inapproximability of reconfiguration
  problems", STOC 2024, https://arxiv.org/abs/2401.00474 . Full text (HTML v1). Section 5.2 reduces SUCCINCT GRAPH
  REACHABILITY (edges decided by a circuit; Proposition 5.3) to a reconfiguration CSP. A proof is f∘g∘π, two encoded
  endpoints plus a PCPP proof. The text says **"During f = ⊥^n or g = ⊥^n, the contents of π can be modified arbitrarily
  without being rejected"** (Lemma 5.4, completeness; Lemma 5.5, soundness). **This is the same idea as the
  compact_compiler exchange: blank one copy, rewrite the certificate, restore.** Differences: it aims at gap versions
  (PCRP, Theorem 5.1), uses alphabet {0,1,⊥}, and keeps only start-to-goal reachability of a succinct graph. It does not
  claim fit onto registered bits, connected fibres, or topology.
- Ohsaka, "Yet another simple proof of the PCRP theorem", ICALP 2025,
  https://drops.dagstuhl.de/storage/00lipics/lipics-vol334-icalp2025/LIPIcs.ICALP.2025.122/LIPIcs.ICALP.2025.122.pdf
  (first 100k). It removes ⊥ and uses reconfigurable codes (Lemma 3.5). It is also reachability and gap only.
- Ohsaka, "Gap preserving reductions between reconfiguration problems", STACS 2023, https://arxiv.org/abs/2212.04207 .
  Full text. Section 3.1 "reconfigurable SAT encoding": Claim 3.5 reconfigures between any two encodings; Claim 3.3
  gives clause count m <= W^q 2^{qW} |E|, a truth-table construction for constant arity q. Claim 3.4 cites GKMP Lemma 3.5
  for splitting to 3-SAT.
- Wrochna, "Homomorphism reconfiguration via homotopy", STACS 2015, https://arxiv.org/abs/1408.2812 . Secondary, not
  opened. It uses topology to solve reconfiguration but does not encode relations.

### 1e. Topology of CSP solution spaces
- **Schnider and Weber**, "A topological version of Schaefer's dichotomy theorem", SoCG 2024, LIPIcs 293, 77:1-77:16,
  https://doi.org/10.4230/LIPIcs.SoCG.2024.77 ; arXiv https://arxiv.org/abs/2307.03446 . Full text (both).
  - The space is the same as here: I(Sat(Phi)), the induced cubical complex of the satisfying vertices of {0,1}^d
    (Definitions 1.4 and 1.5 in the arXiv version). This is X(R) in TARGETS.md.
  - arXiv Lemma 2.1 (SoCG Lemma 13): every compact semialgebraic set is homeomorphic to some I(V).
    Lemma 2.2 (SoCG 14): SAT is homeomorphism-universal. Lemma 2.3 (SoCG 15): 3-SAT is projection-universal.
    **Lemma 2.5 (SoCG 16): 3-SAT is homotopy-universal.** The proof splits clauses with auxiliary variables and uses
    Lemma 2.4, a Smale/Vietoris mapping theorem taken from Bertschinger et al. (a proper surjection with contractible
    point preimages is a homotopy equivalence). Lemma 2.7 uses the same argument for another clause replacement.
    **This is compact_compiler Lemma 1 at the homotopy level, proved by point preimages instead of Quillen's lemma over
    faces.** The compact_compiler version adds that preimages over a fixed reading keep their homotopy type. That
    extension is small.
  - **No size bound.** The CNF for V comes from "building a DNF formula and converting it to CNF", and no bound on d,
    the variables or the clauses is stated. There are no circuits.
  - Theorem 1.11: projection universality holds exactly for the Schaefer NP-complete cases. Theorem 1.13:
    homotopy universality for p-POS-n-NEG-k-SAT. 1-IN-3-SAT is NP-complete but has contractible components
    (Lemma 3.15). Corollary 3.10: 2-SAT, Horn and dual-Horn have vanishing higher homology. Lemma 3.3: affine instances
    are homotopy discrete. Their open question asks for finer topological complexity measures.
- **Meyer and Opršal**, "A topological proof of the Hell–Nešetřil dichotomy", https://arxiv.org/abs/2409.12627 (SODA 2025,
  venue from memory). Full text. Theorem 3.2: a finite poset with a sub-Taylor polymorphism has trivial homotopy groups.
  Corollary 5.1: if H has a Taylor polymorphism, every component of Hom(G,H) is contractible.
- **Meyer**, "A dichotomy for finite abstract simplicial complexes", https://arxiv.org/abs/2408.08199 (first 100k).
  Theorem 3.1: every finite abstract simplicial complex is Hom-contractible or Hom-universal (every finite simplicial
  complex appears up to homotopy). Lemma 7.5: one-dimensional pp-interpretations preserve homotopy type, using explicit
  maps and a straight-line homotopy. Lemma 7.6: 3-SAT is Hom-universal, citing Schnider–Weber. **No size bound is
  visible.**
- Kent-Dobias, "On the topology of solutions to random continuous constraint satisfaction problems", SciPost Phys. 18,
  158 (2025), https://arxiv.org/abs/2409.12781 . Abstract only. It computes the average Euler characteristic of random
  solution manifolds and is not relevant to exact encodings. (The task brief attributed this title to Schnider and
  Weber; the author is Kent-Dobias.)
- Related universality for geometric solution spaces: Stade and Tucker-Foltz, "Topological universality of the art
  gallery problem", https://arxiv.org/abs/2202.11076 . Full text. Theorem 1.1: every nonempty compact semialgebraic set
  is homeomorphic to the solution space of some polygon. No general size bound; O(g) vertices for surfaces (Theorem 3.1).
  Bertschinger et al., "Topological art in simple galleries" (SOSA 2022). Secondary, cited by Schnider–Weber.

### Answer to question 1
- **Connectivity (F+C, and hence registered length):** published as a notion (GKMP Definition 3.1, faithful or
  structural expressibility) and as a construction from a CNF or from constraint relations (Lemmas 3.4 and 3.5). Both
  are polynomial in the CNF, not in a circuit. A polynomial-size connectivity-preserving encoding of a TM configuration
  graph exists (GKMP Lemma 3.6). An exact analogue of the exchange trick exists for succinct graph reachability
  (Hirahara–Ohsaka Section 5.2), but it keeps only reachability.
  **I found no source that states: every relation decided by a circuit C is faithfully expressible by a 3-CNF of size
  poly(n,|C|).** Experts would probably find it a short exercise from these ingredients. It should be presented as a
  small lemma with these citations, not as a new technique.
- **Homotopy type of the cubical complex:** the same complex, the clause-splitting lemma and homotopy universality of
  3-SAT are published (Schnider–Weber; Meyer). **None of the sources I read states a size bound, and none starts
  from a circuit or a face oracle.**

## Question 2. Hardness and universality for physical mechanisms

- **Hearn and Demaine**, "PSPACE-completeness of sliding-block puzzles and other problems through the nondeterministic
  constraint logic model of computation", TCS 343 (2005) (venue from memory), https://arxiv.org/abs/cs/0205005 .
  Abstract only. Reversing one edge in NCL is PSPACE-complete, also for planar and restricted cases. Sliding-block
  puzzles with 1x2 blocks, Rush Hour and Sokoban are PSPACE-complete or hard. The book "Games, Puzzles, and Computation"
  (2009) is secondary. Reductions keep reachability only.
- **Kapovich and Millson**, "Universality theorems for configuration spaces of planar linkages", Topology 41 (2002),
  https://arxiv.org/abs/math/9803150 , https://www.math.ucdavis.edu/~kapovich/EPR/KM_2002.pdf (first 100k).
  Theorem B: for compact real algebraic X there is a linkage whose moduli space is Nash isomorphic to a disjoint union of
  finitely many copies of X. Corollary C: every compact smooth manifold is diffeomorphic to a union of copies of a linkage
  moduli space; Remark 1.3 explains why copies are forced. Thurston's earlier unpublished version is discussed. Bars may
  cross. No size bound is visible.
- **King**, "Planar linkages and algebraic sets", https://arxiv.org/abs/math/9807023 (Turkish J. Math. 1999, from
  memory). Full text. Theorem 1 restates Kapovich–Millson. Theorem 3: for compact quasialgebraic X there is a *cabled*
  linkage with C(L) analytically isomorphic to X, with no copies. Corollary 3.1: cabled linkage spaces are exactly
  X x R^{2k}. Also cited: every compact semialgebraic set is the semiconfiguration space of a linkage. No size bounds.
  King, "Configuration spaces of linkages in R^n", https://arxiv.org/abs/math/9811138 , was not opened (triangle_selector.md
  cites it).
- **Jordan and Steiner**, "Configuration spaces of mechanical linkages", Discrete Comput. Geom. 22 (1999) 297–315,
  https://doi.org/10.1007/PL00009462 . Abstract only. A constructive homeomorphism between any compact real algebraic
  variety and some components of a linkage configuration space.
- **Abel, Demaine, Demaine, Eisenstat, Lynch, Schardl**, "Who needs crossings? Noncrossing linkages are universal, and
  deciding (global) rigidity is hard", SoCG 2016 and J. Comput. Geom. 16(1) (2025), https://arxiv.org/abs/2510.17737
  (first 100k). Theorem 4.8: the proper subsets of the plane drawable by globally noncrossing linkages are exactly the
  compact semialgebraic sets. Main Theorem 2.14: the size is O(poly(md, d^d, s)); every edge is at least 1/D long and the
  minimum feature size is at least 1/D, where D depends on s, m and d. **It is about the traced set, not the homotopy
  type of the configuration space.** The paper defines perfect drawing (Definition 2.12, a homeomorphism of Conf(L) with
  the trace), but the main theorem asserts only liftable and rigid drawing. Nine realization and rigidity problems are
  ∃R- or ∀R-complete.
- **Demaine, Hendrickson, Lynch**, "Toward a general complexity theory of motion planning: characterizing which gadgets
  make games hard", ITCS 2020, https://arxiv.org/abs/1812.03592 , https://erikdemaine.org/papers/Gadgets_ITCS2020/paper.pdf
  (first 100k). Theorem 2: k-tunnel gadgets without interacting tunnels are in NL. Corollary 7: every interacting k-tunnel
  reversible deterministic gadget gives PSPACE-complete 1-player motion planning; Theorem 10 is the planar version.
  Theorem 3: each such gadget simulates a locking 2-toggle. Simulation does not keep timing ("4 or 6 transitions").
- **Chung, Demaine, Diomidova, Hendrickson, Hu, Layers, Lynch, Nag**, "Gadgets and gizmos: a formal model of simulation
  in the gadget framework for motion planning", https://arxiv.org/abs/2612.10147 (first 100k; earlier MIT MEng thesis by
  Hendrickson 2021). Definition 3.15: simulation is tensor product, quotient and subgizmo. Lemma 3.2: simulation gives
  log-space reductions. Theorem 3.29: regular gizmos are closed under finite simulation. **Gizmos are sets of traversal
  sequences, so this is a trace-level notion. It does not mention configuration-space topology or lengths.**
- **Viglietta**, "Gaming is a hard job, but someone has to do it!", FUN 2012, https://arxiv.org/abs/1201.4995 . Full
  text. Metatheorems 1 to 5 cover single-use paths, tokens, keys, pressure plates and k-buttons (PSPACE-hard for doors
  with two plates, and for k >= 3 buttons). Reachability only.
- **Demaine, Demaine, Uehara**, "Any monotone Boolean function can be realized by interlocked polygons", CCCG 2010;
  Algorithms 5(1) (2012) 148–157, https://erikdemaine.org/papers/InterlockedPolygons_Algorithms/ . Abstract only. O(n)
  polygons realize any monotone Boolean function through which subsets can be separated. Deciding interlock is
  PSPACE-complete.
- **Abrahamsen, Kleist, Löffler, Schlipf, Schulz, Stade**, "Reconfiguration of unit squares and disks: PSPACE-hardness in
  simple settings", https://arxiv.org/abs/2412.21017 . Full text. This is the closest physical precedent for claim 3.
  Theorem 1: reconfiguration of MONOTONE-PLANAR-3-SAT is PSPACE-complete (from NCL). Theorem 2: 8x8 squares in a simple
  grid polygon. Lemma 7: each square keeps its reference center and only shifts near it, so square positions encode
  variable values, much like guided sliders. Theorem 4: unit disks in a polygon with holes, with slack about 0.1.
  Only the two-configuration (st) question is claimed. There is no topology, no length and no perturbation analysis for
  the squares.
- "Any regular polyhedron can transform to another by O(1) refoldings", https://arxiv.org/abs/2109.03997 . Title only.
  It is about unfolding and refolding surfaces and is not relevant here.
- Classical motion planning hardness (secondary, not opened): Reif 1979 (generalized movers, PSPACE-hard); Hopcroft,
  Schwartz and Sharir 1984 (warehouseman's problem for rectangles); Hopcroft, Joseph and Whitesides 1984 (planar linkage
  reachability); Solovey and Halperin (unlabeled unit squares); Brocken et al., FUN 2021 (k-colored discs),
  https://arxiv.org/abs/2004.12144 . All are about reachability.
- Hard discs and squares as topological objects (secondary): Carlsson, Gorham, Kahle, Mason, https://arxiv.org/abs/1108.5719 ;
  Baryshnikov, Bubenik, Kahle (IMRN 2014); Alpert, Bauer, Kahle, MacPherson, Spendlove, "Homology of configuration spaces
  of hard squares in a rectangle", https://arxiv.org/abs/2010.14480 . These compute particular spaces. **In two
  extended searches I found no universality theorem for configuration spaces of hard bodies (discs, squares, polyhedra
  with contact).**
- Realization-space universality (Mnëv; Richter-Gebert, 4-polytopes; Adiprasito–Padrol, neighborly polytopes; Dobbins,
  Holmsen, Hubard, "Realization spaces of arrangements of convex bodies", SoCG 2015) appeared in search. These are
  parameter spaces, not mechanisms, and were not opened.

## Question 3. Verdicts on the three claims

**Claim 1. F + C + L at polynomial size from a circuit (compact_compiler Theorem 1, items 1 to 3). PARTLY KNOWN.**
- Known: the exact property, under the names faithful or structural expressibility (GKMP Definition 3.1, with
  Schwerdtfeger's corrected composition), and the fact that it keeps registered distance (GKMP Lemma 3.2 with
  conditions (ii) and (iii)). Also known: clause splitting (GKMP Lemma 3.5), a polynomial connectivity-preserving
  encoding of TM configuration graphs (GKMP Lemma 3.6), and the blank-one-copy exchange for circuit-described graphs
  (Hirahara–Ohsaka Section 5.2, for reachability only).
- Not found: a statement that any R decided by a circuit C has a faithful 3-CNF expression of size O(n+|C|). Published
  expressions either start from a CNF or truth table of R (exponential in general) or encode a configuration graph whose
  steps are not single registered flips.
- Item 4 of Theorem 1 (homotopy type of the move graph) is the one-dimensional case of claim 2.
- Registered length with hidden moves free follows from faithfulness. Total length, counting hidden moves, is only
  bounded above (GKMP Corollary 3.3: the diameter does not decrease).

**Claim 2. Full homotopy type at polynomial size (Theorem 2). NO SOURCE FOUND at polynomial size; the size-free
version is KNOWN.**
- Known: homotopy universality of 3-SAT for the same cubical complex (Schnider–Weber Lemma 2.5, SoCG Lemma 16; Meyer
  Theorem 3.1 and Lemma 7.6), and the homotopy-level splitting lemma (Schnider–Weber Lemmas 2.4, 2.5 and 2.7).
  Contractibility of components for tractable templates (Meyer–Opršal Corollary 5.1; Schnider–Weber Section 3) shows why
  any homotopy-universal target must be NP-hard.
- Not found: any size bound, any input given as a circuit for R or for face legality, the reading map itself being the
  equivalence, or the fixed-dimension corollary (|D| = O(2^k |C| + poly(n))). The copies-and-chains construction and the
  Q(m,k) contractibility argument do not appear in the sources read.
- compact_compiler.md already marks topology from a circuit alone at polynomial size as open. I found nothing that
  settles it either way.

**Claim 3. Constant clearance rigid body realization (the mechanism Corollary through triangle_selector.md). PARTLY
KNOWN, at reachability level only.**
- Known: rigid bodies of constant feature size realize 3-SAT reconfiguration for reachability. Hearn–Demaine use 1x2
  sliding blocks (via NCL). Abrahamsen et al. use 8x8 squares in a simple grid polygon for monotone planar 3-SAT, each
  square confined near its reference center, and unit disks with slack about 0.1. Both are polynomial size. Linkages
  realize full topology (King Theorem 3: analytic isomorphism for cabled linkages; Kapovich–Millson Theorem B: up to
  copies; Jordan–Steiner), but bars may cross, there is no clearance and no size bound. Noncrossing linkages with
  minimum feature 1/D are known only for the traced set (Abel et al. Main Theorem 2.14 and Theorem 4.8).
- Not found: a rigid-body mechanism with bounded contacts and constant clearance whose configuration space is homotopy
  equivalent to X(R) for every 3-CNF, with the equivalence compatible with the reading. No source keeps more than
  reachability in a contact mechanism.
- Differences to state honestly when citing:
  1. triangle_selector uses ideal prismatic guides for every bar and plate. Abrahamsen et al. use loose squares in a
     polygon, which is a weaker physical assumption but a weaker preserved property.
  2. triangle_selector's tolerance is only an independent lateral tip shift e < 0.5 mm (with a sharp example at e = 0.5)
     plus scalar threshold changes. It is not a general clearance under arbitrary perturbation.
  3. Bars span all clause columns, so clearance is constant relative to the smallest feature but of order 1/poly
     relative to the overall size.
  4. Every hidden variable of the compiled 3-CNF is a physical bar that the player must be able to operate.

## Suggested wording for compact_compiler.md

"Items 1 to 3 of Theorem 1 say that R is faithfully (structurally) expressible in the sense of Gopalan, Kolaitis,
Maneva and Papadimitriou (Definition 3.1), by a 3-CNF of size O(n+|C|). Lemma 1 is the homotopy form of their Lemma 3.5;
Schnider and Weber (SoCG 2024, Lemma 16) use the same step. The exchange between two copies resembles the ⊥ transit of
Hirahara and Ohsaka (STOC 2024, Section 5.2), which keeps only reachability. Homotopy universality of 3-SAT without a
size bound is due to Schnider and Weber; the new content of Theorem 2 is the size bound from a face circuit."

## Attack on this note

- Digest reading. Theorem numbers came from a fetch tool's digest of the full texts. The arXiv and SoCG numberings of
  Schnider–Weber differ (2.5 versus 16). Check every number in the PDF before citing.
- Search gaps. A "folklore" statement of claim 1 could sit in a reconfiguration survey I did not open, for example
  Nishimura, "Introduction to reconfiguration" (Algorithms 2018), or van den Heuvel's 2013 survey. Also unread: the last
  chapters of the Schwerdtfeger thesis, the second half of Meyer 2408.08199, and the Schnider–Weber appendix with the
  proof of Lemma 16 (which could contain a size remark). These are the most likely places where claims 1 or 2 could
  already appear.
- Hard-body universality was searched twice in extended mode with no hit. That is evidence of absence only at search
  depth.
- Venues marked "from memory" were not confirmed on a publisher page.

## Dependencies

compact_compiler.md (read, not rechecked), triangle_selector.md (copied read only from the PC), TARGETS.md files. No
checker scripts: this task has no computation.
