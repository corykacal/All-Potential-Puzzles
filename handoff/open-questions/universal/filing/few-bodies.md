# Filing sheet: few bodies

State: note, Lean file and checker are complete. Lean accepts the file with the standard axioms. The note has had no second reading. The matching upper bound is treated separately in files named few_bodies_upper.

Files: research/universal/few_bodies.md, proofs/FewBodies.lean (imports CompactMachine), lab/few_bodies.py.

## index/theorems.md, after `few_bodies_easy`

### few_bodies_faces
- status: written
- where: research/universal/few_bodies.md; proofs/FewBodies.lean `faces_needed` `faces_exponential` `tetrahedra_needed` `faces_sliding`; lab/few_bodies.py
- says: A machine with m loose polyhedral bodies that do not touch, with F triangular faces in all and the walls included, has a free space with at most (2^8 F^2)^(6m) components, for arbitrary real coordinates. So a rule with K components needs log2 F at least log2 K/(12m) - 4. The rule "the two switches of every pair agree" on n switches has 2^(n/2) components and a circuit of 7n/2 gates. It needs at least 2^(n/(24m) - 4) faces with m bodies, while n/2 loose cubes with O(n) faces serve it. Polynomial size needs about n/log n bodies at least, and for this rule that order is enough.
- limits: The bound of Basu, Pollack and Roy is cited, and Lean takes it as a hypothesis. The description of the free space is a written proof. In this rule no move is possible. The exponent is known up to a factor of 4. If touching is allowed the bound is (2^17 N^2)^(6m) for N tetrahedra.
- for: A limit bound
- needs: sign_condition_count

### few_bodies_loops
- status: written
- where: research/universal/few_bodies.md; proofs/FewBodies.lean `loops_le`; lab/few_bodies.py
- says: The rule "at most one of p = n/2 pairs of switches disagrees" has a circuit of linear size and a connected complex of dimension two with (p-2) 2^(p-1) + 1 loops. A machine with m loose bodies and N tetrahedra whose free space keeps these loops has 2^(p-1) at most (2^17 N^2)^(6m). So the size that `one_body` leaves open must be exponential for some rules with small circuits.
- limits: Clearance model. Lean checks only the closed form. Connections alone do not force this.
- for: A limit bound
- needs: sign_condition_count

### few_bodies_readings
- status: written
- where: research/universal/few_bodies.md; proofs/FewBodies.lean `readings_needed` `markers_needed`
- says: If every switch is read by at most t polynomial tests of degree at most 3 in the pose, such as one marker point against t planes, a machine with m loose bodies shows at most (25(4nt+1))^(6m) settings, whatever its faces.
- limits: The bound of Basu, Pollack and Roy is cited, and Lean takes it as a hypothesis.
- for: A O limit bound
- needs: sign_condition_count

### shape_needs_twelfth
- status: written
- where: research/universal/few_bodies.md; lab/few_bodies.py
- says: Take n switches in blocks of four and allow one or two to be on in every block. The least number of loose bodies whose captive region is homotopy equivalent to the cubical complex of this rule is exactly n/12 rounded up, whatever the number of faces. That many bodies need only O(n) faces.
- limits: The lower half is the argument of mover_dimension. The upper half uses the written finite-lever construction for three planar graphs on one body.
- for: A limit bound
- needs: mover_dimension action_dimension

## index/lean.csv

FewBodies,pairs_apart pairs_circuit pairs_machine components_le faces_needed faces_exponential faces_sliding tetrahedra_needed loops_le readings_needed markers_needed hypotheses_hold,"The rule that the two switches of each of p pairs agree has 2^p components and a circuit of 7p NAND gates and a machine of 208p+10 short rules; a machine that serves a rule has at least as many components; given the published bound on sign conditions as a hypothesis m loose bodies with fewer than 2^r faces force p < 6m(2r+8); solids and motions are not in the file",CompactMachine,A limit bound

## index/known.md

### sign_condition_count
- cite: Basu, Pollack, Roy, On the Betti numbers of sign conditions, Proc. Amer. Math. Soc. 133 (2005) 965-974, https://www.math.purdue.edu/~sbasu/proc-ams.pdf
- says: Let s polynomials in k variables and the equations of a real variety of dimension k' have degree at most d. The i-th Betti numbers of all sign conditions on the variety add up to at most the sum over j from 0 to k'-i of C(s,j) 4^j d(2d-1)^(k-1) (Theorem 1.1). For one set given by "and" and "or" from weak inequalities, all Betti numbers add up to at most the double sum over i from 0 to k' and j from 0 to k'-i of C(s,j) 6^j d(2d-1)^(k-1) (Theorem 4.1).
- read: statements of the two theorems
- gives: Explicit bounds on components and loops of the free space of few bodies, independent of the coordinates.
- limits: Nothing about the number of bodies or about rules given by circuits. Gabrielov and Vorobjov (https://arxiv.org/abs/0710.3028, Theorem 6.3) treat arbitrary combinations with a constant that is not stated.
- use: `few_bodies_faces`, `few_bodies_loops`, `few_bodies_readings`.
- for: A limit bound
- where: research/universal/few_bodies.md

## index/dead_ends.md

### counting_for_few_bodies
- tried: Show by counting machines that few bodies are dear.
- why: Most rules need descriptions of about 2^n bits for every machine, with few or many parts, and most rules have no small circuit.
- where: research/universal/few_bodies.md
- instead: few_bodies_faces, which counts components of the free space for one rule with a small circuit.
- for: A limit

## index/plain_words.md

Add `few_bodies_faces` to a line on few parts or number of pieces.

## research/families.csv

few_bodies_faces,Few bodies need exponentially many faces,universal/few_bodies.md,What few bodies cost,motion,poses of m loose polyhedral bodies in fixed walls,slide and turn without touching,any reading,keep the settings of a pairs rule apart,triangular faces,proof,at least 2^(n/(24m)-4) faces for the rule that n/2 pairs of switches agree while n/2 cubes need O(n) faces,cites the bound of Basu Pollack and Roy and the exponent is known up to a factor of four,few_bodies_polynomial

## research/open_questions.md, replacement row

| [Few bodies or a compact machine, not both?](universal/few_bodies.md) | Answered for an explicit rule and without assumptions on complexity. The rule that the two switches of each of n/2 pairs agree has a linear circuit and a machine with n/2 loose cubes and O(n) faces. With m loose bodies it needs at least 2^(n/(24m) - 4) faces, for any coordinates (`few_bodies_faces`). Connected rules are as dear when loops are kept (`few_bodies_loops`). For the whole shape of another rule exactly n/12 bodies are needed, whatever their faces (`shape_needs_twelfth`). Under P ≠ PSPACE no polynomial recipe has a fixed number of bodies (`few_bodies_easy`). | (A limit) Get a second reading. Close the exponent for the pairs rule, between n/(24m) and n/(6m) when overlapping pieces are counted. Find a construction for every circuit that trades bodies for faces. Find an explicit rule that forces many digits. |

## Corrections to existing notes

1. research/background/motion.md, end of "Few bodies are easy".
   Old: `Few bodies remain possible when their shapes may have very many faces or digits.`
   New: `Few bodies remain possible when their shapes may have very many faces. For one simple rule exponentially many are needed, without any assumption ([what few bodies cost](../universal/few_bodies.md)).`
2. research/universal/subtheorems.md, line that begins "**The number of parts has to grow.**".
   Old: `So no fast recipe can turn every small circuit into a small machine with, say, 100 parts, unless P = PSPACE.`
   New: `So no fast recipe can turn every small circuit into a small machine with, say, 100 parts, unless P = PSPACE. Without that assumption, one rule with a linear circuit already needs about n/log n loose bodies at polynomial size (`few_bodies_faces`).`
3. index/theorems.md, `one_body`, limits. Add: `For some rules with small circuits the size must be exponential (few_bodies_loops).`
