# How to merge solving_rules

New files: `research/solving_rules.md` (place it at `research/universal/solving_rules.md`, its links assume that), `lab/solving_rules.py`, `lab/test_solving_rules.py`, `proofs/SolvingRules.lean`. `SolvingRules.lean` needs `Unwind.lean` in front of it. Leave out `scratch/`.

## (a) index/theorems.md, section "Rules between pairs of bars"

### half_dimension
- status: written
- where: research/universal/solving_rules.md
- says: Let N parts move on tracks, c of them with a ring, with rules on single parts and pairs. Every piece of the space of poses is homotopy equivalent to a finite complex of dimension at most (N+c)/2. For straight bars and branched tracks without rings this is N/2.
- limits: Rules on three parts at once are not covered.
- for: M limit bound

### solving_rules
- status: written
- where: research/universal/solving_rules.md; lab/solving_rules.py
- says: The number of continuous solving rules a piece needs is TC + 1. N straight bars have TC at most 2 floor(N/2), and every value from 0 to that number occurs. With c of N tracks containing a ring the bound is 2 floor((N+c)/2), and again every value occurs. N dials with N at least 2 reach exactly the values 0 to 2N-2.
- limits: No general formula for a given machine.
- for: M bound
- needs: half_dimension

### count_the_loops
- status: written
- where: research/universal/solving_rules.md; lab/solving_rules.py `count_rules`
- says: For parts on tracks with rules on pairs TC is 0, 1 or at least 2 exactly when the rank of the first homology of the piece is 0, 1 or at least 2. So up to three straight bars have TC = min(rank, 2). Two commuting families of p and q closed plays with independent winding numbers give TC at least p+q.
- limits: Beyond the value 1 only bounds for four or more bars.
- for: M bound
- needs: half_dimension unwind guide_limit

### rules_pspace
- status: written
- where: research/universal/solving_rules.md; lab/solving_rules.py `head_machine`
- says: From the list of pair contacts of straight bars with at most five places it is PSPACE-complete whether one solving rule is enough, in other words whether the piece of a given pose can be shrunk to a point. It is also PSPACE-complete whether two rules are enough. For every d below 1 it is PSPACE-hard to tell machines that need one rule from machines with N bars that need more than dN. From the list of poses the first two questions take polynomial time.
- limits: Whether TC at most t is decidable for larger t is open.
- for: M limit
- needs: solving_rules count_the_loops tracks_same_shape

### loose_rules
- status: written
- where: research/universal/solving_rules.md
- says: The space of positions of N loose rigid polyhedral parts that turn and slide in space has no homology above degree 5N, with any local coefficients, and TC at most 10N. Sliding in space or turning and sliding in the plane gives 2N and 4N, sliding in the plane N and 2N, sliding along one common direction 0 and 0. All five bounds on TC are reached for every N.
- limits: The examples for the full bound in space use walls in several pieces. With walls and parts each in one piece the largest TC lies between 8N and 10N.
- for: A limit bound
- plain: room, tunnel, box, loose

### one_steady_rule
- status: lean
- where: proofs/SolvingRules.lean `one_rule_iff` `one_rule_shrinks`; research/universal/solving_rules.md
- says: With rules on one or two parts, one solving rule that follows single steps of start and goal answers all questions in a piece exactly when every closed play shrinks. One such rule for all goals from a single start already forces this.
- limits: Lean treats one rule only. That several step rules agree with several continuous rules is written.
- for: M
- needs: unwind

## (b) index/lean.csv

```csv
SolvingRules,one_rule_iff one_rule_shrinks,One solving rule that follows single steps answers all questions in a piece exactly when every closed play can be shrunk and one start with all goals already forces this,Unwind,M
```

## (c) research/families.csv

```csv
half_dimension,Homotopy dimension at most half the number of bars,universal/solving_rules.md,Counting the steps down,motion,parts on tracks with rules on pairs,move one part across one gap,all positions,bound the dimension of the space up to homotopy,number of parts,proof,every piece is homotopy equivalent to a complex of dimension at most half of N plus the number of tracks with a ring,rules on at most two parts,half_the_bars solving_rules
solving_rules,Number of continuous solving rules,universal/solving_rules.md,Every number up to the bound,motion,straight bars and dials with rules on pairs,continuous joint motion,start and goal pose,answer all questions with rules that do not jump,number of rules,proof,TC of N straight bars takes exactly the values from 0 to twice the floor of N over 2,no general formula for a given machine,half_dimension count_the_loops rules_pspace
count_the_loops,One two or at least three rules,universal/solving_rules.md,Count the loops,motion,parts on tracks with rules on pairs,continuous joint motion,list of poses,find the number of rules,rank of first homology,proof,no loop needs one rule one loop needs two and two or more need at least three,exact value only up to three straight bars,solving_rules unwind
rules_pspace,Counting solving rules from the contacts,universal/solving_rules.md,How hard it is to count,motion,straight bars with at most five places and pair contacts,move one bar by one place,tables of contacts and one pose,decide how many rules are needed,computation,proof,PSPACE-complete for one rule and for two rules and hard to approximate,decidability for larger numbers is open,solving_rules three_position_hardness
loose_rules,Solving rules for loose solid parts,universal/solving_rules.md,Loose parts,motion,loose polyhedral parts among fixed walls,translate and rotate freely,full pose,answer all questions with rules that do not jump,number of rules,proof,ten N plus one rules suffice for N parts that turn in space and some rooms need them all,walls in one piece leave a range from 8N to 10N,one_body mover_dimension solving_rules
one_steady_rule,When one steady rule is enough,universal/solving_rules.md,Rules made of steps,motion,parts on tracks with rules on one or two parts,move one part across one gap,start and goal pose,answer all questions by one rule that follows single steps,number of rules,lean,possible exactly when every closed play shrinks,one rule only,unwind solving_rules
```

## (d) index/known.md, new section "Solving without jumps"

### topological_complexity
- cite: Farber, Topological complexity of motion planning, https://arxiv.org/abs/math/0111197, and Instabilities of robot motion, https://arxiv.org/pdf/cs/0205015
- says: The least number of continuous rules that answer all questions start to goal is a homotopy invariant, bounded by twice the dimension and from below by products of zero divisors. In every complete plan at least that many rules meet at some question (Theorem 6.2 of the second paper). A point among polyhedral obstacles in space needs at most five rules (Theorem 11.1).
- gives: The number behind `solving_rules`. Turning parts, contacts between parts and machines with pair rules are not treated.
- for: M A bound
- where: research/universal/solving_rules.md
- read: abstract of the first, statements of the second

### artin_rules
- cite: Grant, Lupton, Oprea, New lower bounds for the topological complexity of aspherical spaces, https://arxiv.org/abs/1309.4192, and Dranishnikov, Sadykov, The topological complexity of the free product, https://arxiv.org/abs/1710.04711
- says: TC of a group is at least cd(A x B) when no nontrivial element of A is conjugate into B (Theorem 1.1). For a right-angled Artin group TC is the largest number of generators in two cliques (Cohen and Pruidze, quoted as Theorem 3.1). TC of the free product of Z^m and Z^n is m+n (Corollary 4 of the second paper).
- gives: Lower bounds for pieces. The formula does not bound subgroups, and groups of puzzles are only subgroups.
- for: M bound
- where: research/universal/solving_rules.md
- read: statements

### hyperbolic_rules
- cite: Dranishnikov, On topological complexity of hyperbolic groups, https://arxiv.org/abs/1904.06720, and Cohen, Vandembroucq, Topological complexity of the Klein bottle, https://arxiv.org/abs/1612.03133
- says: A torsion-free hyperbolic group of dimension n has TC 2n. All closed surfaces without orientation except the projective plane have TC 4.
- gives: Seven rules for the twelve lamps on a dodecahedron and five for surfaces.
- for: M example
- where: research/universal/solving_rules.md
- read: abstract and statements

### graph_rules
- cite: Knudsen, Farber's conjecture for planar graphs, https://arxiv.org/abs/2010.13530, and a survey of the topic, https://arxiv.org/abs/2402.03022
- says: Ordered tokens on a planar graph have, generically, the largest possible TC.
- gives: The analogue for tokens. Bars with arbitrary pair rules are not covered.
- for: bound
- where: research/universal/solving_rules.md
- read: abstract

## (e) research/README.md, topic table

| How many solving rules without sudden jumps does a puzzle need? | [Solving rules](universal/solving_rules.md) · [Machines and counts](../lab/solving_rules.py) · [Checker](../lab/test_solving_rules.py) |

## (f) research/open_questions.md

| [Number of solving rules, exact value](universal/solving_rules.md) | TC of a piece is 0, 1 or at least 2 by the number of loops, and at most twice the floor of N/2. | (M bound) Find TC for four straight bars. The values 2, 3 and 4 occur. Decide whether TC is 4 whenever two commuting pairs of plays have independent winding numbers or the group contains a product of two free groups, and 2 or 3 otherwise. |
| [Solving rules with walls in one piece](universal/solving_rules.md) | One box needs up to eleven rules with floating walls and nine with connected walls. | (A bound) Decide whether TC 9 or 10 occurs when the walls and the part are each connected. Top cohomology then vanishes, so start with local coefficients. |
| [Is the number of solving rules computable?](universal/solving_rules.md) | One or two rules are PSPACE-complete to recognize. | (limit) Decide whether TC at most t is decidable for groups of pair machines. |
| [Solving rules, second reading](universal/solving_rules.md) | Theorems 1 to 6 are written. | (M A) Read the lemma on colours and the proof for loose parts first. |

`half_dimension` strengthens the first sentence of `half_the_bars`: the bound holds for the homotopy type and for local coefficients.

## (g) index/dead_ends.md

### parity_rules
- tried: Count solving rules for whole steps by sorting single questions into classes and asking for steadiness inside each class.
- why: Sorting by the parity of all coordinates leaves no two neighbouring questions in one class, so two classes work for every machine of straight bars.
- where: research/universal/solving_rules.md
- instead: Ask that every step, square and cube of questions lies in the domain of one rule, as in Theorem 6 there.
- for: M
