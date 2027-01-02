# Mechanism size and the memory needed to check the rules

Status of this file: plan only. No step below has a written proof, and no program or Lean file exists. Treat the claim as a conjecture.

## The claim in one sentence

A family of symmetric puzzles Z_n on n-bit codes has mechanisms of polynomial size that show Z_n with exact
move counts if and only if its step relation E_n is decided in polynomial space with polynomial advice
(the class PSPACE/poly).

## Plan of the proof

1. Definitions: mechanism, reading by closed windows, shown word of a motion, "shows Z with exact counts".
   With closed and pairwise disjoint windows, every continuous motion has a finite shown word
   (two disjoint compact sets of times lie at a positive distance).
2. Construction (logic level): registers A and B, a flag f, a deterministic step machine with a start
   state and terminal accepting states. Shown position is A when f = 0 and B when f = 1.
   The undirected component of the start configuration of a deterministic machine contains an
   accepting terminal configuration exactly when the run accepts (Sipser's tree argument).
   Reversibility is not needed for this; it makes the component a path.
3. Necessity: from a mechanism of polynomial size one decides E_n in polynomial space by the
   existential theory of the reals and roadmaps (Canny 1988, Renegar 1992, Basu, Pollack and Roy).
4. Counting: a mechanism described by b bits gives at most 2^b puzzles.
5. One latch: directed relations.

Related earlier draft in the library: Theorem C of handoff/puzzle-motion-3/shape_from_circuit
(reachable settings of polynomial-size bit machines are exactly PSPACE/poly). That statement concerns
the set of shown settings, not the step relation with exact counts, and it is not about turning parts.
