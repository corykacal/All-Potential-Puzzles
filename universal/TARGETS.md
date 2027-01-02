# Universal manifestation: definitions and wave 1 targets

Working document. Nothing below marked TARGET is established.

## Definitions

**Puzzle.** P = (n, R, s, T). Positions are x in {0,1}^n (or a product of finite paths
[0..m_i]). R is the legal set. A move changes one coordinate by one step and stays in R.
s is the start and T the goal set. X(R) is the cubical complex of all closed grid faces
whose every corner is in R. Its 1-skeleton is the move graph. Loops in X(R) record
essentially different ways round, after commuting independent moves.

**Description.** R is given by a list of local rules or by a Boolean circuit C. |C| is its
size. The explicit table of R can be exponentially larger.

**Mechanism.** M is a finite set of rigid bodies in R^3 with semialgebraic (normally
polyhedral) shapes, each in a stated ideal guide (or loose, if stated). Q(M) is its
configuration space with disjoint interiors. Some coordinates are *registered* (read by
the player), the rest *hidden*. Size = number of bodies + total number of faces, with
coordinates on a grid of polynomially many units. Clearance = the uniform dimensional
error, relative to the smallest feature, under which the stated conclusion still holds.

**Essential behaviour**, as separate levels. Always state which ones are meant.
- F (fit): registered readings of Q(M) at detents are exactly R.
- C (connectivity): two legal readings are joined in Q(M) iff joined in the move graph,
  AND every hidden state over one reading lies in the same component.
- H (topology): Q(M) is homotopy equivalent to X(R), compatibly with the reading.
- L (length): shortest solution costs agree, exactly or within a stated factor, in a
  stated cost that says whether hidden motions are charged.
- O (observation): a player who sees only the registered reading has the same winning
  strategies.
- T (tolerance): the above hold for every perturbation up to a stated clearance.

## Known here (read before use, do not assume)

- research/universal/triangle_selector.md: 3-CNF R, one 2D translating plate per clause, F+C+H+T
  with constant clearance. Polynomial size.
- research/universal/crossbar_retract.md: orthogonal sliders with pair tables, F+C+H+T.
- research/universal/crossbar.md: one-hot/tuple selector encodings of k-ary rules keep F, lose C.
- research/universal/free_plate.md, loose_path.md, fewer_selectors.md: full generality from explicit
  tables or complexes, astronomical size.

## Wave 1 targets

- A. Compact compiler. TARGET: every R given by a circuit C has a mechanism of size
  poly(n,|C|) and constant clearance with F+C+H.
- B. Matching limits. TARGET: counting lower bound, and the exact complexity class of
  fit and reachability for mechanisms with hidden parts.
- C. Local rule dichotomy. TARGET: which local rule types can produce loops, knots of
  dependency, long solutions. Conjecture: two-position sliders with only pairwise rules
  have contractible components.
- D. Sliders only. TARGET: can A be realised by one-dimensional sliders with pair contacts
  only, with hidden sliders allowed?
- E. Length. TARGET: what A can preserve at level L, and extremal solution length.
- F. Observation and one-way motion. TARGET: level O for A, and what physical resource is
  necessary for irreversible moves.
- G. Prior work at source for A to F.
- H. A puzzle family people can build that shows the theorem in the hand.

## Labels

PROVED (written proof), CHECKED (finite exhaustive computation, state range),
CONJECTURE, REFUTED (with counterexample), PRIOR (source, theorem number).
