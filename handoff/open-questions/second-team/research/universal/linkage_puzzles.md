# Puzzles made of bars and hinges

Status: written proofs without a second reading. Theorems 2 and 4 use a published theorem of Kapovich and Millson. The bars are ideal: they may cross and have no thickness.

## The result in plain words

Can one connected object of hinged bars, without a box, be any given puzzle? Yes, if a few hinges have stops. Each piece is a hinge that slides on a line between two stops. Each rule is one small group of bars of fixed size. So the number of bars follows the rules and not the number of positions. The hinges may be loose, and the allowed looseness is one fixed number for all puzzles, no matter how large they are.

Stops cannot be left out. With exact bars and hinges alone not even the simplest puzzle exists, which has two positions and one move between them.

## 1. Rules as equations

There are n pieces with positions 0 and 1 and M rules. Each rule names at most three pieces and asks that at least one of them is in the named position. The **space of legal faces** X is the part of the cube [0, 1]^n that consists of all faces whose corners are all legal. Its edges are the legal moves. Its squares are pairs of moves that can be made in any order, and so on.

For a rule c let p_c be the product of the distances from the named positions. For the rule "a = 1 or b = 1 or d = 0" it is (1 − a)(1 − b)d.

**Lemma 1.** X is the set of all x in [0, 1]^n with p_c(x) = 0 for every rule c.

*Proof.* Let x lie in the interior of a face f. Coordinates that are 0 or 1 are fixed on f, and the others are free. If p_c(x) = 0, then some named piece is fixed in its named position, so the rule holds on all corners of f. Otherwise every named piece is free or fixed in the wrong position. Then f has a corner at which all named pieces are wrong, since we may assume that the rule does not name one piece in both positions. So all corners of f are legal exactly when all p_c vanish at x. ∎

## 2. Linkages with stops

A **linkage** is a finite set of hinges in the plane. Some hinges are nailed down. Some pairs are joined by bars of fixed length. A **stop** allows two hinges any distance up to a given number. A pin in a slot or a string does this. The **configuration space** is the set of all positions of the hinges that satisfy these conditions.

[Kapovich and Millson](https://arxiv.org/abs/math/9803150) proved the following (Theorem A for the real numbers). For every polynomial map f and every ball there is a linkage with input hinges on a line and output hinges such that the output is f of the input, and the configuration space over the ball is a finite number of copies of the ball. The copies come from parts of the linkage that can be folded in two ways.

**Theorem 2.** For every list of M rules on n pieces there is a planar linkage with n stops and at most c(n + M) bars and hinges, where c does not depend on the puzzle, such that its configuration space is homeomorphic to X × {1, …, s} for a finite number s. The homeomorphism takes the positions of n marked hinges to the point of X.

*Proof.* For every piece i take a marked hinge x_i. Join it by a stop of length 1/2 to a nail at the point (1/2, 0). Up to exchanging 0 and 1 in single pieces there are only finitely many polynomials p_c. So finitely many linkages of Kapovich and Millson are enough, each for a ball that contains [0, 1]³. Take one for each rule, join its inputs to the marked hinges that the rule names, and nail its output to the point 0. The inputs lie on the line, so the stop says exactly 0 ≤ x_i ≤ 1. By Lemma 1 the marked hinges then run exactly through X. Over each point of the cube each rule linkage has a fixed finite number of positions, and these form separate copies. So the whole space is X times a finite set. ∎

**What a player sees.** The flips of the rule linkages are never joined with each other. So the linkage stays in one copy, and this copy is exactly a component of X. The plays are the solutions of the puzzle. Two pieces can be half way at the same time only if their moves can be made in any order.

**From a circuit.** Theorem 1 of [the compact compiler](compact_compiler.md) turns a circuit C that decides the legal positions of n switches into O(n + |C|) rules on O(n + |C|) pieces whose space X is homotopy equivalent to the graph of positions and moves. So there is a linkage with stops of size O(n + |C|) whose components are homotopy equivalent to the components of this graph. This is the answer to the question whether the space of a linkage can be the graph of a puzzle at a size that follows the rules.

## 3. Without stops the simplest puzzle is impossible

**Theorem 3.** Let K be a connected component of the configuration space of a linkage with bars and nails only, and let K be bounded. Then K is a single point, or some homology group of K with coefficients modulo 2 in positive dimension is not zero. So K is never a segment, a tree or a disc, and it is not homotopy equivalent to one of these unless it is a point.

*Proof.* The configuration space is a real algebraic set, because every bar is one polynomial equation. Triangulate K and let d be its dimension. Assume d ≥ 1. By a theorem of Sullivan the link of every point of a real algebraic set has an even Euler characteristic ([Coste, Theorem 2.8](https://perso.univ-rennes1.fr/michel.coste/polyens/RASroot.pdf)). This is a statement about a small neighbourhood, so it holds in K. Let t be a simplex of dimension d − 1 that lies in k simplices of dimension d. The link of an inner point of t is the join of a sphere of dimension d − 2 with k points. Its Euler characteristic has the parity of k. So k is even. Hence the sum of all simplices of dimension d is a cycle modulo 2. It is not a boundary, since K has no simplex of dimension d + 1. So the homology of K in dimension d is not zero. ∎

So a puzzle whose graph of moves is a tree with at least two positions has no exact model of bars and nails. In such a linkage every road goes on and finally comes back another way.

**Loose hinges do not help.** Let every bar allow its length up to an error e. The configuration space then is a closed semialgebraic set that grows with e. By Theorem 2 of [the limit of small clearance](small_clearance_limit.md) each bounded component keeps its homotopy type for all small e. So small play does not create a stop.

Real bars can hit each other. Such contacts are stops too, and then Theorem 3 does not apply.

## 4. One looseness for all puzzles

Now let all hinges of the linkage of Theorem 2 be loose. Every bar length and every stop may be wrong by up to e, and the error may change during the play. Count a move of a piece when its hinge has passed two thirds of the way to the other position. So small movements at an end are not moves.

**Theorem 4.** There is a number e₀ > 0 that does not depend on the puzzle such that for 0 ≤ e ≤ e₀ the following holds. Every motion of the loose linkage between two exact corner positions that makes k moves gives a solution of the puzzle with exactly k moves. Every solution with k moves comes from a motion with k moves.

*Proof.* Look at one rule linkage with its three stops. All hinges are joined to nails by bars. So its positions at looseness e ≤ 1 form a compact set that shrinks to the exact positions as e goes to 0. Let q be the product of the distances of the three inputs from their named positions, measured along the line. This is a continuous function of the position, and q = 0 at e = 0. By compactness there is e₀ such that |q| ≤ 1/64 for e ≤ e₀. There are finitely many kinds of rule linkages, so one e₀ serves all.

If all three inputs were at least 1/3 away from their named positions, then |q| would be at least 1/27. So at every time every rule has a piece that is less than 1/3 away from its named position. This is the hypothesis `held` of `settled_play` in [SettledPlay.lean](../../proofs/SettledPlay.lean). Look at the motion at all times when a label changes and at enough times in between. Then no piece gets from one end to the other between two of these times. So the theorem applies and gives a solution with exactly as many moves as there are changes of labels. Conversely a solution is a path along edges of X, and Theorem 2 lifts it to the copy in which the linkage stands. ∎

With hidden pieces the same proof gives plays of the whole system in which only the moves of visible pieces are counted.

In [the box of plates and rods](free_motion_box.md) the allowed gap shrinks with the size of the box, because long rods magnify a tilt. Here it does not shrink, because each rule is checked by a group of bars of fixed size that is joined to nails.

## What is not shown

- No number is given for c, s or e₀. The linkages of Kapovich and Millson are large and were not drawn.
- The bars may cross and have no thickness. Real bars would lie in several layers, and the pins would have to pass the layers. That this can be done without new collisions is not shown.
- [Abel, Demaine, Demaine, Eisenstat, Lynch and Schardl](https://arxiv.org/abs/2510.17737) build linkages whose bars never cross and which trace every bounded semialgebraic set, with stated feature sizes. Tracing a set is weaker than having it as the configuration space. Whether their linkages with thick bars give Theorem 2 was not checked.
- A change of several pieces in one move has to be coded by several moves, as in `box_iff_undoable` of [PlatesOnRods.lean](../../proofs/PlatesOnRods.lean).
- All moves can be undone. One-way moves need another cause.
- The n stops and the nails belong to a base plate. So the object has no housing, but it has a base.

## Earlier work

- Universality of linkages is due to Kempe, Jordan and Steiner, [King](https://arxiv.org/abs/math/9807023), and [Kapovich and Millson](https://arxiv.org/abs/math/9803150). King also has a paper on [semiconfiguration spaces](https://arxiv.org/abs/math/9810130), which was not read. It may contain a statement close to Theorem 2.
- [Merkle and others](https://arxiv.org/abs/1801.03534) build logic from links and rotary joints, without a general theorem.
- `noncrossing_linkages`, `linkage_universality` and `links_only_logic` in this library collect these results.
- No earlier result was found for the use of Sullivan's theorem against puzzles without stops or for one looseness for all puzzles. The searches were for linkages with clearance, with inequalities, with cables, and for configuration spaces of linkages with collisions. Both statements are short and may be known.
