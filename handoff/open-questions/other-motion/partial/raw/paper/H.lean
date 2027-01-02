-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
What folded layers of paper can enforce.

Prepend `Motion.lean`.

Paper that lies folded flat is a stack of faces at every place of the table. The maps of the faces
are fixed here and only the order of the layers is open. For two faces that overlap, one piece with
two places says which of them is below. The file asks which settings of such pieces are folded
states, and which rules a designer can build from them.

What is proved:

* `folded_iff`. A choice of who is below is a flat folded state exactly when it obeys a list of
  rules, and each rule is about at most three pairs. No hidden pieces are needed.
* `two_not_enough`. Rules about two pairs are not enough, also with hidden pieces. Three loose
  squares in a stack already need three.
* `shown_iff`. Look at n pairs of faces. Some finite arrangement of folded sheets allows exactly the
  settings of a rule if and only if the rule stays true when all pairs are turned.
* `held_shows`. If the order of one further pair is held, every rule on n pairs is possible.

What was known. The rules at folds are due to Justin. The form for faces, with the names taco-taco,
taco-tortilla and transitivity, is from Akitaya, Demaine and Ku, Computing flat-folded states
(https://erikdemaine.org/papers/FlatFolder_OSME2024/paper.pdf). There the rule for two folds at one
border is one equation about four pairs. Here it is split into rules on three pairs. That folds can
build hard rules is known since Bern and Hayes, The complexity of flat origami (1996).

What is not modelled. A place is only a name here. The drawing for `shown_iff` consists of several
sheets, and the file does not prove that its places fit side by side in the plane or that one
uncut sheet does the same. Two faces are supposed to overlap in one connected region, as convex
faces do. Thickness, stiffness and the motion from one folded state to another are not modelled.
-/
