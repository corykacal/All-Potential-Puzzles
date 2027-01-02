# How hard is a box of plates and rods?

Every puzzle with short rules is a closed box of loose blocks. It has one plate for every piece
and one hidden rod for every rule (`rules_box` in
[PlatesOnRods.lean](../../proofs/PlatesOnRods.lean)). How hard is it to tell whether such a box can
be taken from one state to another?

**In general it is very hard.** The question is PSPACE-complete, already when every rod reads at
most three plates (Theorem 1). Unless P = PSPACE, no test that is fast on large boxes works for all
of them.

**Some kinds of box are always quick to check.** One kind has only rods that read at most two
plates. Another has plates with one marked side each, and every rod asks for at most one marked
side (Theorems 3 and 4).

Status: written proofs on top of published theorems and one Lean theorem. Nobody has read them a
second time. The section [What is proved where](#what-is-proved-where) separates the three sources.

Unfinished: boxes in which every plate is read by at most two rods, and the sharper form of Theorem
1 in which every plate is read by at most three rods.

## The box and the question

A plate has two places, near and far. A *state* says where every plate is. A rod reads some plates.
For each of them it has a *wish*, which is one of the two places. The rod is content when at least
one of its wishes is met. A state is *legal* when every rod is content. The player slides one plate
at a time, and the state must be legal before and after the slide.

This describes the plates. In the box the rods are loose parts as well. A rod has four places. Each
place belongs to one of its wishes, and the rod can be there exactly when this wish is met. A *full
arrangement* gives the place of every plate and of every rod.

**The question.** Given a box and two full arrangements a and b, can the player take a to b?

## Three plates for each rod are hard

**Theorem 1.** Given a list of rules with at most three wishes each and two full arrangements a and
b of its box, it is PSPACE-complete to decide whether a can be taken to b. This also holds

* when the box is given by the list of all cubes of all its parts,
* when the player may push several parts at once,
* when the parts slide continuously and never turn,
* when the parts are a little smaller than their cubes, so that one gap for every part and one more
  add up to less than the width of a cube.

**What was known.** Take a formula that is an "and" of clauses. Each clause is an "or" of at most
three variables or negated variables. Take two solutions s and t. Can s be changed into t one
variable at a time so that every state on the way is a solution? This is PSPACE-complete
([Gopalan, Kolaitis, Maneva and Papadimitriou](https://arxiv.org/abs/cs/0609072), Lemma 3.6).

**From the formula to the box.** Let the formula have N variables and M clauses.

1. *Parts.* Take a plate for every variable. Far means true. Take a rod for every clause. Its wishes
   are "far" for each variable of the clause and "near" for each negated variable. So the rod is
   content exactly when the clause is true. A clause that contains a variable and its negation is
   always true, and the box gives it a rod without arms.
2. *Size.* The box has N plates and M rods. Its outside measures 8M + N + 3 by 3N + 2M + 3 by N + 7
   cubes. Whether a cube belongs to a given part is decided by arithmetic on its coordinates and by
   one look at one rule (`Plan.hollow`, `Plan.plate` and `Plan.rod`). So the list of all cubes of
   all parts has polynomial length and is written down in polynomial time.
3. *From a solution to an arrangement.* Let s be a solution. Put every plate where s says. Every
   clause has a true entry, so every rod has a wish that is met. Put the rod in a place of this
   wish. This is a full arrangement (`fits_iff`). Do the same for t.
4. *From an arrangement to a solution.* Every full arrangement shows a legal state, and that is a
   solution of the formula (`rules_box`, with `lift_same` because no plate is hidden).
5. *The same moves.* Let a and b be full arrangements that show s and t. There is a play from a to b
   with exactly k plate slides if and only if k single changes lead from s to t through solutions
   (`rules_box`). Rod slides are not counted. In particular two arrangements of the same state are
   joined by sliding rods only. So a can be taken to b if and only if s can be changed into t.

This proves that the question is at least as hard as the known one. The shortest play also has as
many plate slides as the shortest chain of changes.

**Why it is not harder.** A full arrangement is written with N + 2M bits (`fits_iff`). A machine that
may guess can slide part after part. It only has to remember the present arrangement, and it checks
each slide in polynomial time. So the question is in nondeterministic polynomial space, which is
PSPACE by Savitch's theorem. The same argument works for every closed box of cube solids, because no
part can be shifted further than the hollow is long.

**The other ways to play.** Pushing several parts at once reaches the same arrangements
(`pushes_play`, `steps_route`). By `glide_iff_whole` and `printed_iff_whole` of
[GridMotion.lean](../../proofs/GridMotion.lean) so do continuous sliding and sliding with the stated
gaps. So the answer to the question does not change. ∎

### The goal may be a single plate

**Corollary 2.** Given a box whose rods read at most three plates, one full arrangement and one
plate. It is PSPACE-complete to decide whether this plate can ever be moved.

*Proof.* Start with the box of Theorem 1 and the states s and t. Add one plate z, which is near at
the start. For every old plate p add a rod with the wishes "z near" and "p as in t". While z is near
these rods are content, and the old plates move as before. The plate z can slide to far exactly when
every old plate is as in t. So z can be moved exactly when t can be reached from s. The new rods read
two plates. The question is in PSPACE for the same reason as before. ∎

So a box in which the player has to free one plate is as hard as a box with a goal picture.

## Which kinds of rod make a box hard

Say that a rod has *kind (f, n)* when it asks for f plates to be far and for n plates to be near.
It reads f + n different plates. A rod that reads one plate just holds this plate in its place.

**Theorem 3.** Choose a finite set of kinds. Consider all boxes whose rods have these kinds or read one
plate only. The question has an answer in polynomial time in each of these cases:

1. Every rod reads at most two plates.
2. Every rod asks for at most one plate to be far.
3. Every rod asks for at most one plate to be near.

In all other cases the question is PSPACE-complete.

So a hard family needs three things. Some rod reads three plates. Some rod wants two plates far. Some
rod wants two plates near. One rod may serve for two of the three. A rod with at most three wishes cannot serve for
all three.

| Rods in the box | The question |
| --- | --- |
| (2, 0), (1, 1) and (0, 2) | quick |
| (1, 2), (0, 3) and all rods with at most one wish "far" | quick |
| (2, 1), (3, 0) and all rods with at most one wish "near" | quick |
| (3, 0) and (0, 2) | PSPACE-complete |
| (3, 0) and (0, 3) | PSPACE-complete |
| (2, 1) and (1, 2) | PSPACE-complete |
| (2, 1) and (0, 2) | PSPACE-complete |

*Proof.* This is a special case of a published theorem, and only the translation is ours. Gopalan,
Kolaitis, Maneva and Papadimitriou, Theorem 2.9, classify all finite sets S of relations. Formulas
are built from S and may use the constants 0 and 1. Moving from one solution to another is a
polynomial question when S is *tight*, and it is PSPACE-complete otherwise.
[Schwerdtfeger](https://arxiv.org/abs/1312.4524), Section 3, shows that the word "tight" has to be
replaced by *safely tight*, and proves the corrected statement. Safely means that the property
survives when variables are set equal.

A rod of kind (f, n) is the relation that leaves out exactly one of the 2^(f+n) settings. A constant
is a plate that a rod with one wish holds in its place. If a formula uses a variable twice in one
clause, then the clause is always true, or one of the two wishes can be given to a plate that is held
in the wrong place. So formulas and boxes are the same thing here.

Cases 1, 2 and 3 are safely tight by Lemma 4.2 of the first paper in the corrected form. Case 1 is
the bijunctive one. Case 2 is the Horn case, and case 3 is its mirror image.

Now suppose that none of the three cases holds. S is tight only if one of three properties holds for
all its relations. We refute each of them.

* *Componentwise bijunctive.* Some rod reads at least three plates. Its relation leaves out one
  setting m. It is connected. Take the three settings that differ from m in one of three different
  plates. They are legal, and their majority is m. So the relation is not closed under majority.
* *OR-free.* Some rod wants two plates far. Hold its other plates in the wrong places. What is left
  is the relation "one of these two is far", which is OR.
* *NAND-free.* Some rod wants two plates near. In the same way this leaves NAND.

So S is not tight, and it is not safely tight either. ∎

The theorem speaks about rods of any length. The box of PlatesOnRods.lean is built for at most three
wishes, and this is enough for all the hard cases in the table.

**Several rods on the same plates.** A designer may think of a group of rods as one rule, for
example "exactly one of these three plates is far". The published theorem covers this as well. It
then asks for the properties of the whole rule. "Exactly one of three" alone is easy, because no
plate can move at all. "Not all three alike" is hard. It is the pair (3, 0) and (0, 3) on the same
three plates.

## Quick kinds of box

### Every rod reads at most two plates

**What to do.** Look for a plate that is not where the goal wants it and that can slide now. Slide
it. Repeat this until every plate is right or no wrong plate can slide.

**What is true.** If every plate is right, the box is solved, and there is no shorter way. If a wrong
plate is left and none can slide, then the goal can't be reached. So the order does not matter, no
plate ever moves twice, and the shortest solution has as many slides as there are wrong plates. That
is at most N.

*Source.* Gopalan and coauthors, Lemma 4.3 and Corollary 4.4. In this library `shortest_play` of
[PuzzleLimits.lean](../../proofs/PuzzleLimits.lean) proves that joined states are joined by a play
that moves no piece twice, and
[the note on three positions](../bars/three_positions.md#two-positions-greedy-play) proves the
greedy rule.

### Every plate has a marked side

Choose one side of every plate and mark it. Call the box *markable* when this can be done so that
every rod asks for at most one marked side. Cases 2 and 3 of Theorem 3 are the two simplest examples.
There all plates have their mark on the same side.

**How to find the marks.** For every rod and every two of its wishes, the two wished sides must not
both be marked. Each of these conditions is about two plates, so a linear time test for clauses with
two entries finds the marks or shows that there are none. This is the method of Lewis, Renaming a set
of clauses as a Horn set, J. ACM 25 (1978), 134-135.

**What to do.** *Settle* the box: slide plates from the marked side to the other side, in any order,
as long as one can slide. Do this from the start and from the goal.

**Theorem 4.** In a markable box the settled state does not depend on the order of the slides. Two
legal states are joined if and only if they settle to the same state. If they are joined, and N is at
least 2, then at most 2N - 2 slides are needed. For every N at least 2 some markable box needs this
many.

*Proof.* Let two different plates p and q sit on their marked sides in a legal state, and let each of
them be free to slide away from its mark. Then after one of them has moved the other can still move.
Otherwise some rod is content while p or q is on its mark and unhappy when both have moved. When only
q has moved, the rod must be content with p on its mark. When only p has moved, it must be content
with q on its mark. Then it asks for two marked sides, which is excluded.

So slides away from the mark never get in each other's way, and every slide lowers the number of
plates on their marks. It follows by induction on this number that all maximal sequences from a state
end in the same state. (This is Newman's lemma.)

A slide back onto the mark is the reverse of a slide away from it. So both ends of every slide settle
to the same state, and so do all joined states. Conversely two states that settle to the same state
are joined through it.

Let the start have x plates on their marks and the goal y, and let the settled state have z. The way
through the settled state has x + y - 2z slides. If start and goal differ and x + y = 2N - 1, then one
of them has all plates on their marks and the other all but one. One slide is then enough. Otherwise
x + y is at most 2N - 2.

*A box that needs 2N - 2 slides.* Take the plates x, y, w1, ..., wk, so N = k + 2. All start on their
marks. For k = 0 take no rods at all. The rods say:

* x and y are alike as long as w1 is on its mark. These are two rods with three wishes each: "x off,
  w1 off or y on" and "y off, w1 off or x on".
* w(i) is on its mark as long as w(i+1) is. This is the rod "w(i+1) off or w(i) on".

The goal is the start with x and y off their marks. Before x or y can move, w1 has to go off, and
before that w2, and so on up to wk. So all w have to go off and come back, which takes 2k slides, and
x and y take two more. That makes 2k + 2 = 2N - 2. Every rod asks for at most one marked side. ∎

*Source.* That each group of joined states has one lowest state and that it is reached by going down
only is Lemma 4.5 of Gopalan and coauthors, and Corollary 4.6 gives the bound 2N. The exact bound
2N - 2 and the example are worked out here.

## What a designer can use

* There is no fast general test. Every test that is fast on large boxes fails on some of them, unless
  P = PSPACE. The reason is not a lack of cleverness in one solver.
* One small box is another matter. N plates have at most 2^N states. For twenty plates that is about
  a million, and a computer simply looks at all of them. The theorem speaks about growing boxes.
* Check first for a quick kind. Count the plates that each rod reads, then look for marks. In both
  cases the check also finds a solution.
* A quick kind has short solutions. So a solution that has to be long needs the other kind of box. If
  the shortest solution has more than N slides, then some rod reads three plates. If it has more than
  2N - 2 slides, then the box is not markable. It then has a rod that wants two plates far and a rod
  that wants two plates near, whatever sides are called near and far.
* Hard boxes can have very long solutions. There are formulas with N variables and a number of
  clauses of order N^2 whose solutions form a single path of more than 2^(N/2) steps (Gopalan and
  coauthors, Lemma 3.7). By `rules_box` their boxes need as many plate slides. See also
  [long plays](../bars/long_plays.md).
* Build the solution in. A box that is made from a planned solution needs no test for whether it can
  be solved. The test is only needed for the length of the shortest solution and for shortcuts.

## What is proved where

| Statement | Source |
| --- | --- |
| The box shows exactly the legal states, and plays with k plate slides match chains of k changes | Lean, `rules_box` |
| Group pushes, continuous sliding and small gaps do not change the answer | Lean, `pushes_play`, `steps_route`, `glide_iff_whole`, `printed_iff_whole` |
| The question for formulas with three entries in each clause is PSPACE-complete | Gopalan and coauthors, Lemma 3.6 |
| The division into easy and hard sets of rules | Gopalan and coauthors, Theorem 2.9, corrected by Schwerdtfeger |
| Rods that read two plates: the greedy rule and the bound N | Gopalan and coauthors, Lemma 4.3 and Corollary 4.4; the bound also in Lean |
| The translation into boxes, its size, Theorem 1 and Corollary 2 | written here |
| The translation of the easy and hard sets into kinds of rod (Theorem 3) | written here |
| The settled state for markable boxes | Gopalan and coauthors, Lemma 4.5, with a short proof here |
| The exact bound 2N - 2 (Theorem 4) | written here |

## Limits

* All hardness statements are about the worst case and about growing boxes. They say nothing about a
  typical box or about a single box.
* They depend on P and PSPACE being different, which is not proved.
* Parts slide and do not turn. A rod has some room to tilt in its windows, and the Lean theorem does
  not treat this. Friction is not treated. Nothing was printed or tried by hand.
* With a fixed number of moving bodies the question is easy (`few_bodies_easy` in the
  [list of theorems](../../index/theorems.md)). Here the number of parts grows.
* Finding a shortest solution is a different question and is not treated here.

## Sources

* P. Gopalan, P. G. Kolaitis, E. Maneva and C. H. Papadimitriou, The connectivity of Boolean
  satisfiability: computational and structural dichotomies, ICALP 2006 and SIAM J. Comput. 38 (2009),
  https://arxiv.org/abs/cs/0609072.
* K. W. Schwerdtfeger, A computational trichotomy for connectivity of Boolean satisfiability, 2013,
  https://arxiv.org/abs/1312.4524. Section 3 corrects Theorems 2.7 to 2.10 of the first paper. The
  result for clauses with three entries is not touched, because its proof uses clauses with different
  variables.
* R. A. Hearn and E. D. Demaine, PSPACE-completeness of sliding-block puzzles and other problems
  through the nondeterministic constraint logic model of computation, 2005,
  https://arxiv.org/abs/cs/0205005. They build sliding block puzzles from small gadgets. The pieces
  there lie in the plane, and no rods are used.
* W. J. Savitch, Relationships between nondeterministic and deterministic tape complexities, J.
  Comput. System Sci. 4 (1970), 177-192.
