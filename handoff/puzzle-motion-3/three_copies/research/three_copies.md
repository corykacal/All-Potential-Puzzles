# Three copies keep every loop

**Theorem (checked by Lean).** Let a circuit of g NAND gates recognise the legal settings of n switches. There is a
machine with 48n + 24g + 15 hidden two-position pieces and 84n + 48g + 25 rules, each about at most three pieces, that
keeps every loop of the puzzle, also when two independent moves may be swapped:

1. it shows the legal settings and no others;
2. hidden moves join any two states that show the same setting;
3. every legal flip can be played from every state that shows its start, after some hidden moves, and every solution
   can be played between any two states that show its ends with no extra visible move;
4. two plays with the same ends are of the same kind exactly when the solutions that they show are of the same kind.

The same holds for a machine of plates and rods in which every condition is about one plate and one rod. It has
48n + 24g + 15 hidden plates and 84n + 48g + 25 rods.

**Two copies are not enough (checked by Lean).** As soon as the puzzle has one legal square, the same machine with two
copies has a round trip of hidden moves that cannot be shrunk.

Two solutions are of the same kind when one becomes the other by small changes. A flip that is undone at once may be
put in or left out. Two flips of different switches may be done in the other order when all four settings are legal.
So item 4 says that the machine and the puzzle have the same fundamental group, where every legal square is filled.
Only the circuit of the rule is used. There is no test for larger faces.

Lean: [ThreeCopies.lean](../../proofs/ThreeCopies.lean), theorems `circuit_keeps_loops`, `circuit_plates_and_rods`,
`circuit_three_parts`, `hidden_joined`, `every_flip`, `any_rules_keep_loops`, `three_copies`, `two_copies_fail` and
`two_faces_fail`. The statements use `SameLoops` from [LoopsKept.lean](../../proofs/LoopsKept.lean). The construction is the
one of Theorem 2 of the [compact compiler](compact_compiler.md), here with three copies and faces of dimension at most two.
Program: [three_copies.py](../../lab/three_copies.py).

## Try by hand

Take two switches and allow all four settings. The faces are the 4 settings, the 4 edges and the square. Write one face
on a small card and one on a large card, and leave the switches alone at the setting x. The rules are these. At least
one card lies face up. A card that lies face up shows a face that contains x. If both lie face up, the face on the small
card lies in the face on the large card. A card that lies face down may be rewritten.

Start with an edge E at x on both cards, both face up. Turn the small card down, write x, turn it up. Turn the large card
down, write the square, turn it up. Turn the small card down, write E, turn it up. Turn the large card down, write E, turn
it up. Everything is as before, and no switch has moved.

Can this round trip be shrunk to nothing by small changes? With two cards it cannot. Count how often the small card is
turned up while it says E and the large card says square, minus how often it is turned down in that situation. In this
trip the count is 1, and no small change alters it. The large card cannot be turned down next to such a step, because then
no card would lie face up when the small one is down. Neither card can be rewritten next to it, because one of its two ends
has both cards face up.

Now add a third card below the small one. Write x on it and turn it up. Then both other cards may be turned down at any
time, and the whole trip shrinks.

## The machine

Each of the three copies has a switch and a written proof. The rules are:

* at least one switch is on;
* a copy that is on is correct;
* if copies i < j are on, the face of copy i lies in the face of copy j.

A copy that is off may hold anything and can be rewritten piece by piece.

A written proof names two settings p and q. It also holds the setting `low`, where p and q are both up, and the setting
`high`, where at least one of them is up. Two counters run along the switches. The first makes sure that there is at most
one switch where p is up and q is down, the second that there is at most one where q is up and p is down. So the settings
between low and high form a face of dimension at most two, and its corners are low, p, q and high. Four copies of the
circuit check these corners. The visible setting x must lie between low and high, so it is one of the four corners.

Moving one piece never turns a correct proof into another correct proof for the same x. At each switch the places of low,
high, p and q can be 0000, 0110, 0101 or 1111, and any two of these differ twice. The counters are written twice. The
gates follow from the corners. So a copy that is on cannot change.

| | For one copy | In the machine |
|---|---:|---:|
| low, high, p and q | 4n | 12n |
| two counters, each written twice | 4n + 4 | 12n + 12 |
| gates at the four corners | 4g | 12g |
| switches | 1 | 3 |
| one link for each rule on four pieces | | 24n + 12g |
| **hidden pieces** | | **48n + 24g + 15** |

Before cutting there are 60n + 36g + 25 rules. Of these, 24n + 12g name four pieces. Each of them is cut in two by a link,
which gives 84n + 48g + 25 rules on at most three pieces. Twelve of them name two pieces and 84n + 48g + 13 name three
(`circuit_three_parts`). Then every rule can become one rod with two places in each of two directions, where each place
stands for one choice of the rule. The machine with [two copies](../../proofs/CompactMachine.lean)
keeps solutions and their lengths but not squares. It has 16n + 16g + 9 hidden pieces and 20n + 24g + 10 rules.

The rule may also be written by f rules on at most three pieces with hidden pieces W that may jam, so that only a
certificate is checked and not a circuit. If t of the rules name three pieces, 48n + 24|W| + 12t + 15 hidden pieces and
84n + 12f + 24|W| + 12t + 13 rules are enough (`any_rules_keep_loops`). The pieces of W are then written twice.

**How many rules on three pieces are needed.** The order n + g cannot be lowered by any fast method, if the exponential time
hypothesis holds. This is a statement on paper and not in Lean. Suppose that a method runs in time 2^o(n + g) and turns every
circuit into rules on at most three two-position pieces that show exactly the legal settings, with only k = o(n + g) rules on
three pieces. A rule on three pieces allows at most eight settings of them. Try all choices, at most 8^k. After each choice
only rules on two pieces are left, and these are decided in linear time. So one could find out in time 2^o(n + g) whether a
circuit accepts any setting. By Impagliazzo, Paturi and Zane this contradicts the hypothesis. The argument does not use
loops. It is for pieces with two places only.

## Why it works

The proof is for all written proofs, whatever they look like. Let d <= d' say that the face of d lies in the face of d'.
Six facts are used (`Proofs` in Lean). Correct proofs exist only for legal settings. Two correct proofs for one setting
never differ in just one piece. Every correct proof is above itself. Every legal setting has a smallest correct proof. Every legal
flip has a smallest proof among those that are correct at both ends. Every legal square has a proof that is correct at all
four corners.

**Straight walks.** Let Q be a set of states and r one of them. Suppose the pieces can be put in their places in r one
after the other, in a fixed order, without leaving Q. Then any two walks in Q with the same ends are of the same kind. The
straight walks from two neighbouring states run side by side, and each pair of parallel steps bounds a legal square
(`falls_flat`).

**Gluing.** Let every move of S stay in A or stay in B, and let walks in A and walks in B make no loops. Suppose that two
states of A that are joined inside B are also joined by moves that stay in both A and B. Then walks in S make no loops, if
every state of S is joined to A. Cut a round trip into parts in A and parts in B, and push the parts in B into A one by one
(`glue_flat`).

**One setting.** Fix x and let e be its smallest correct proof. Number the copies 0, 1, 2 from the smallest face on. Let A
be the states in which copy 0 is off or holds e. Let B be the states in which copy 0 holds a correct proof and could be
switched on. A move during which copy 0 is off stays in A. Every other move stays in B.

* In A write e in copy 0, switch it on, switch the others off and write e in them. Each step is allowed, because e lies
  below everything. So walks in A make no loops.
* In B copy 0 never changes. Let it hold p. Switch it on, switch the others off and write p in them. So walks in B make no
  loops.
* Let two states of A be joined inside B and let p be the proof in copy 0. If p = e, then all states on the way lie in A.
  If not, copy 0 is off in both, and copies 1 and 2 hold proofs above p when they are on. These two can take turns. If only
  copy 1 is on, write its proof in copy 2 and switch copy 2 on. Switch copy 1 off, write p in it and switch it on. Then
  switch copy 2 off and write p in it. So every such state leads to one fixed state while copy 0 stays off and holds p
  (`off_joined`). This is the place where a third copy is needed.

So hidden moves over x make no loops, and they join all states over x (`one_class`). The same holds for the proofs that are
correct at both ends of a legal flip. With `same_loops` from LoopsKept.lean this gives items 1 to 4.

**The number of copies.** One copy gives a proof for each setting. Two copies join these proofs. Three copies fill the
loops. In the same way the join of one, two or three nonempty sets is nonempty, connected and simply connected. By the
argument of Theorem 2 of the compact compiler, m copies with faces of dimension at most m - 1 have the shape of the part of
the puzzle that is made of these faces. This part has the same homotopy groups as the puzzle below dimension m - 1. That
statement is not in Lean.

## Why two copies fail

Let a, b and c be three different correct proofs for one setting x with a < b < c, for instance the setting, an edge and the
square. The round trip is (b, b), (a, b), (a, c), (b, c), (b, b), where the first entry is the smaller copy. Between two
entries one copy is switched off, rewritten and switched on.

Count +1 when the switch of the smaller copy goes on and -1 when it goes off, but only while the copies hold (b, c) and the
larger copy is on. Consider a legal square of moves with such a step on one side. The other piece of the square is not the
switch of the larger copy, because one corner would then have both switches off. It is not a piece of the larger copy,
because this copy is on at all corners. It is not a piece of the smaller copy, because this copy is on at two neighbouring
corners. So it is a visible switch, and the opposite side of the square counts the same. The count of a play therefore does
not change under small changes. The round trip has count 1, and waiting has count 0 (`turns_keep`).

For the full square the machine with two copies has eight independent loops, and the puzzle has none. In short, take one
point for each copy and face, 18 in all, and one edge for each nested pair, 25 in all. This graph has 25 - 18 + 1 = 8
loops.

## Reproduce

```
bash leancheck.sh proofs/ThreeCopies.lean proofs/CompactMachine.lean proofs/LoopsKept.lean
python -B lab/test_three_copies.py
python -B lab/three_copies.py dimacs
```

For Lean, join CompactMachine, LoopsKept and ThreeCopies in this order and run Lean 4.12 without any library. It takes about
15 seconds. Only the axioms `propext`, `Classical.choice` and `Quot.sound` are used.

The program writes the rules of the machine for a given circuit. The tests need about three seconds. They count the pieces
and rules of five machines, and play legal flips from random hidden states of random circuits while all rules are
checked after every single move. They also count loops by flooding a model in which a stored face is one piece of data. For
all 15 rules on two switches and all 255 rules on three switches the machine with three copies has the loops of the puzzle.
Two copies go wrong exactly for the rules that have a legal square, which are 1 and 63 of them.

## Limits

* Loops only. Holes of higher dimension need more copies and a test for larger faces. For a general circuit that test
  is hard, and the theorem for the whole shape stays as it is in the [compact compiler](compact_compiler.md).
* The numbers of pieces and rules are those of this machine. They are not claimed to be least. Only the order of the number
  of rules on three pieces is known to be right, for pieces with two places and under the exponential time hypothesis.
* Hidden moves are free and are not counted in Lean. A flip needs at most three rewritten copies, so a number of hidden
  moves of order n + g.
* Logic only. No solid parts, guides, friction or tolerance. The rods are parts with four places and not solids.
* Two copies fail for the machine described here. Other machines with other hidden pieces are not excluded.

## Prior work

* Theorem 2 of the [compact compiler](compact_compiler.md) has m copies and the whole shape, in words. New here are the proof
  in Lean for loops, the exact numbers from the circuit of the rule alone, and the proof that two copies fail.
* [LoopsKept.lean](../../proofs/LoopsKept.lean) has the general reason why hidden pieces keep loops, and a machine for every
  set of legal settings whose size follows the number of illegal settings.
* [NoIdleLoops.lean](../../proofs/NoIdleLoops.lean) keeps the loops of a puzzle in which swapping two moves does not count as
  the same solution.
* Gopalan, Kolaitis, Maneva and Papadimitriou, [The connectivity of Boolean satisfiability](https://arxiv.org/abs/cs/0609072),
  ask that hidden settings are joined and that neighbours share one. Loops are not treated.
* Schnider and Weber, [A topological version of Schaefer's dichotomy theorem](https://arxiv.org/abs/2307.03446), cut long
  clauses without changing the shape of the solution space. They give no size for a circuit.
* Ghrist and Peterson, [The geometry and topology of reconfiguration](https://www2.math.upenn.edu/~ghrist/preprints/statecpx.pdf),
  fill a square whenever two moves are independent, and study the resulting spaces for systems with local moves. They do not
  treat circuits.
* Impagliazzo, Paturi and Zane, [Which problems have strongly exponential complexity?](https://doi.org/10.1006/jcss.2001.1774)
  (2001), show that the hypothesis also excludes time 2^o(m) for rules on three switches, where m is the number of rules.
* The steps nonempty, connected, simply connected are those of the join of one, two and three sets. Milnor's construction of
  universal bundles rests on such joins (Annals of Mathematics 63 (1956) 430-436). Here the copies are nested, and the join
  is replaced by chains of faces.
