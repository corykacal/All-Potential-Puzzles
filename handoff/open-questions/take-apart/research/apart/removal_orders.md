# Which parts can be gone together?

Take a puzzle apart. At every moment some set of parts is gone. Call such a set an out-set. This note says exactly which families of out-sets occur, for solid parts that slide, for parts that turn, for strings, and for anything else that moves reversibly. The Lean file is [OutSets.lean](../../proofs/OutSets.lean).

## The model

There is a set of parts P and a set of arrangements. For a set T of present parts and a set G, `go T G a b` says: with the parts T present, one step leads from a to b, and the parts of G leave in it. Two things are asked.

* **Fewer parts, more freedom.** A step that is possible with the parts T is possible with fewer parts.
* **Back.** A step in which no present part leaves can be made backwards.

An arrangement may also say where the gone parts were last seen. The rules ignore this. So restricting an arrangement to fewer parts needs no extra notation.

Sliding solids are an example. A part that is wholly outside the window after a step leaves in this step. Turning parts and strings are examples too, as long as nothing clicks shut. Nothing is assumed about the number of arrangements, the length of plays or the geometry.

## The law

**Theorem 1 (`out_none`, `out_union`).** The empty set is an out-set, and the union of two out-sets is an out-set.

**Theorem 2 (`no_dead_end`).** From every state that can be reached, every out-set S can still be taken away: one gets to a state in which the gone parts are those gone before and those of S.

**Theorem 3 (`all_out`, `never_lost`).** If there are finitely many parts, all parts that can ever leave are gone together in one state, and this state can be reached from every state that can be reached.

*Proof.* Let a play from home h lead to the state (U, a), where U is the set of parts still present. No part of U left during this play. By the first rule the parts U alone can make the same play, and no step of it removes one of them. By the second rule they can make it backwards. So from (U, a) one reaches (U, h) (`home_again`). Now take a play from home that removes S. Restricted to the parts of U it starts at (U, h) and ends with the parts of U that are not in S. This is Theorem 2, and Theorem 1 follows. For Theorem 3 use Theorem 2 once for every part.

So taking apart never needs a second thought. A part never has to be put back, whatever has been removed so far and in whatever order.

**Theorem 4 (`next_mono`, `out_iff_chain`).** Say that G can leave next after S if, from home with the parts of S missing, one can move without removing anything and then make a step in which exactly G leaves. If S is contained in S', then G without S' can leave next after S'. The out-sets are exactly the sets that grow from the empty set by such additions.

So for the question what can be gone, the position of the parts does not matter. Only the set of gone parts counts.

## Putting together is different

Read a play backwards. Then parts are added and never taken out.

**Theorem 5 (`placed`, `finish_iff`, `building_safe_iff`).** Let the puzzle come apart completely. Then any set V of parts can be put at its home places first, with the other parts still on the table. The other parts can be added without taking one out again exactly when the complement of V is an out-set. So building has no dead end of this kind exactly when every set of parts is an out-set.

Two coins in a tube that is closed below show it (`building_dead_end`). The upper coin is put in first. It can go to its home place, and the lower coin can no longer get in. Taking apart has no such moment.

## One latch breaks the law

**Example 6 (`latch_breaks_law`).** A slider has a left and a right end and can be pushed down at each end. A spring keeps it down for ever. When it is down on the left, part A is free and part B is locked. On the right it is the other way round. All other steps are reversible and fewer parts still mean more freedom. Then {A} and {B} are out-sets and {A, B} is none.

The latch has to close in two different arrangements. If a one-way step leads only from one single arrangement u to one single arrangement v, the out-sets are still closed under union, though there can be dead ends. *Proof.* Take two plays. If one of them does not use the one-way step, play it first, go home with the rest as above, and play the other. If both use it, let S0 and S1 be the parts that the first play removes before and after its first use of the one-way step, and let T0 and T1 be those of the second. From home remove S0, go home, remove T0, go home, and go to u. Each of these is a reversible play of the parts that remain. Step to v. All parts of the first play after this step start at v, and their play contains no other one-way step, or returns to u first. In the latter case cut out the round trip for the parts that remain. Remove S1, return to v with the rest, and remove T1. (Written, not in Lean.)

## Which families occur

**Theorem 7 (`families_iff`).** A family of subsets of a finite set of parts is the family of out-sets of some reversible motion exactly when it contains the empty set and is closed under union. The motion can be taken from the small list of pair rules below.

**Theorem 8 (`single_families_iff`).** If at most one part leaves in each step, the families are exactly the antimatroids. These are the families above in which every nonempty member S has a part p such that S without p is a member. The pair rules below then also work when every step moves only one part.

### The box of lanes

There are n parts, and each part has m lanes. Lane i of part p can be open. It names a set needs(p, i) of parts that have to be gone when p leaves through this lane, or have to leave together with p. Every part has one more lane, number 0, in which it rests.

The displacement of a part has three coordinates. The first one, x, chooses the lane. The second one, y, is the way out. The third one, z, is a level with the three values -1, 0 and 1.

* On level -1 a part can slide along x. This is the corridor.
* On level 0 it stands in one of its lanes.
* On level 1 it stands in one of its open lanes and can slide out along y. At y = N it is gone. N is any number from 1 on.

Lane i of part p stands at x = i(W + p) with W = 2mn + 1. So every part has its own lane spacing. Then the difference of the x of p and the x of q tells the lane of p, if p and q are different parts and both stand in lanes. To see this let a(W + p) = b(W + q), where a and b are between -m and m. If a = b then a(p - q) = 0, so a = 0. Otherwise W ≤ |a - b|W = |bq - ap| ≤ 2mn, which is false.

There are two rules for every ordered pair of parts, and they use only the displacement of p relative to q.

1. p is never two levels above q while their y are equal.
2. Let x be a difference between an open lane i of p and any lane of q, and let q be in needs(p, i). Then p is not one level above q with equal y at this x. Nor is p one step further out than q on the same level at this x.

**Theorem 9 (`lanes_out`).** The out-sets of this box are exactly the sets S such that every part p in S has an open lane i with needs(p, i) contained in S.

*Proof, no others.* Claim: whenever p is on level 1 in lane i, every present part q in needs(p, i) is on level 1 as well and at least as far out. At home this holds because nobody is on level 1. Look at a step that would break it. If q is on level 0 or -1 then its y is 0. If q is on level -1, then p is two levels above it. If p is at y = 0, this is rule 1. If p is further out, then before the step q was on level 0 or p was nearer, and the claim was false already, because a step changes one coordinate by one. If q is on level 0 and p at y = 0, this is rule 2, because q stands in a lane. If p is further out, the claim was false before the step. Finally let q be on level 1 and not as far out as p. Before the step it was as far out, so p is now exactly one step ahead, and this is rule 2. So the claim holds for ever. When p is gone, all of needs(p, i) is gone too, in this step or earlier. Parts that are gone stay gone, so the condition holds in every state.

*Proof, all of these.* Let S satisfy the condition and choose a lane for each p in S. All parts go down to level -1 together. Each part of S slides to its lane. All parts go up to level 0 together. The parts of S go up to level 1 together and then slide out together. Two parts of S are always on the same level and equally far out when it matters, so no rule applies to them. Let p be in S and q not in S. Then q rests in lane 0. By the choice of offsets rule 2 would say that q is in needs(p, i) for the chosen lane i, so q would be in S. Rule 1 never applies. Hence all steps are legal.

*One part at a time.* Suppose S is an out-set of an antimatroid and p is the next part. Its lane needs only parts that are gone. Now the parts go down one by one, p changes its lane, and they go up one by one. Then p goes up and out alone. While one part is on level 0 and another on level -1, both stand in lanes and the upper one is in lane 0 or needs only gone parts. So rule 2 does not apply.

For a family F with the two properties give p one lane for every member A of F that contains p, with needs(p, i) = A. The condition of Theorem 9 says that S is a union of members, so that S is a member. For an antimatroid use the lanes A without p, where A and A without p are both members.

The rules reach one step in y and two levels in z. This does not depend on N. That matters for solids, because a part is gone only when it has moved by more than its own length, and two parts that have moved apart by more than their lengths no longer touch.

