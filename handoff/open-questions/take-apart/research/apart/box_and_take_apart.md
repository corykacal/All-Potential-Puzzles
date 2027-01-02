# Sliding boxes and take-apart puzzles imitate each other

Status: written proofs. Lean accepts Sections 1 and 2 as `every_prize_box` and `free_the_prize` in [FreeThePrize.lean](../../proofs/FreeThePrize.lean). Sections 3 and 4 are written and checked by a program for up to three prizes (`lab/apart/latch_families.py`). Their Lean file is unfinished. Section 5 is written only.

Words. Parts are made of unit cubes and slide by whole cubes, in groups if the player likes. They never turn. The walls stay put. A part that is wholly outside the walls is gone. The out-set is the set of parts that are gone.

## 1. A box with prizes

Take the box of `PlatesOnRods.lean`. It has N plates, one for every piece of a puzzle, and M rods, one for every rule. Plate i lives in the layers 3i+1 and 3i+2, and they show the two positions of its piece. Now add c prizes. Prize p is a block of two cubes. It gets two plates of its own, the guard with number 2p and the plug with number 2p+1.

* The prize stands in a short tunnel in the layer 6p+3, at the left end of the box. The tunnel is two cubes long and two cubes high, and its left end is open. The prize stands in the inner half.
* The guard has an arm along the row z = 2 that ends in a nose. When the guard is in position 1, the nose stands in the outer half of the tunnel. In position 0 it is withdrawn.
* The plug has an arm that ends in a ridge of two cubes. In position 0 the ridge fills the bottom row of the tunnel. In position 1 it is withdrawn.

So the prize can leave only while the guard is open and the plug is out. And the plug can go in only when the prize is gone. The arms lie in channels one cube high. The prize is two cubes high, so it cannot stray into a channel. Nothing else changes, because arms and noses stay on the far left and the rods stay at x >= -1.

**Theorem 1.** Let R be any set of allowed positions of the plates in which a plugged prize always has an open guard. Then the box does exactly this and nothing else: one plate after the other changes its position, each position is in R, a plug goes in only when its prize is gone, and a prize leaves only while its guard is open and its plug is out. The numbers of plate moves agree. Moving groups gains nothing.

Proof. Take a full arrangement and push any group by one cube. Every plate has two opposite corner cubes that are not in reach of the new channels, so it stays in its chamber as before. Every rod stays at x >= -1, so it stays in its window as before. A prize can only move along its tunnel. So every part is in one of its known places again. Two parts touch exactly as before, except for the prize, the nose and the ridge in the tunnel. A push moves plates only, or rods and prizes only. If plates move as a group, every mixture of before and after is allowed, as in `seated_between`, so they can move one at a time. In the other direction every single move is a slide of one plate after the rods have made room. QED.

## 2. Getting the prize out is as general as any goal

**Theorem 2.** Take any puzzle with two-position pieces, any start and any set G of goal positions. There is a box with one prize such that for every k: the prize can be out after at most k+1 plate moves exactly when the puzzle can reach a goal within k moves. So the least number of plate moves is the length of the shortest solution plus one. The one extra move opens the guard.

Proof. Use one prize. Allow a position exactly when the puzzle allows it, the plug is out, and the guard is closed or the puzzle stands at a goal. By Theorem 1 the prize leaves only while the guard is open, and then the puzzle stands at a goal. Before that the guard has moved at least once. In the other direction play the solution, open the guard, and pull the prize. QED.

## 3. What gone parts cannot do

**Theorem 3.** If all motions can be reversed until a part is gone, then the union of two out-sets is an out-set. So the rule "never both out" is impossible when each of the two can get out.

The families that contain the empty set and are closed under union are exactly the families given by rules of this form: part p is out only if at least one part of the set A is out. A may be empty, and then p never gets out.

Proof of the second statement. Each such rule survives unions. Conversely let F be closed under union and contain the empty set. For every p and every set B that contains p but has no subset in F that contains p, no rule is needed beyond this one: p is out only if a part outside B is out. If a set S breaks one of these rules, then p is in S and S lies in B, so S is not in F. If S is not in F, let U be the union of all members of F inside S. U is in F, so some p in S is not in U. Take B = S. The rule for p and B is broken by S. QED.

Two parts. Of the 8 families with the empty set exactly one is lost: each of the two may get out, but never both. The seven that stay are: nothing gets out, only p, only q, only both together, q only after p, p only after q, no rule.

Three parts. 61 of 128 families stay. For n parts the count is the number of closure systems: 2, 7, 61, 2480, 1385552 for n = 1 to 5 (known, OEIS A102896).

## 4. One latch

A latch is one plate that goes in at any time and comes out only while a certain other plate, the button, is in.

Call a family F of sets of prizes reachable one by one if it contains the empty set and every other member S has a part p such that S without p is in F. If parts leave one at a time, every family of out-sets is of this kind, with or without latches.

**Theorem 4.** For every family F that is reachable one by one there is one box of solid parts with these two properties. With one latch its out-sets are exactly the members of F. Without the latch its out-sets are exactly the unions of members of F.

So no latch is needed exactly when F is closed under union, and otherwise one latch is enough and by Theorem 3 needed.

Construction. The box has two lists A and B of prizes, each written on a row of plates, and a copy A' and B' of each list. There are the latch and the button. Allowed are the positions with these properties.

1. A and B are in F, A lies in B, and B has at most one prize more than A.
2. While the latch is out, A = A'. While it is in, B = B'.
3. While the button is in, A = B.
4. Let D be A while the latch is out and B while it is in. An open guard belongs to a prize in D.
5. A plugged prize has an open guard.
6. If A and B differ, then all prizes in A are plugged.

Nothing out of turn with the latch. While the latch rests, D cannot change, because D and its copy would have to change at once. The latch goes in: D changes from A to B. If they differ, all prizes of A are plugged and so they are gone. The latch comes out: the button is in, so A = B and D stays. So D never shrinks. Let E be the out-set. Always E is in F, E lies in D, and D has at most one prize that is not in E. When D grows, E = A before it, and this stays true. When a prize leaves, it belongs to D, so E becomes D, and D is in F.

Without the latch E is a union of members of F, and D has at most one prize that is not in E. When D changes between different A and B, all of A is gone and B has one more prize. When a prize leaves, the new E is the union of the old E and D.

Everything is reached. Suppose A = B = S, the prizes of S are gone and plugged, and S with p is in F. Write p into B and B', push the latch in, open the guard of p, pull the prize, plug it, write p into A' and A, press the button, take the latch out, let the button go. Without the latch the same moves without the pull can be played backwards down to the empty list, and then up to another member T. The out-set is then S with T. QED.

Dead ends. With the latch the player can spoil the game. If F is the empty set, {p} and {q}, then taking p means that q never comes out.

Groups. If some prizes can only leave together, for instance because they hang in each other, then every family with the empty set should be possible with one latch. This needs hooked prizes and is only an idea.

## 5. A box imitates every take-apart puzzle

Take n parts and a finite window. A part that is not gone has at most W places that meet the window. So the puzzle has at most (W+1)^n states, and the possible steps are a finite puzzle in the sense of `UniversalPuzzle.lean`. By `OneLatch.lean` one box with one latch plays it, and the number of moves is kept. If parts may be put back in, every step can be reversed, and no latch is needed.
