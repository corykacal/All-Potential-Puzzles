# Two jugs are a ring, and one seesaw can replace 2^n − 1 rods

Water and weights bring two things that sliding solids do not have. Two jugs are two parts, and
they already play a ring of any length. If their sizes have no common measure, the ring never closes
and no finite mechanism imitates them. A seesaw adds up all its plates at once. For some rules it
replaces exponentially many rods, and for others it saves nothing. A beam that settles at once is
one-way exactly when the player can lead it out of a dead zone.

All theorems below are in `proofs/WeighPour.lean`.

## The theorem

### Two jugs, a tap and a sink

The player fills a jug to the rim, empties it, or pours until the giver is empty or the taker is
full. Both jugs are empty at first. The contents can be seen.

- **Finite or not (Lean, `small_iff`).** The jugs are like a mechanism with finitely many states
  exactly when some number of fillings of one is as much as some number of fillings of the other.
  Amounts may come from any ordered scale, such as the real numbers. Jugs that hold 1 and √2 are not
  finite (Lean, `silver_not_small`).
- **Reversible or not (Lean, `fair_iff`).** Every move can be taken back by one move exactly when the
  jugs have the same size.
- **The whole puzzle (Lean, `two_jugs`).** Let the sizes be whole numbers p and q without a common
  divisor. Exactly 2(p + q) contents can be reached, those with a full or an empty jug. All but one
  form a ring of 2(p + q) − 1 places, and neighbors are joined both ways. The last one is both jugs
  full, which leads back to the two neighbors of both empty. Every other move ends in a corner, where
  both jugs are full or empty. The fewest moves to a place are its distance along the ring from both
  empty. So one-way moves never help.
- **Measuring (Lean, `measure`).** To have d units in the right jug, 0 < d < q, takes exactly
  2 min(k, p + q − 1 − k) moves, where kp leaves the remainder d after division by p + q.

Example: p = 3, q = 5 and d = 4. Then k = 4, because 12 leaves 4 after division by 8. The answer is
2 min(4, 3) = 6.

If the sizes have a common divisor, measure in units of the largest one.

### Balances against rods

A balance allows a setting when its left side is at most a fixed amount heavier than its right side.
A rod forbids one pattern, and here it may look at any number of plates. Nothing is hidden.

- **Comparing two numbers (Lean, `compare`).** Two rows of n plates show two numbers with the weights
  1, 2, 4 and so on. The rule is that the left number is at most the right one. One balance does it.
  Rods need exactly 2^n − 1.
- **Even number (Lean, `even_rule`).** For n + 1 plates, 2^n balances side by side are needed, and
  2^n rods are enough. Here the seesaw saves nothing.

### A beam that settles at once

The beam falls left when the load is at least `high`, falls right when it is below `low`, and stays
where it was in between (the dead zone). The player moves weights, and the beam blocks nothing.

- **(Lean, `beam_fair`)** Every step can be taken back exactly when no single step of the player
  leads from the dead zone to a load outside it.
- **(Lean, `no_memory`)** Without a dead zone the side of the beam follows from the weights, and
  every step can be taken back. The beam adds nothing except what it shows.
- **(Lean, `beam_small`)** With finitely many settings of the weights the beam is always like a
  finite mechanism. So a sliding box with one latch can do the same.
- **(Lean, `rocker_moves`, `rocker_one_way`)** Take one weight that lies in the left pan, on the
  table or in the right pan. The beam leaves the left side only through the weight in the right pan.
  That is a latch, and the weight is its button.

## Why it works

Pouring keeps the total. For each total between empty and full there are just two contents with a
jug that is full or empty. Pouring goes back and forth between these two. Then the left jug is filled
or the right one is emptied, and the total changes by +p or −q. So the total moves p marks at a time
around a dial with p + q marks. It passes every mark once when p and q have no common divisor. When
the sizes have no common measure it never returns.

Two settings that both break a rule may still be caught by one part. A rod that catches both also
catches every mixture of them. A balance that catches both has to catch one of every two settings
that together use the same plates. For comparing numbers look at the settings (k, k − 1). Two of them
have an allowed mixture, so each needs its own rod. For the even rule look at the odd settings. Move
the same plate, one in which they differ, in both. Both become even, and together they weigh the
same. So no balance catches two odd settings.

## What was known

- That d can be measured exactly when the greatest common divisor divides it, and the way around the
  ring, are classical. For n jugs the fewest steps are known up to small constants, see
  [the optimal jug measuring problem](https://ir.lib.nycu.edu.tw/bitstream/11536/9338/1/000256199100005.pdf),
  which improves bounds of Boldi, Santini and Vigna. [A graph for three jugs](https://arxiv.org/abs/2308.13868)
  lists all pours and searches for shortest paths. Only summaries of the theorems were read.
- Jeroslow showed in 1975 that the even rule needs 2^(n−1) inequalities for n switches. It is cited in
  [Kaibel and Weltge](https://arxiv.org/abs/1311.3255), whose introduction was read.
- [Balance machines](https://www.cs.auckland.ac.nz/~cristian/crispapers/balance_machines.pdf) build
  gates and a memory from balances, as sketches.
- No earlier result was found for the full list of moves of two jugs, for the line between finite and
  infinite, or for the exact count 2^n − 1. The search was short.

## What is not covered

- Amounts are exact. Real jugs have a finite error, so the infinite case is an ideal.
- The player cannot stop a pour in between. Three or more jugs are not in Lean.
- With hidden pieces far fewer rods can compare two numbers, for example by passing the result from
  digit to digit (unchecked here). The count 2^n − 1 is for visible plates only.
- A beam that also blocks other parts is not treated. It can lock its own weight in and is then
  one-way without a dead zone. The falling domino in `proofs/FallingLatch.lean` is of that kind.
- The beam is not joined to the box in `proofs/OneLatch.lean`.

## Water is kept

Put the water into a third jug instead of a tap and a sink. Let the third jug hold at least p + q,
and let there be p + q units in all. Then the third jug can always fill another jug and can always
take what is poured into it. So this is the same puzzle with no tap (written, by this argument). The
amount in the third jug follows from the other two. It is a rule on all jugs that no part enforces.

## For a designer

- **Two jugs are a long ring from two parts.** The sizes 12 and 13 give a ring of 49 places. There are
  tempting one-way moves, and all of them lead back near the start.
- **A seesaw with a stop is a comparison.** Use it when a rule is about more and less. Do not use it
  for even and odd.
- **A seesaw with some friction is a latch without a spring.** One weight carried from pan to pan works
  it.
- **To try:** let the water of two jugs be the weights. The jugs stand in the pans, and the beam opens
  a slide only when the left jug is heavier. Then a place on the ring is the key to a slide.

## Open

- Two jugs without a common measure, where the player only sees which jugs are full or empty. Is the
  puzzle still not finite? First step: show that two different totals are at some time on different
  sides of q.
- Three jugs with a tap. Is there a description as exact as the ring? First step: list which moves can
  be taken back for the sizes 2, 3 and 5.
- Which beams make a latch when they also block plates? First step: one beam, one weight and one rod.
