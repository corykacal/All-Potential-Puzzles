# One hidden magnet is the latch of every puzzle, and magnets that only attract forget

Take plates that the hand moves and hidden magnets that flip by themselves. Magnets add no new puzzle to solids with a latch. They add three other things. Rules work through a closed wall without contact. A magnet remembers, so one of them replaces the latch. And one magnet reads all plates at once, so ten magnets tell odd from even for a thousand plates. The sign of the pushes decides the rest. If no push is negative, a move that only puts plates in, or only takes plates out, has one result in every order of the flips. And after one sweep the board forgets everything whenever all plates are out. If some magnets repel, the board can count.

## The model

Every part is off or on. A plate that is on gives each magnet a fixed push. A magnet that is on gives each other magnet a fixed push, the same both ways. A magnet goes on when its sum reaches one number, and off when its sum is below a second number that is not larger. Between the two it stays. The hand may move any plate at any time.

## The theorem

All statements are accepted by Lean. Lines marked "written" are not in Lean.

1. **Settling ends** (`comes_to_rest`, `settling_ends`, `no_loop` in `proofs/Magnets.lean`). While the plates stand still no state is seen twice, and the magnets come to rest. If no part is held by a hand, nothing ever goes round in a loop.
2. **Attraction is exactly the condition for a sure result** (`attract_iff`). Fix the pushes between the magnets. They are all at least zero if and only if the following holds for every choice of plates and thresholds: start at rest, move plates so that the pushes on all magnets change in one direction, and every order of flips ends in the same state.
3. **One sweep and the board forgets** (`forgets`, `forgets_in`). Let all pushes, those of the plates too, be at least zero. Put all plates in, take them all out. From then on, whenever all plates are out and the magnets rest, every magnet is in its home place, whatever happened in between. The same holds for all plates in.
4. **Attraction can't count** (`no_count`). With one such plate every press after the first changes nothing.
5. **Repulsion can** (`clicks`). One plate and six magnets switch between two states at each press, like a ballpoint pen, in every order of the flips.
6. **One magnet replaces the latch** (`one_magnet` in `proofs/MagnetLatch.lean`). For every N from 3 on, one box of sliding solids whose latch plate is a magnet plays every puzzle with at most N positions, one-way moves included. Move counts are exact between states in which the magnet rests.
7. **Odd or even** (`odd_iff` in `proofs/MagnetCount.lean`). A chain of K magnets shows whether an odd number of n plates is in exactly when n < 2^K. In a chain each magnet feels the plates and the earlier magnets only. Making each magnet much stronger than the later ones turns every chain into a board with pushes both ways (`Chain.rest_iff`).
8. **Nothing new as a puzzle** (`Board.small`). A board has finitely many states.

Written: rods that read at most three pieces each need at least n/3 rules for odd or even, with any hidden parts. Each plate must be named by some rule, because moving one plate alone always changes the answer. So magnets save an exponential factor here.

## Why it works

- With equal pushes both ways there is an energy, and every flip lowers it.
- Attraction keeps order. If everything that is on in one state is on in a second state, and the second one rests, then the first never gets past it. Two results of the same start are each below the other, so they are equal. The home state and the state after the sweep hold every later play between them in the same way.
- Two magnets that repel, both pushed on by one plate, are a race. The first one wins.
- In the clicker two magnets remember. While the plate is in, the first takes the opposite of the second. While it is out, the second copies the first. The four others pass this on, each only in one place of the plate. Every one of them pushes back only in the direction in which the part already stands.
- For odd or even, pair the plates and hold the one of each pair that the first magnet feels more. That fixes the magnet and leaves half of the plates free.

## What was known

- [Hopfield](https://en.wikipedia.org/wiki/Hopfield_network) and Goles: symmetric pushes settle.
- [Dynamic self-loops in networks of passive and active binary elements](https://arxiv.org/abs/2412.12658): the same for magnets with two thresholds, and no endless flips for positive pushes. A summary of the main part was read. It makes no claim about the order of flips.
- [Sethna and others 1993](https://arxiv.org/abs/cond-mat/9210018): in a ferromagnet under one shared field a state returns when the field returns to an extreme value. The proof uses the comparison of histories by Middleton (no passing). Statement 3 is this idea for many plates.
- [Kautz 1961](https://scilit.com/publications/a2c74f14c75cc5f8cda040e47935f32f): odd or even with about log2(n) threshold elements. Only the abstract was read. The exact bound may be there.

No earlier result was found for 2 as an equivalence, for 3 with many plates, or for 6. The search was short.

## What is not covered

Pushes are fixed numbers. Distance, friction, weight, torque, halfway places and the force on the hand are left out. The plates of statements 1 to 5 and 7 are never blocked. The bound in 7 is for chains only. Six is not claimed to be the fewest for a clicker.

## For a designer

- **Building block.** A hidden magnet that is pushed in strongly by a driver outside and out weakly by a button inside. It is a latch without spring, contact or opening.
- **Sure or surprising.** Use only attraction if every copy should behave the same. Use one repelling pair if a race is wanted.
- **Free reset.** An attracting board resets itself: all plates in, then all out. So never hide a goal there that must be remembered with all plates out.
- **Worth trying.** Three plates on a closed lid and two hidden magnets. The first and much stronger one goes over when at least two plates are in, and it then pushes the second one off with twice the push of a plate. The second opens the bolt exactly when one or three plates are in.

## Open

- Can magnets that feel each other in a circle do odd or even with fewer than a chain? First step: three magnets and eight plates.
- What is the fewest number of magnets for a clicker whose result does not depend on the order? A random search over small pushes with up to four magnets found none. That is not a proof. First step: list all behaviors of three magnets.
