# What a weak hand can play on springs

**Status:** Lean for the table and the six further results, except the counts marked computed. Read a second time, see the end. **Unfinished:** shelves for a hand that carries. The theorem that the snap shares with the weight, the pawl and the magnet is in [one_way_parts.md](one_way_parts.md).

Push a part over a humpy, springy landscape and let it rest in the dips. If each push may store only a limited work, a one-way move always ends lower. That one fact decides which puzzles arise. With one dip for each position they are exactly the puzzles without a circle of one-way moves. Put the same position on a low and on a high shelf where needed, and one fixed landscape plays **every** finite puzzle, without a latch. If the hand has a limited force in place of a limited work, steep and gentle ramps do the same with one dip for each position.

The proofs are in [LimitedPush.lean](../../proofs/LimitedPush.lean) and [PushLatch.lean](../../proofs/PushLatch.lean). A [program](../../lab/limited_push.py) checks the classes on all puzzles with at most four positions.

## The model

A landscape is any set of places with a height (the stored energy), and a list of which places are next to each other. It may have any number of dimensions. The part rests in wells. Every step out of a well leads up, and every other place has a step down. The hand starts at rest in a well of height E and can reach places up to height E + F. A limit on the work fits a flick, a dropped hammer or a wound toy. A hand that pushes slowly has a limited force and no limit on its work, so for it the row "limited force" below is the right one. For the push itself two readings are possible.

- **Snap.** The push ends in the next well. This is the usual case for parts that click.
- **Carry.** The hand holds the part, gets back the work on the way down, and may pass through other wells.

## The theorem

| The hand has | A push ends in the next well | A push may pass through wells |
| --- | --- | --- |
| limited work | no circle made of one-way moves alone | nested puzzles |
| limited force | every puzzle | two moves can always be made as one |

Each entry is exact in both directions. Work is for finite puzzles, force also for infinite ones. All are accepted by Lean (`snapped_iff`, `carried_iff`, `force_plays_all`, `force_on_iff`).

**Nested** means: take for every position the position itself and everything one move away. Any two of these sets are disjoint, or one contains the other one. No further condition is needed. Of the 64 puzzles on three positions 38 are nested, 62 have no one-way circle and 29 belong to the last entry. On four positions the numbers are 627, 3608 and 355 of 4096 (computed).

Further results, all accepted by Lean:

1. **One track is enough** (`one_track`). For a hand that carries, every landscape with n wells can be replaced by one slider on a straight track with n wells and n - 1 humps. The wells keep their heights, and the track does the same for every hand strength at once. More dimensions add nothing.
2. **The exact number of wells** (`wells_iff`). Let several wells show the same position. A hand that snaps plays a puzzle with n positions with at most n + k wells exactly when some k positions meet every circle of one-way moves. So 2n wells are always enough (`every_puzzle`). Three positions with one-way moves around a circle need exactly four wells.
3. **Shelves don't do this for a hand that carries** (`carried_shelves`). If p to q is one-way, then whatever is one move from q is one move from p, however many wells show each position.
4. **The table of pushes** (`pushes_iff`). Let t(p, q) be the least push from p to the next well q. A table belongs to a landscape exactly when all entries are positive and t(p, q) + t(q, r) + t(r, p) = t(q, p) + t(r, q) + t(p, r) for every three wells.
5. **Which snap is a latch** (`latch_pair`). Take a latch with two wells, out and in, and one landscape for each place of a button. It serves as the latch of [OneLatch.lean](../../proofs/OneLatch.lean) exactly when the hand can push it in while the button is out, can't get it out while the button is out, and can get it out while the button is in.
6. **One snap and sliding solids play every finite puzzle** (`snap_box`). Latch and button may even share one fixed landscape with four wells (`one_landscape_box`).

## Why it works

A way over a hump is the same way in both directions. From p the hand reaches height E(p) + F, from q it reaches E(q) + F. If p to q works and q to p does not, then q is lower. Around a circle of one-way moves the height would fall forever.

Moves in both directions can lead up again, since the hand does new work after every rest. This is how the hand fills up the energy. A circle that contains a one-way move needs at least one reversible move, and a hidden step between two shelves of the same position counts as one. So a position on a circle gets a low shelf where the part arrives and a high shelf where it leaves. The player climbs the shelf by a push that can be reversed. Each circle needs such a position, which gives the exact count.

For a hand that carries, the reachable places form a ball in an ultrametric space. Two such balls are nested or disjoint. To build the track, take the two wells with the lowest pass between them. Every other well sees them alike. Take one out, line up the rest and put it back beside its twin.

A limited force can't tell how high the part is, only how steep the way is. A ramp may be gentle on one side and steep on the other. So a ring of saw teeth is a ratchet for a hand of limited force, and it can't be one for a hand of limited work with one rest for each tooth position.

## Weak hands and strong hands

Let the hand of a fixed landscape grow. No move ever disappears. Every pair of wells is first closed, then one-way downhill, then open both ways. By the table of pushes, the one-way stage lasts exactly as long as the difference of the two heights, whatever the hump between them. Wells of equal height are never one-way.

For a hand that carries, the lowest passes form a tree, and the n - 1 humps of the track are the edges of a cheapest spanning tree. Groups of wells merge at most n - 1 times as the allowed height grows.

A child lock follows. Choose the humps freely above the wells (`humps`), put the child below a hump and the adult above it. If the wells differ in height by more than the two hands differ in strength, a pair can be one-way for both of them. No lock made this way stops the strong hand while it lets the weak one through.

## What was known

- Lowest passes drawn as a tree are standard for energy landscapes: Becker and Karplus 1997, and [Wales, Miller and Walsh](https://www-wales.ch.cam.ac.uk/pdf/NATURE.394.758.1998.pdf), 1998 (known from secondary sources, not read here).
- DeVinney and Priebe, [A new family of proximity graphs](https://www.cis.jhu.edu/~parky/CEP-Publications/DP-DAM2006.pdf), 2006, Theorem 2: the directed graphs without a circle of one-way arcs are exactly the graphs of points and balls in Euclidean space. So `snapped_iff` gives a known class. Statements read.
- The triangle rule is the [criterion of Kolmogorov](https://en.wikipedia.org/wiki/Kolmogorov%27s_criterion) for reversible chains, here for barriers.
- Teunisse and van Hecke, [Transition graphs of interacting hysterons](https://arxiv.org/html/2404.11344v2), 2024, ask which graphs coupled snapping elements can have under one shared drive. That is a different hand. Statements read.
- No earlier result was found for the exact number of wells. The search was short and covered energy landscapes, catch digraphs, ratchets and multistable materials.

## What is not covered

Parts don't fly on by their own speed. Friction, heat, wear and bending of the other parts are left out. The landscapes of the theorems are built as graphs of channels and humps. That a given one can be made from real springs is not shown. In `snap_box` the work that the button itself needs is not counted. How a push reaches the latch plate inside the box is not treated.

## For a designer

The building block is the **shelf pair**: the same position with a low and a high rest, and a small reversible step between them. The player has to lift the part to the high shelf before the next one-way click will go. One click track with such shelves makes a loop that runs only one way, without a pawl.

Worth trying: one slider on a saw-tooth track behind a soft finger pad. The pad limits the force, so the steep sides are walls and the gentle sides are ways. A player who finds a stiff tool sees a different puzzle on the same track.

## Open

| Question | First step |
| --- | --- |
| Which puzzles can a hand that carries play when positions may have shelves? | Two conditions are necessary: `carried_shelves`, and every set S of positions has a member p such that everything one move from a member of S in reach of p is also in reach of p. Prove that they are enough by nesting copies of wells. With three positions 44 of 64 puzzles occur with up to five wells (computed by the rough program `raw/push_hidden.py`). |
| Which pairs of puzzles can a weak and a strong hand see on the same landscape? | Turn each pair of wells into a bound on the difference of heights and look for a bad circle of bounds. |
| How few humps does a track need for a hand that snaps, if all ways lie on one line? | List the puzzles with four positions that a line of at most six wells shows. |

## Second reading

Every definition and every main statement was read against this note. Both Lean files and the program with its test were run again, and the count of 44 was repeated.

| Claim | Verdict |
|---|---|
| The table of four classes | Right, in both directions. The numbers 38, 62, 29 and 627, 3608, 355 were found again |
| "A weak hand" | The two rows are two different hands. The note did not say which one a real slow hand is. Repaired |
| 1, one track is enough | Right, for a hand that carries only |
| 2, the exact number of wells | Right. Also checked by program for all 64 puzzles on three positions |
| 3, 4, shelves and the table of pushes | Right |
| 5, 6, a snap is the latch | Right. 5 is exact for every pair of landscapes. 6 is the theorem of `OneLatch.lean` with a part that keeps its rule (`OneWayParts.snap_keeps`) |
| "Without a latch" for `every_puzzle` | Right. The landscape itself is the one-way part, since a push can end lower |
| The class of points and balls | Right. Theorem 2 of the paper of 2006 was read again in a machine summary |

The model is fair for a part that stops in every dip. A part with speed flies over the next hump, and then the class for snapping is not the right one. Not checked: the books and papers on energy landscapes.
