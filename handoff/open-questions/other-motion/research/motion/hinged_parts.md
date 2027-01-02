# One lever lets plates trade places, and hinges add nothing else

Hinged parts make no puzzle that sliding blocks can't make under a reading. But sliding blocks with square faces have one weakness. In one push all plates that move go the same way. So three plates of which exactly one is up, where each can take the place of the up one in a single push, are impossible for sliding blocks. One lever is enough for this. The same lever serves every puzzle whose moves can be reversed, and with one latch every finite puzzle. Levers without blocks make no maze at all.

## The theorem

The player reads the position directly on plates with two places. One push may move many parts at once. A lever makes one part go down while another one goes up. A latch goes in at any time and comes out only while a button is in. No two positions look the same on the plates.

**1. Exactly these puzzles** (Lean, `which_puzzles` in `proofs/OneLever.lean`). A finite puzzle can be built as a box of blocks with the parts in the left column exactly when it meets the condition on the right.

| In the box | The puzzles |
| --- | --- |
| sliding blocks | Every move can be reversed. There is a way to mount the plates such that each move pushes all its plates the same way. |
| and one lever | Every move can be reversed. |
| and one latch | There is a way to mount the plates such that each move pushes all its plates the same way, and all one-way moves go the way of the latch. |
| one lever and one latch | Every finite puzzle. |

The impossible half (`only_allowed`) holds for solids of any shape and number. The possible half (`builds`) gives connected blocks made of cubes. The box has n + N + 3m + 7 parts for n plates, N positions and m moves (`parts_count`). A reversible move counts twice in m.

**2. One of three** (Lean, `one_of_three`). Exactly one of three plates is up, and one push puts any other one in its place. No box without a lever is this puzzle, also not with a latch. A box with one lever is.

**3. A list of collisions is a set of blocks** (Lean, `Plan.meet_iff`, `Plan.shape_whole`, `Plan.wall_whole`). Some parts slide in one plane. Write down any finite list of forbidden displacements between two of them. There are connected blocks between a floor and a lid that collide exactly when the list says so.

**4. Hinges add no puzzle** (Lean for the step from pieces to states, `small_of_pieces` in `proofs/HingedParts.lean`. Written for the rest). Take finitely many rigid parts joined by hinges, with finitely many looks, each described by polynomial conditions. This mechanism plays like a finite one, and every move can be reversed.

**5. Levers alone make no maze** (Lean, `straight`, `straight_clean`, `every_set`). Straight slotted levers across parallel plates give linear equations, and with stops they give linear inequalities. Such rules can allow any chosen set of settings. But from every allowed setting one straight push leads to every other one, and no third setting shows up on the way.

**6. The cost of a weighted rule** (written). A rule "the weighted sum of n plates is at most b", with no weight zero and n at least 2, needs exactly n - 1 levers if each lever ties three points and there is one stop.

## Why it works

*One way only.* Blocks with square faces can push each other only in the direction in which they move. So all parts in one push go the same way by the same amount. Let each pair of three plates swap in one push. Then the two plates of each pair must be mounted in opposite senses. With three plates two of them have the same sense, and they can't swap.

*One lever for all moves.* For each move there is a bar that holds the plates that rest, a grip that ties the rising plates to one end of the lever, and a grip that ties the sinking plates to the other end. For each position there is a bar that holds all plates. Two sliders and a bolt see to it that one bar is always in. The player pushes in the bar and the grips of a move, pulls the old bar out and turns the lever. All plates of the move go at once.

*Why a latch alone goes only one way.* A one-way move needs a push that can't be taken back. Only the latch forbids a push, and only when the latch would come out. So the latch went in during the one-way move. Without a lever all plates moved along with it.

*Hinges.* A hinge says that two points coincide, and a rigid part says that distances stay. These are polynomial equations. Two parts not overlapping, and a stop, are polynomial conditions too. The set of all placements with a given look is cut out by finitely many such conditions. So it has finitely many connected pieces, and in each piece a continuous motion joins any two states. Take the pieces as states. Two of them are neighbors when a motion that changes the look once leads from one to the other. A motion can be run backward. Then `small_of_pieces` applies. Plays with infinitely many changes of the look are not plays here.

*The lever count.* Take a smallest set of k levers with h hidden rods, and drop each lever whose equation follows from the others. The plates can move freely near a setting inside the allowed region, so the k equations leave at least n free numbers out of n + h. This gives h at least k. Each lever touches three things. Each plate is touched at least once, the rod with the stop at least once, and each other rod at least twice. Otherwise that rod and its lever could go. So 3k is at least n + 1 + 2(h - 1), which is at least n + 2k - 1. Hence k is at least n - 1. A chain of levers, each adding one plate to the weighted mean, attains it. Fixed pins turn the sign of a weight.

## What was known

- [Kapovich and Millson](https://arxiv.org/abs/math/9803150) show that every compact real algebraic set is the space of a planar linkage, up to finitely many copies.
- [King, Theorems 1.1 and 1.2](https://arxiv.org/abs/math/9811138) gives both directions in every dimension, also with cables. Spaces of bars with cables are exactly the compact sets given by polynomial equations and weak inequalities, up to free motion of loose components. Only the theorems were read.
- [Merkle and others](https://arxiv.org/abs/1801.03534) build logic from pivots and a balance, with no formal theorem.
- `one_latch` and `plates_on_rods` give every finite puzzle when positions may be read as a code on the plates.
- The slotted lever as an exact mean is in [Seven handles](../spaces/face_mechanism.md).

That a lever turns a push around is very old. A search of this library and four short web searches found no earlier exact list of the four cases and no earlier one-lever box. This is not a proof that none exists.

## What is not covered

- The lever and the latch are rules in the Lean file, and the blocks are solids. A real lever needs slotted ends and a layer of its own.
- Faces are square. A wedge also turns a push around, so it can replace the lever.
- The box counts as built in every position. How its layers are put together is open.
- Parts move by whole cubes. Without a lever `grid_motion` says that free sliding adds nothing. With a lever this is not proved.
- Hidden pushes and force are not counted. Real levers jam when the load sits far off center.

## For a designer

The building block is the **trade**. One push brings one thing up and takes another one down. Blocks can't do this in any number. A single lever can do it for the whole puzzle if grips choose which plates hang on it.

One combination to try is one lever with swappable grips, and a latch on the same lever. The player first chooses who is tied to the lever and then pushes. Some choices click and can't be taken back. A small version has three figures of which exactly one stands.

Do not build a puzzle from levers alone. Every position would be one push away from every other one.

## Open

- How few hidden parts are enough with one lever? The box here uses three parts for each move. First step: count for the three plates of `one_of_three`, where a search over few parts is small.
- Does free sliding add anything in a box with one lever? First step: round the positions as in `grid_motion` and check two parts that move against each other.

## Second reading of the lever

This covers points 1 to 3 and `proofs/OneLever.lean`.

| Claim | Verdict |
| --- | --- |
| `only_allowed` | Right, for solids of any shape and number. A push may take along any parts that go the same way, also parts that do not touch, so the model allows more than a hand can do. |
| Two hands that push two ways at once | They gain nothing without a latch. By `grid_motion` any free motion can be replaced by whole steps in which all parts go the same way. With the latch rule this is not proved. |
| `builds`, `which_puzzles` | Right. The plates are tied to the lever by contact, so a real push of the lever moves them. That no two positions look alike is a condition in Lean and was missing in the text. |
| `one_of_three` | Right, for square faces and no weight. A wedge can also do it. |
| `parts_count` | Right. For the three plates of `one_of_three` it gives 3 + 3 + 18 + 7 = 31 parts. |
| "The same lever serves every other puzzle too" | Overstated. One-way moves need the latch as well. Corrected. |

The lever is a rule and no solid part, as the note says. The repository has levers that [take the mean of two travels](../travel/lever_prior.md), which is another use. The Lean file is unchanged, was run again after `Motion.lean` and uses only the three usual axioms.
