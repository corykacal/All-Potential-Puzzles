# What string, wire, bending parts, hinges and paper add to loose rigid parts

**No new kind of puzzle, as far as they are modelled here and have a finite length. For a thick rope this is proved up to a small slack. They save hidden places, and one lever lets two visible parts trade places in one push. Several of them can do less than loose blocks: a ring on a rope, closed rings on a bar, a flexagon and straight levers can't make every maze.**

Status: this page sums up eight notes. Every claim has its own mark. **Lean**: accepted by Lean for the stated model. **Written**: a complete proof in the linked note. Small cases were also searched by `lab/soft_parts.py`. Nothing was built or tested by hand.

## The words

- **Loose rigid parts** are solid blocks in a closed box that only slide. They play exactly the finite puzzles in which every move can be taken back, when a position may be written in a code on many plates ([PlatesOnRods.lean](../../proofs/PlatesOnRods.lean) `box_iff_undoable`, [UniversalPuzzle.lean](../../proofs/UniversalPuzzle.lean) `machine_iff_undoable`). If such parts may also turn, they still do nothing beyond finite mechanisms with reversible moves. This is the written argument for hinged parts, with no hinge.
- Two mechanisms **play alike** when whatever is done with one can be done with the other, with the same number of visible changes. A mechanism is **small** when it plays like one with finitely many states ([Motion.lean](../../proofs/Motion.lean) `Alike`, `Mech.Small`).
- A **place** is one of the finitely many positions of a part. A hidden part with many places can stand for many parts with few places. So "saves parts" below always means hidden parts with at most q places each.

## What they can do that loose rigid parts can't, or only at a price

| Part | What it does | What loose rigid parts need for it | Status and name | Note |
| --- | --- | --- | --- | --- |
| Cord with a length limit | One cord says "at most k of these n plates are in". | If the plates have two places and no side play, m hidden parts with q places need q^m at least the number of ways to choose k of n, for k at least 2. With side play the tips of the plates do it without hidden parts. | Lean: `count_need`, `count_one`, `wedges_are` | [one_cord](one_cord.md) |
| Thread tied to the start of a maze | It remembers the whole way of the walker, apart from detours walked back. | For a thread that reaches L corridors, with d+1 ways at every place: 2L+1 states for d = 1, and ((d+1)d^L - 2)/(d-1) for larger d. Nothing finite does it for an endless thread in a maze with a loop. The maze has no double corridors. | Lean: `thread_is_unfolding`, `thread_size`, `nothing_iff_no_loop` | [winding_string](winding_string.md) |
| Thick rope past n posts | It keeps one bit for each post, the side on which it runs. | At least 2^n states. | Lean: `rope_memory`, `same_place`, `tied_rope` | [thick_rope](thick_rope.md) |
| Bendy strip behind a row of plates | One strip with four bends at each site checks "at least one of r is on" in each of k groups, for every k. | m hidden parts with q places need r^k at most 2^k q^m. If the plates don't touch each other, r^k at most q^m. | Lean: `groups_plays`, `rigid_price`, `rigid_price_apart` | [flexible_part](flexible_part.md) |
| The same strip against real polyhedra that turn | n hidden snaps in one strip. | At least a constant times n / log(nc) bodies with c faces each. | Written | [flexible_part](flexible_part.md) |
| One lever | One push lifts one plate and lowers another. With one lever a box shows every finite puzzle with reversible moves directly on its plates. | Impossible for blocks with square faces, in any number. They need a code on the plates instead. | Lean: `one_of_three`, `one_lever`, `which_puzzles` (the lever is a rule, not a solid) | [hinged_parts](hinged_parts.md) |
| Folded paper, layers only | Folded layers enforce every rule on n pairs of layers that stays true when the paper is turned over, and every rule if one more pair is held. | No comparison was made. | Lean for lists of layers: `folded_iff`, `shown_iff`, `held_shows` | [paper_layers](paper_layers.md) |

## What they can't do

| Part | What it can't do | Status and name | Note |
| --- | --- | --- | --- |
| Cord with a length limit | Anything that a row of wedges in a channel can't do. | Lean: `cords_alike` | [one_cord](one_cord.md) |
| Cord that plates only pull on | Forbid a setting and allow the same setting with one more plate in. For k separate forbidden pairs fewer than k cords are never enough. | Lean: `cords_iff_closed`, `pairs_cords` | [one_cord](one_cord.md) |
| Thread of a fixed length | Go beyond a finite mechanism with reversible moves, in a maze with finitely many corridors. If nobody sees the walker, it is one switch with two positions. | Lean: `short_is_small`, `thread_fair`, `dark_is_switch` | [winding_string](winding_string.md) |
| Thick rope of a fixed length | Go beyond a finite mechanism by more than any given slack. Without slack this is open. | Lean for the step from cells to states: `finite_between`. Written for the cells of a rope. | [thick_rope](thick_rope.md) |
| Ring on a rope, only the place of the ring is seen | Play a puzzle with a round tour of three or more positions. It plays exactly the finite joined reversible puzzles without one. | Lean: `no_loop`, `ring_on_rope` | [thick_rope](thick_rope.md) |
| Closed wire rings on one bar | Play a puzzle with a loop. Whatever is read from them, they play only finite trees. Every finite tree occurs, if only the last ring on the bar is read. With all rings in view n rings show 2^n positions. | Lean for an assumed law of the rings: `rings_iff_tree`, `tree_rings`, `one_direct_way`, `wire_small` | [wire_puzzles](wire_puzzles.md) |
| Bendy strip | Go beyond a finite mechanism with reversible moves. Check a rule that needs unbounded memory along the row, such as "the left half equals the right half", with a bounded number of bends. Move freely with only the w bends that show a rule. Some rules need w times w bends for that, and w times w are always enough. | Lean: `Strip.small`, `Strip.fair`, `playable`, `square_plays`, `square_needed` | [flexible_part](flexible_part.md) |
| Hinged parts with polynomial shapes | Go beyond a finite mechanism with reversible moves. | Lean for the step from pieces to states: `small_of_pieces`. Written for hinges. | [hinged_parts](hinged_parts.md) |
| Straight slotted levers alone | Make a maze. Every allowed setting is one straight motion of all plates away from every other one. | Lean for linear rules: `straight`, `straight_clean` | [hinged_parts](hinged_parts.md) |
| Hexaflexagon with pinch flexes | Have a loop longer than three. With t+2 faces it plays exactly the trees of t triangles. | Lean for pairs of stacks: `flexagon_iff`, `no_long_loop`, `adds_nothing` | [flexagons](flexagons.md) |
| Folded layers | Tell a folding from the same one turned over. Be described by rules on two pairs of layers. In a closed band folded into one stack, no two squares can change places alone. | Lean for lists of layers: `shown_iff`, `two_not_enough`, `band_frozen` | [paper_layers](paper_layers.md) |
| All models on this page in which something moves | Make a one-way move. If the visible parts may go both ways, each step can be taken back. So a one-way move needs something else, such as a latch. | Lean: `wedges_fair`, `thread_fair`, `tether_fair`, `wire_fair`, `Strip.fair`, `step_back`. Written for hinges. | the notes above |

## The bridge

**A mechanism that is small and in which each step can be taken back plays like a closed box of sliding blocks, without a latch** (written, from statements in Lean). Put all states together that no play can tell apart. The result plays like the old mechanism (`merged_alike` in [FlexiblePart.lean](../../proofs/FlexiblePart.lean)) and has finitely many states (`fewest_states`). Its steps between different states are the moves of a finite puzzle, and each can be taken back. By `machine_iff_undoable` and `box_iff_undoable` this puzzle is a box of plates and rods with a reading, with equal numbers of moves. Now read from each position what the old mechanism shows there. A play of the box is a row of single moves with quiet slides between them, so what is shown changes equally often in both.

This is what "goes beyond" refers to in the second table. The bridge gives no good bound on the number of blocks.

## Where the models are kind to the material

- **No friction and no stretch.** A real cord around many bends is hard to pull, and slack may not arrive.
- **No springs.** A bendy strip stays where it is put, and a change at one site costs no length at another. Elastic strips that snap back are not treated here.
- **Wire.** The law for rings around other posts than the one before is an assumption. Bent nails and knots in wire are not covered.
- **String.** Knots, loops of string pulled over a part, and posts that move are not covered.
- **Paper.** It has no thickness. The layers are only ordered, and how the paper gets from one folded state to another is not treated, except for the pinch flex.
- **Cloth, rubber sheets and nets** are not covered.

## For a designer

Use a cord to count, a tied thread or a rope around posts to remember, a strip to carry one note along a row, and a lever to trade. Don't expect a detour from a ring on a rope, from rings on one bar, from a flexagon or from levers alone. Add blocks for that, and a latch for one-way moves.
