# Filing for friction_holds

## index/theorems.md

### one_loose_plate
- status: lean
- where: proofs/FrictionHolds.lean `one_loose_plate` `every_puzzle` `plate_in_reach` `plate_one_piece` `walls_one_piece`; research/motion/friction_holds.md; lab/push_plate.py
- says: A hand that only pushes one peg, one loose plate that it can't touch and one fixed groove board are every finite puzzle, one-way moves included. Plays with k changes of the shown position are the solutions with k moves. The hollow and the peg are the same for all puzzles with N positions and only the plate changes. The groove measures 5N by 4N cells. No latch, spring or weight is needed, because what is not pushed stays.
- limits: Friction is the rule that parts stay. Its size, jamming and gaps are not treated. The peg moves the plate only by its bumps and never by rubbing. Parts are whole cubes and never turn. How the hand holds the peg in the closed hollow is not treated. Steps between moves are not counted. Starts are the homes of the peg with the plate in the west.
- for: M limit
- needs: Motion

### touch_all
- status: lean
- where: proofs/FrictionHolds.lean `touch_all` `hands_fair` `out_of_reach_needed`; research/motion/friction_holds.md
- says: Solid parts of any shape and number are pushed by one finger, never pulled, and stay when they are not pushed. If the finger can touch every part, every play can be taken back. So a puzzle with a move of no return needs a part that the hand can't touch. If the hands can hold several parts at once, one push takes one push back.
- limits: Parts are made of unit cubes and never turn. One-way shortcuts remain possible with one finger, because one push may need several pushes to be taken back.
- for: M limit
- needs: Motion

### gaps_close
- status: lean
- where: proofs/FrictionHolds.lean `ends_iff` `gaps_close`; research/motion/friction_holds.md
- says: Blocks in a channel that are pushed only from its two ends can reach exactly the arrangements in which all places are clipped to one interval, and those in which all blocks are pushed together. No gap ever grows.
- limits: A push from an end is a rule about places. The ends of the channel are not part of the statement.
- for: M limit
- needs: Motion

## index/lean.csv

FrictionHolds,one_loose_plate every_puzzle touch_all hands_fair out_of_reach_needed plate_in_reach ends_iff gaps_close,"A hand that pushes one peg and one loose plate that it can't touch play every finite puzzle on one fixed board with exact move counts, one-way moves included and without a latch; if one finger can touch every part every play can be taken back; blocks pushed only from the ends of a channel never get a gap back",Motion,M limit

## index/known.md

### sokoban_one_way
- cite: Culberson, Sokoban is PSPACE-complete, technical report TR 97-02, University of Alberta, 1997, https://era.library.ualberta.ca/files/zw12z681d/TR97-02.pdf
- says: A pusher can go through a certain passage from A to B as often as it likes, and the box in it ends at the same place each time. Going from B to A puts the box where it can't be recovered. With such passages Sokoban is PSPACE-complete.
- read: a machine summary of the report and of its web page on the gadgets, not the proof
- gives: One-way moves from pushing alone, with one box for every passage.
- use: Compare with `one_loose_plate`, where one pushed part serves all moves.
- for: M limit
- where: research/motion/friction_holds.md

(`door_gadgets` already covers Bosboom, Demaine and others. Add research/motion/friction_holds.md to its `where`.)

## index/dead_ends.md

### push_only_is_one_way
- tried: Get a move of no return only from the rule that the hand pushes and never pulls.
- why: If one finger can touch every part, it pushes the parts back one after the other.
- where: proofs/FrictionHolds.lean `touch_all`
- instead: Keep one part out of the hand's reach (`one_loose_plate`).
- for: M limit

## research/open_questions.md

| [How small can the tile of the push plate be?](motion/friction_holds.md) | One peg and one loose plate play every finite puzzle on tiles of five by four cells (`one_loose_plate`). | (cost) Search all tiles of four by four cells by computer. Keep the rule that one bump depends on the move and one only on equal row and column. |
| [Does the push plate survive a real print?](motion/friction_holds.md) | The proof has no gaps and the plate never turns. | (example) Use the rule for off-center pushes (`two_corner_friction`) to find the guide length for four positions. |

## index/plain_words.md

- one-way, oneway, ratchet, irreversible, return: one_loose_plate touch_all gaps_close
- slide, sliding, push, slider, block: one_loose_plate gaps_close
- lock, locked, key, keys, latch, unlock: one_loose_plate
- dead, end, mistake, trap, undo, safe: touch_all gaps_close
- friction, stay, hold, wedge, screw (add this line): one_loose_plate touch_all two_corner_friction
