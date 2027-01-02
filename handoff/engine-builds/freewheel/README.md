# Freewheel

**Partial.** Works: printing, assembly, all moves and blocked moves of the board with 22 pegs, on one start. Does not work yet:
a push high on a peg locks at friction 0.37, so it needs wax. Next step: the board with 18 larger pegs, begun in `rings18/`.

Two rings cross twice. Ten bells (fat at the bottom), ten mushrooms (fat at the top) and two plain
pins stand mixed up in them. At the front crossing each ring runs through a doorway: a yellow one
shaped like a bell, and a red one shaped like a mushroom.

## How to play
1. Push any peg. Its whole ring slides, like beads. Finger and thumb on opposite pegs is easiest.
2. Bells pass the bell doorway, mushrooms pass the mushroom doorway, pins pass both.
3. A wrong peg stops at the doorway, right on the crossing, where the other ring can carry it off.
4. You win when both rings run all the way round: all bells in one ring, all mushrooms in the
   other, the two pins on the crossings. Where the rings cross, a two-colour tile shows which ring
   is which: bells run along its yellow half, mushrooms along its red half.

To mix it, pull both home plates off by their doorways, shuffle the pegs any way you like, and press
the plates back. Every mix can be solved. Mixing by pushing alone stays shallow: 80 random pushes
end about 8 pushes from home.

## Where it comes from
The project's work on moves that are only sometimes allowed (`research/boards/partial_actions.md`,
`research/background/rotations.md`, `research/puzzles/comb_fit.md`): a move that depends on the shape
at one spot can still leave every arrangement within reach. In the plastic, that spot is the
doorway. A ring turns only if the peg at the doorway fits, and an exact search shows that all
42,678,636 arrangements can be brought home. That holds because both doorways stand at the same
crossing. In a small copy of the board with the doorways at two crossings, some mixes can never be
solved, and `test.js` shows it.

## Numbers
Two rings of 12 share 2 places, so there are 22 pegs. The longest shortest solution is 29 pushes and
the average is 14.1, with about four choices each time. Level 0 starts are 4 to 6 pushes from home,
level 1 is 9 to 11, level 2 is 14 to 17, level 3 is 22 to 29. One push is one ring, any distance.
Lazy play does not work: of 1,000 full mixes, the best fixed rhythm of pushes solved 0.8%, and always
taking the best-looking push solved 0.5% of 200.

With the doorways on the inner side of the crossing the same board is harder (longest 46, average
25.9), but there they hide behind the pegs. We chose the side where you can see them.

## Why 22 pegs
The rule also works with fewer. This table is from the first search for loops, which used rounded squares only.

| Pegs | Mixes that can be solved | Longest, average | Best fixed rhythm solves | Can the rings be built? |
|---:|---|---|---:|---|
| 16 | all 411,840 | 22, 11.5 | 1.7% | None found with 9 round feet. |
| 18 | all 1,969,110 | 23, 11.8 | 24% | Only with corners so tight that they lock at friction 0.26. Better loops were found later, see below. |
| 22 | all 42,678,636 | 29, 14.1 | 0.8% | Yes, with corners of 1.4 peg spacings. |

Feet that push each other must touch, and then the rings have to cross at nearly a right angle and
run straight for a while on both sides of each crossing. That set the length of the loops here.

**Two smaller boards look possible and are not built yet.** Both keep every mix solvable, by a search of all
of them. The shapes are only worked out on paper.
- 14 pegs of 23.7 mm: two rings of 8 that share one step, so there is no middle island. Longest 14 pushes, mean 8.0.
- 18 pegs of 22 mm: two rings of 10 with the shared places 3 steps apart. Longest 23 pushes, mean 11.8.

## Print and build
27 pieces, no supports: one tray (129 x 129 mm), two home plates, two small tiles and 22 pegs. They
take two plates of 220 x 220 mm: the tray with both home plates on one (206 x 134 mm), the pegs and
tiles on the other. (At 20 mm spacing the red plate moves to the second one.) Everything prints as it stands, only the tiles lie upside down. Finished it is
about 28 mm tall. No glue, and no small loose pins.
1. Press the two tiles onto the island in the middle: yellow towards the red plate, red towards the
   yellow plate. That is right, because the rings cross there.
2. Put the pegs into the tray. The rim and the island have a sloped lip. Lean a peg about 10 degrees,
   hook its foot under that lip and stand it up. At the two crossings just drop it in.
3. With the pegs at their stops, press the yellow and the red plate straight down over them. Each
   sits on three round bosses, 8.2 mm wide, with 0.16 to 0.2 mm of air and three thin ribs that crush
   by 0.1 mm. Pull the plates off by their doorways.

The notches along the plates let them pass the pegs. They also mark the stops.

## Friction
**This board is not good enough yet.** These are sums, not measurements. Plan for a friction of 0.5 with dry
PLA on PLA, 0.6 at worst and about 0.25 with candle wax. Every push should still work at 0.6.
The weakest one here, high on a peg, locks at 0.37 and is the reason to build a board with larger pegs.
Until then wax the feet and push low.

**Round the corners.** A pushed peg presses the next one against the outer wall, at most 21 degrees
away from the track. The corners lock for good at friction 1.1, or 0.69 if the feet rub on each other
in the worst possible way.

**Tipping.** A peg pushed high up leans, and its foot wedges between floor and lip. This comes first.

| Where you push | Locks at friction | Works dry, at 0.5 |
|---|---:|---:|
| A bell, at its skirt | 0.69 | yes |
| A mushroom, at its rim | 0.48 | no, only with wax |
| Any peg, at the very top | 0.37 | no, only with wax |

**How hard to push,** at the rim of a mushroom, feet in balance (worst possible rubbing in brackets):

| Friction | One finger | Finger and thumb on opposite pegs, each |
|---:|---:|---:|
| 0.2 | 0.1 N (0.3) | under 0.1 N |
| 0.3 | 0.6 N (3.4) | 0.1 N (0.2) |
| 0.4 | 4.2 N (96, stuck) | 0.5 N (1.8) |

So turn a ring like a dial, with finger and thumb on opposite pegs, and push low. If a ring feels
heavy, run it back and forth twenty times, scrape the first-layer lip off the feet, and rub candle wax
on the feet and the outer wall.

## Checked by computer
- **Print:** eight shapes, no supports, longest ceiling 14.8 mm. All together they cover 203 x 233 mm, so two plates.
- **Other sizes:** all five peg spacings (16 to 20 mm) at gaps of 0.2, 0.35 and 0.55 mm print without
  faults: no wall under 1.2 mm, no long overhang.
- **Assembly:** all 27 pieces go together one at a time. With all 22 pegs standing, both plates lift straight
  off and go back on, in either order.
- **Motion (start 42, level 1):** 91 ring steps run free and 309 of 309 wrong tries are stopped by at least
  1.3 mm of plastic. The 18-step solution wins. It also holds with gaps of 0.2 mm and 0.55 mm.
- **How it stays quick:** a ring step moves 12 pegs. Pegs of a kind are alike, so each different step
  (place, direction, kinds of the pegs around it) is swept in full once, and only repeats are left
  out.
- **Other starts:** not checked on this shape. An earlier shape passed a shorter check at all four levels. The
  stored pushes of all 552 starts do bring them home (next line).
- **`test.js`:** 11 of 11 pass. A second solver replays all 552 stored starts, finds no shorter way for 52
  near ones, and shows on a small copy that only one arrangement lets both rings spin. Every spacing
  builds at the tightest and the loosest gap. The page can play every push of a solution.

## Not checked
Nothing has been printed and nobody has played it. Open until someone does: real friction, how far
the slack in a ring (about 3.6 mm) puts a peg off centre at a crossing, how well the plates and tiles
grip after many pulls, and how strong the doorways (about 3 mm thick) are as handles.

## Similar things
Hungarian Rings and US4509756 have crossing loops of balls, without doorways. We found no ring puzzle
whose doorways select by shape, but the search was short.
