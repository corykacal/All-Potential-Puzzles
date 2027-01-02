# Freewheel

Two rings cross twice. Ten bells (fat at the bottom), ten mushrooms (fat at the top) and two plain
pins stand mixed up in them. At the front crossing each ring runs through a doorway: a yellow one
shaped like a bell, and a red one shaped like a mushroom.

## How to play
1. Push any peg. Its whole ring slides, like beads.
2. Bells pass the bell doorway, mushrooms pass the mushroom doorway, pins pass both.
3. A wrong peg stops at the doorway, right on the crossing, where the other ring can carry it off.
4. You win when both rings run all the way round: every bell on the yellow side, every mushroom on
   the red side, the two pins on the crossings.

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
The rule also works with fewer. The plastic does not.

| Pegs | Mixes that can be solved | Longest, average | Best fixed rhythm solves | Can the rings be built? |
|---:|---|---|---:|---|
| 16 | all 411,840 | 22, 11.5 | 1.7% | No. No loop of 9 round feet fits. |
| 18 | all 1,969,110 | 23, 11.8 | 24% | Only with corners so tight that they lock at friction 0.26. |
| 22 | all 42,678,636 | 29, 14.1 | 0.8% | Yes, with corners of 1.25 peg spacings. |

Feet that push each other must touch, and then the rings have to cross at nearly a right angle and
run straight for a while on both sides of each crossing. That sets the shortest loop.

## Print and build
25 pieces, no supports, all printed as they stand: one tray (127 x 127 mm), two home plates and 22
pegs. Finished it is about 30 mm tall. No glue, and no small loose pins.
1. Put the pegs into the tray. The rim and the island in the middle have a sloped lip. Lean a peg
   about 10 degrees, hook its foot under that lip and stand it up. At the two crossings just drop
   it in.
2. With the pegs at their stops, press the yellow and the red plate straight down over them. Each
   sits on three bosses 8.6 mm wide. Six corners on every boss crush by 0.15 mm, so a hole that
   prints 0.1 mm too big or too small still holds.

The notches along the plates let them pass the pegs. They also mark the stops.

## Will a ring jam?
This is the main risk, so here is the sum. A pushed peg presses the next one against the outer wall
in every corner. With corners of 1.25 spacings it pushes at most 24 degrees away from the track.

Push for a whole ring, at the head of a peg:

| Friction | Feet free to turn until their forces balance | Feet rub in the worst possible way |
|---:|---:|---:|
| 0.2 | 0.1 N | 0.3 N |
| 0.3 | 0.6 N | 3.3 N |
| 0.35 | 1.3 N | 14 N |
| 0.4 | 3.2 N | 78 N, stuck for a finger |

- The corners lock for good at friction 0.99, or 0.65 in the worst case.
- These are sums, not measurements. We assumed that printed PLA on PLA has a friction of 0.2 to 0.4.
  Near 0.4 a ring may already feel stuck. This is the first thing to try on a real print.
- Two fingers on opposite sides halve the corners each push has to turn, which helps a lot.
- A peg pushed near its top also tips. The flat lips of the plates catch the back edge of its foot,
  and it locks only above friction 0.60. That is the first true lock, 1.5 times the roughest plastic
  we assumed.
- Smooth the rim of each foot and the outer wall of the tray if a ring feels heavy.

## Checked by computer
- **Print:** six shapes, no supports, longest ceiling 14.6 mm, everything fits one 191 x 230 mm layout.
- **Assembly:** all 25 pieces go together one at a time. With all 22 pegs standing, both plates lift
  straight off and go back on, in either order.
- **Motion (start 42, level 1):** 91 ring steps run free and 309 of 309 wrong tries are stopped by at
  least 1.4 mm of plastic. The 18-step solution wins. It also holds with gaps of 0.2 mm and 0.55 mm.
- **How it stays quick:** a ring step moves 12 pegs, and sweeping them all every time took too long to
  finish. Pegs of a kind are alike, so each different step (place, direction, kinds of the pegs
  around it) is swept in full once, and only repeats are left out. The full check takes about two
  minutes.
- **Other starts:** two starts at each of the four levels (8 boards) also pass a shorter check of shapes, solution and
  moves. More starts have not had it. The stored pushes of all 552 starts do bring them home (next line).
- **`test.js`:** 10 of 10 pass. A second solver replays all 552 stored starts, finds no shorter way for 52
  near ones, and shows on a small copy that only one arrangement lets both rings spin. The page can
  play every push of a solution.

## Not checked
Nothing has been printed and nobody has played it. Open until someone does: real friction, how far
the 3.6 mm of slack in a ring puts a peg off centre at a crossing, how well the plates grip after
many pulls, and how strong the doorways (3.6 mm thick) are as handles.

## Similar things
Hungarian Rings and US4509756 have crossing loops of balls, without doorways. We found no ring puzzle
whose doorways select by shape, but the search was short.
