# Freewheel

Two loops cross twice. Ten bells (fat at the bottom), ten mushrooms (fat at the top) and two
thin pins stand mixed up in them. A small gate has a bell doorway over one loop and a mushroom
doorway over the other.

## How to play
1. Push any peg. Its whole ring slides, like beads.
2. Bells pass the bell door, mushrooms pass the mushroom door, pins pass both.
3. A wrong peg stops at the door, right on the crossing, where the other ring can carry it off.
4. You win when both rings run all the way round. Every bell is then in the yellow ring, every
   mushroom in the red one, and the pins stand on the crossings.

To mix it again, lift the gate out, give each ring five spins, and push the gate back.
One print plays every start, so a new seed needs nothing printed.

## Where it comes from
The project's work on moves that are only sometimes allowed (`research/boards/partial_actions.md`,
`research/background/rotations.md`, `research/puzzles/comb_fit.md`): a move that depends on the shape at one spot can
still leave every arrangement within reach. In the plastic, that spot is the doorway. A ring may
turn only if the peg at the door fits it, and an exact search shows that all 42,678,636
arrangements can still be brought home. That holds because both doors stand at the same crossing.
In a small copy of the board with the doors at two crossings, some mixes can never be solved, and
`test.js` shows it.

## Numbers
Two rings of 12 share 2 places, so there are 22 pegs. The longest shortest solution is 46
pushes, the average is 25.9. Level 0 starts are 4 to 6 pushes from home, level 1 is 9 to 12,
level 2 is 18 to 23, level 3 is 34 to 46. One push is one ring, any distance.

## Print and build
28 pieces, no supports, 124 x 124 mm and about 27 mm tall. The island and the gate print upside
down, everything else as it stands.
1. Press the frame, then the two home plates, down onto the pins of the tray.
2. Drop each peg into the open middle and slide it along under the lips. Bells and mushrooms in
   any order, or as in the picture.
3. Press the island straight down into the middle. It traps every foot. Do not glue the pegs.
4. Push the gate into the square hole in the island. It lifts out again by its tower.

## Why it should slide
- The lips are flat, not sloped. A peg that is pushed near its top tips a little, and a flat lip
  catches the back edge of its foot. A 45 degree lip would only catch it in the middle, which about
  doubles the friction. That is why the deck is made of separate flat plates.
- The corners are round, with a radius of one peg spacing, so a pushed row never meets a sharp turn.
- Feet are 17.7 mm wide at 18 mm spacing. Centres never come closer than 17.79 mm.

## Checked by computer
Not finished: `check.js` has not run to the end yet, and `test.js` has not been run in its final form.
- Every shape prints without supports, and the tray, frame, plates, island and gate go together by
  straight pushes. One level 0 solution was swept step by step and nothing touched.
- Every arrangement, by an exact search outward from home.
- `test.js`: a second solver replays all stored starts and confirms the near ones are shortest.

## Not checked
Nothing has been printed. Nobody has played it. How smoothly 12 loose pegs run together, how far
the slack in one ring puts a peg off centre at a crossing, and how firmly the pressed plates hold
are open until someone prints it.

## Similar things
Hungarian Rings and US4509756 have crossing loops of balls, without doors. We found no ring puzzle
whose doors select by shape, but the search was short.
