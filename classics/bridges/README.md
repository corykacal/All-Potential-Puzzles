# Bridges

> **Dropped. Do not print.** The rings jam in simulation. [What went wrong](#why-it-was-dropped)
> explains the evidence. The files stay as a record of the generator and solver.

![Bridges at the start](picture.png)

Two crossing rings of pucks turn in one board. Six pucks carry tall pegs.
Low pucks slide under the bridges. A peg does not, so it stops its whole ring.

## How to play

1. Put the wide gap in the track on the left. Plug in the bridges and pegs as the challenge sheet shows.
2. Push any peg or puck along its track. The whole ring turns.
3. The two crossing pucks belong to both rings. Use them to pass pegs across.
4. Stand all six pegs around the raised eye in the middle to win.

Leave the pegs and bridges plugged in while you play. Every turn can be undone,
so there are no dead ends.

## One kit, many challenges

The kit is one board, 22 pucks, 6 pegs and 4 bridges. The board has 14 places
for a bridge. A seed picks two to four bridges and a start. Nothing is reprinted.
Every bridge used changes the puzzle, and no start falls to repeating the same two or
four turns over and over, within the 36 turns tested.

One turn is one ring moved any distance. Averages over 30 seeds for each level:

| Level | Shortest solution | Same start without bridges | Reachable positions | Choices per turn | Random play wins | Greedy play wins |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | 6 | 5.4 | 29,051 | 13.6 | 2.6% | 39% |
| 1 | 11 | 6.1 | 31,648 | 10.1 | 2.0% | 38% |
| 2 | 16 | 5.6 | 24,121 | 7.6 | 2.3% | 36% |
| 3 | 22 | 5.3 | 41,874 | 7.7 | 0.8% | 13% |

Random and greedy players alternate rings for up to 300 turns. The greedy one
usually brings as many pegs to the eye as it can. Level 0 is close to the same
puzzle without bridges. The bridges do their work from level 1 up.

## Why the rings fit

Let each ring have radius R and N evenly spaced pucks, with centres D apart.
Both crossings line up when D = 2R cos(k x 180 / N degrees) for a whole number k.
This board uses N = 12 and k = 3, so the tracks cross at right angles.
An eight-sided puck then lies square to both tracks. Twelve round pucks at the
same crossing would leave 0.8 of a step of slack. These leave 0.19.

Three rings in a row also satisfy the rule. Two rings already give 22 turns on
a board that fits a small printer, so only two are built.

## Printing

Print the parts as they lie, without supports. The plate is 193 x 195 mm at
20 mm spacing. Turn the left ring half a place to line up a puck with the wide
gap, drop it in and turn it away. Pass pucks to the right ring at a crossing.

## Why it was dropped

Twelve loose pucks push one another round a ring, so friction adds up from puck to puck.
A flat contact simulation played random moves with perfect parts and friction from 0.2 to 0.4.
It gave up on 95 to 100 percent of ring turns after 12 pushes. Pucks of 9.3 and 8.5 mm
with a 0.45 mm gap still failed on 40 to 91 percent. This is one simulation. No second
method and no print has confirmed it.

The same simulation pushed 18 pucks around the outside of both rings together. The solver
does not know that move, so its solution lengths may be too long. A separately
written model with the solver's own moves agreed with it on 48 generated puzzles.

A new attempt should carry the pucks on a driven ring, so that they never push one another,
and should block the outer loop.

## Checked by computer

Run `node --test classics/bridges/test.js` from the repository root.

- Two separately written solvers agree on the shortest solution.
- Real part shapes follow whole solutions without touching a bridge.
- A full ring turns through both crossings. The closest pucks pass 0.08 mm or more apart.
- With all free play gathered in the worst place, pucks meet on slanted faces that push them aside.
- A bridge stops a peg from either side, even with both leaning.
- Pucks stay in the track at rest. One in a crossing can lift about 3 mm before the lip holds it.
- The board, loose parts and challenge sheet are enough to set up and see the win.

## Only a printed copy can show

- How smoothly twelve pucks push each other round a ring.
- How often a puck must be nudged straight before the other ring turns.
- Whether pegs and bridges stay seated and survive a hard shove.
- Whether the puzzle is fun. Nobody has played it yet.

A puck lined up with the wide gap can be lifted out. This happens only halfway
between two resting places.

## Earlier work

[Hungarian Rings](https://www.jaapsch.net/puzzles/rings.htm) use the same crossing
tracks with coloured balls. William Churchill patented the idea in 1893 and Endre
Pap made the famous version around 1982. [Three-ring versions](https://www.cs.brandeis.edu/~storer/JimPuzzles/ZPAGES/zzzHungarianRingsTriple.html)
exist too. Two short web searches found none where height and bridges block a turn.
