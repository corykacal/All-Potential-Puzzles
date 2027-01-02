# Sinkers

**Fill the funnel.** A chunky slab holds round coins of different widths. They share one road along
the top and drop into slots that get narrower in steps. A wide coin stops high, a small one goes
deep. One slot is a funnel with exactly one step for each coin, and a groove runs round it.

![Start](start.png)
![Win](win.png)

## How to play

1. Put the coins where the picture shows them. Playing always gets you there, nothing comes apart.
2. Push one coin at a time: up, along the road, and down a slot. Each stop clicks.
3. A coin stops at the first step that is too narrow for it. Coins never pass or jump.
4. You win when the funnel is full and every coin sits in its own step.

One move is one coin going from where it rests to another place to rest, however far that is. It may
rest on the road over any slot, where it blocks the road for the others.

## Where it comes from

`research/background/human.md` reports that versions of the Tower of Hanoi with the same moves took people up to
16 times longer, depending on how the rule was shown. So here the rule is cut into the plastic: nobody
has to remember that a big coin may not go under a small one, because it does not fit.
`research/puzzles/ferry.md` adds that empty space is the resource. The road is both the way and the only
parking, so each coin left there splits the slab in two.

## The parts

| Part | Size for 4 coins | Prints |
|---|---|---|
| Body | 104 x 156 x 12 mm | face down |
| Back | 100 x 152 x 3.6 mm | as it lies, pips up |
| 4 coins | 28 mm foot, 14 mm tall | foot down |

Three coins make a slab 127 mm long, five coins one of 185 mm. No supports, and one colour is enough.

**Assembly.** Lay the body on its face. Drop in the coins from behind, knob first. Slide the back plate
up from the bottom edge under the 45 degree lip until two posts click into their holes near that edge.
To open it, bend the two tongues with the posts outward and slide the plate back.

**What holds what.** Every coin has the same 28 mm foot, hidden under the face. The face covers it by
about 1.8 mm on each side even beside the widest knob. Under every stop the back plate has a spring
tongue, 22 x 6 x 1.2 mm, with a pip that drops into a dimple under the coin. The body stands 1 mm
behind the plate, so the tongues can bend while the slab lies on a table.

A new seed needs a new body. The back plate and the coins fit every body with as many coins. One body
also has many starts.

## What a seed changes

The place of the funnel, the depth and steps of the other two slots, and the start. The generator
draws layouts, measures every position by exact search, and keeps the start with the most real choices
in which no single coin does most of the work.

| Level | Coins | Fewest moves |
|---|---|---|
| 0 | 3 | 5 to 7 |
| 1 | 4 | 9 to 12 |
| 2 | 4 | 14 to 18 |
| 3 | 5 | 20 to 26 |

## Checked by computer

`node lab/engine/check.js lab/engine/sinkers 42` tests the printed shapes, and `test.js` proves the rule
a second way.

- Two solvers that share no code give the same fewest moves for every position of four puzzles.
- On the example, all 125 legal moves tried run free and all 275 wrong ones hit plastic: pushing too
  deep, off the road, past a parked coin, between two slots, across a wall, out of the front or the back.
  The weakest stop overlaps by 1.8 mm. This also holds with every gap 0.15 mm smaller or 0.2 mm larger.
- Every coin runs down every slot along the middle and along both sides without catching on a step.
- Random play takes about 1,900 moves on the example and 9,700 on a level 3 puzzle. A player who always
  takes the move that seats most coins needs about 185 and 900.

## Not checked

Nothing has been printed. Nobody has played it. Open questions for a first print:

- How hard the click feels. By beam theory a tongue pushes back with about 0.4 to 0.7 N, which should hold
  a coin in any pose and still give way to a finger.
- Whether a coin that is pushed hard onto a step wedges there. The flattest contact is 33 degrees with
  four coins and 28 with five, against a friction angle of about 17 to 27 degrees for this plastic.
- Whether the two posts hold the back plate well enough for rough play.

## Similar objects

Captive versions of the Tower of Hanoi are old. US patent 1109698 (1914) and US patent 5992851 use
slots and cavities to enforce the rule, and Panex limits how deep each piece may go. What differs here
is the uneven stepped slots, the funnel as the goal, and a new layout for every seed.
