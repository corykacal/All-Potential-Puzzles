# Key Bunch

Three jagged keys share one tight ring. Take one off.

![Start](start.png) ![Win](win.png)

## How to play

1. Pull any one key off the ring. The bows are your handles.
2. Keys only slide lengthwise. The ring rides up and down with them.
3. A tooth that points up needs the ring high. A tooth that points down needs it low. It cannot be both.
4. To start again, push the key back in and mix them. Every slide can be undone, so you never get stuck.

One slide is one key moved one way, any distance. Each key alone comes straight off. Together, one
key's peak has to wait until the other two stand where the ring may be high, and that often means
pushing a key back in.

| Level | Stops, ring heights | Fewest slides |
|---|---|---|
| 0 | 7, 4 | 9 to 10 |
| 1 | 8, 5 | 14 or 15 |
| 2 | 9, 5 | about 19 |
| 3 | 9, 6 | about 36 |

## Theorem

Shared height, `research/travel/height_bounds.md`: tracks that must stay at one common height force each other
to step back, and the step-backs multiply. In the plastic the tracks are the edges of the keys and the
common height is the one ring that goes round all three.

## Rule for a second solver

Each key has stops 0 (home) to n-1, and n is off. At stop s it leaves the ring the heights `lo[s]` to
`hi[s]`. Between two stops the ring touches both, so both must allow its height. At every moment one
height must suit all three keys. A key at stop n asks for nothing, and the puzzle is over.

## Print and put together

Five parts, no supports, one colour is enough. PLA, 0.2 mm layers. Each key is 6 mm thick, with a 2 mm
rail on top of the first two and a groove under the last two. The groove side goes down. The ring is
44 to 48 mm across and 7 mm thick, printed lying down in two halves.

1. Slide the square key onto the rail of the round key, then the clover key onto the square key, bows
   at the same end. Line up the three shoulders.
2. Push the two halves of the ring together round the keys, next to the shoulders. Two flared pegs on one half
   press into slots in the other. They pull apart only sideways, and play never pushes that way.

The shoulders hold the ring at one end, the teeth at the other. The gap is 0.35 mm per side. If the
keys feel stiff, print with 0.4.

## Checked by computer

- Every legal slide runs free and every blocked one meets plastic. That list has each key one stop too
  far at every ring height, two keys as one, keys lifted, swung, tipped and rolled, and a key left half way.
- A second solver agrees on every key set tried.
- **A leaning ring.** Loose keys would each find their own height and the lock would be gone. So the
  keys ride in dovetails, the ring is 7 mm deep and one tooth step is 4 mm. The dovetails and the
  sides of the ring fit 0.05 to 0.15 mm closer than the teeth. A search of the real outlines let the
  ring lean 30 degrees and roll as far as it goes, with all play used at once. Over 16 key sets the
  way out kept at least 18 of 19 slides on levels 0 to 2, and 34 of 36 on level 3. With a loose print
  (gap 0.55) the worst set kept four fifths.
- **Two keys pushed together** open no short cut. It saves a hand movement, never a step.
- A careless player who slides at random needs about 100 to 1,000 slides on levels 0 to 2 and 1,500 to
  3,500 on level 3. One who mostly pulls outward does no better.

## Not checked

Nothing has been printed. Roll of the ring round the keys is counted as extra play, worked out from the
gaps, not searched on its own. Friction of two stacked slides, the grip of the press pegs, and how the keys stay put when the
bunch is held upright are open. The keys have no clicks.

## Similar objects

The law is the [mountain climbing problem](https://en.wikipedia.org/wiki/Mountain_climbing_problem). William
Hu's [Simultaneous Maze](https://www.cs.brandeis.edu/~storer/JimPuzzles/ZPAGES/zzzSimultaneousMaze.html)
works three keys at once in a partly hidden maze. One quick search found no set of toothed keys sharing a ring, which proves
little.
