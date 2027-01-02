# Key Bunch

Three jagged keys share one tight ring. Free the gold key.

![Start](start.png) ![Win](win.png)

## How to play

1. Get the gold key off the ring. Its star is your handle.
2. Keys only slide lengthwise. The ring rides up and down with them.
3. A tooth that points up needs the ring high. A tooth that points down needs it low. It cannot be both.
4. To start again, push the gold key back in and mix them. Every slide can be undone, so you never get stuck.

The two steel keys stay on for good. Each ends in one tooth too tall for the ring, one up and one
down, so no other key can come off first. The gold key alone slides straight off. With the steel keys
in the ring, its peaks have to wait until the other two stand where the ring may be high, and that
often means pushing a key back in.

One slide is one key moved one way, any distance.

| Level | Stops, ring heights | Fewest slides |
|---|---|---|
| 0 | 7, 4 | 9 to 13 |
| 1 | 8, 5 | 15 to 19 |
| 2 | 9, 5 | 22 to 26 |
| 3 | 9, 6 | 40 to 48 |

A seed picks one of 31 key sets found by a long search, may swap the steel keys and turn the bunch over,
and then recuts tooth after tooth while the way out stays long enough. The table covers over 120 seeds per level.

## Theorem

Shared height, `research/travel/height_bounds.md`: tracks that must stay at one common height force each other
to step back, and the step-backs multiply. In the plastic the tracks are the edges of the keys and the
common height is the one ring that goes round all three.

## Rule for a second solver

Each key has stops 0 (home) to n-1. At stop s it leaves the ring the heights `lo[s]` to `hi[s]`.
Between two stops the ring touches both, so both must allow its height. At every moment one height
must suit all three keys. The third key is gold. It may go on to n, where it is off, asks for nothing,
and the puzzle is over. A steel key has no stop n, because its last tooth allows no height at all.

## Print and put together

Five parts, no supports. PLA, 0.2 mm layers. Print the star key in gold and the other two in grey. One
colour works too, since only the gold key has a star. Each key is 6 mm thick, with a 2 mm rail on top
of the two steel keys and a groove under the square key and the gold key. The groove side goes down.
The ring is 40 to 48 mm across and 7 mm thick, printed lying down in two halves.

1. Slide the square key onto the rail of the round key, then the gold key onto the square key, bows
   at the same end. Line up the three shoulders.
2. Push the two halves of the ring together round the keys, next to the shoulders. Two flared pegs on one half
   press into slots in the other. They pull apart only sideways, and play never pushes that way.

The gap is 0.35 mm per side. If the keys feel stiff, print with 0.4.

## Checked by computer

- `check.js` says yes on every line for seed 42 at all four levels, with gaps of 0.2, 0.35 and 0.55 mm.
  Legal slides run free. Every blocked move meets at least 1.9 mm of plastic: a key one stop too far at every
  ring height, a steel key past its last tooth, two keys as one, keys lifted, swung, tipped and rolled, the ring one
  step too high or low, and a key left half way. `check.js --many 5` passes for 20 seeds.
- **Only the gold key leaves.** A search of the real outlines on a grid of 1.5 mm and 2 degrees, with the ring
  leaning up to 30 degrees on a loose and worn print, found no way to get a steel key off. A separate program
  tried 16 key sets, four per level. `test.js` repeats it for one set at level 1.
- **A leaning ring.** Loose keys would each find their own height and the lock would be gone. So the
  keys ride in dovetails, the ring is 7 mm deep and one tooth step is 4 mm. The dovetails and the
  sides of the ring fit 0.05 to 0.15 mm closer than the teeth. The same search looked for short cuts,
  with all play used at once. `test.js` repeats it for one set per level. Of 240 generated key sets, 223
  kept every slide at the normal gap. The worst at each level went from 10 slides to 8, 15 to 13, 22 to 21 and
  40 to 36. A loose print (gap 0.55) hurts more: the worst went from 15 to 8 and from 23 to 14. So for a first
  print take seed 42 at level 1, 2 or 3. Those three keep every slide on a loose print, and
  with 0.3 mm worn off every edge. Loose and worn together breaks the lock: 16 to 11, 22 to 2 and 43 to 5.
- **Two keys pushed together** reach no new place. It can save a hand movement.
- A second solver, written from the rule above, agrees on all 43 key sets in `test.js`.
- A careless player who slides at random needs about 100 to 200 slides on level 0, 500 to 2,200 on
  levels 1 and 2, and 1,500 to 2,900 on level 3. From level 1 on, one who mostly pulls outward usually needs more.

## Why there are no clicks

Clicks at the stops were worked out and left out.

- **A spring in the side of the ring.** The ring rides up and down the keys by three to five steps, so the spring would
  have to be the whole side wall. That wall keeps the ring from rolling. With 0.5 mm of spring in it,
  the ring rolls 14 degrees instead of 4, and the search finds short cuts: one set falls from 10 slides to 1,
  another from 22 to 2.
- **A spring in the groove of a key.** It would hang in the air while printing.
- **A spring in the neck of a key**, clicking along the rail below. It only reaches the rail while its
  key is no further out than the one below. The gold key would stop clicking just as it leaves.

## Not checked

Nothing has been printed. Roll of the ring round the keys is counted as extra play, worked out from the
gaps, not searched on its own. Open questions for the first print: the friction of two stacked slides, the
grip of the press pegs, and whether the keys stay put when the bunch is held upright.

## Similar objects

The law is the [mountain climbing problem](https://en.wikipedia.org/wiki/Mountain_climbing_problem). William
Hu's [Simultaneous Maze](https://www.cs.brandeis.edu/~storer/JimPuzzles/ZPAGES/zzzSimultaneousMaze.html)
works three keys at once in a partly hidden maze. One quick search found no set of toothed keys sharing a ring, which proves
little.
