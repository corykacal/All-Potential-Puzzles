# Key Bunch

Three jagged keys share one tight ring. Free the gold key.

![Start](start.png) ![Win](win.png)

## How to play

1. Get the gold key off the ring. Its star is your handle.
2. Keys only slide lengthwise. The ring rides up and down with them.
3. A tooth that points up needs the ring high. A tooth that points down needs it low. It cannot be both.
4. To start again, push the gold key back in and mix them. Every slide can be undone, so you never get stuck.

The other two keys stay on for good. Each ends in one tooth too tall for the ring, one up and one
down, so no other key can come off first. The gold key alone slides straight off. With the other two
in the ring, its peaks have to wait until the other two stand where the ring may be high, and that
often means pushing a key back in.

One slide is one key moved one way, any distance.

| Level | Stops, ring heights | Fewest slides |
|---|---|---|
| 0 | 7, 4 | 9 to 13 |
| 1 | 8, 5 | 15 to 18 |
| 2 | 9, 5 | 22 to 28 |
| 3 | 9, 6 | 40 to 48 |

A seed picks one of 64 ready key sets per level. They come from 31 sets found by a long search, recut tooth
after tooth while the way out stays long enough, and then tried as loose prints and as worn ones (see below).
Other numbers of teeth or ring heights are cut on the spot, without that last test.

## Theorem

Shared height, `research/travel/height_bounds.md`: tracks that must stay at one common height force each other
to step back, and the step-backs multiply. In the plastic the tracks are the edges of the keys and the
common height is the one ring that goes round all three.

## Rule for a second solver

Each key has stops 0 (home) to n-1. At stop s it leaves the ring the heights `lo[s]` to `hi[s]`.
Between two stops the ring touches both, so both must allow its height. At every moment one height
must suit all three keys. The third key is gold. It may go on to n, where it is off, asks for nothing,
and the puzzle is over. The other two have no stop n, because their last tooth allows no height at all.

## Print and put together

Five parts, no supports. PLA, 0.2 mm layers. Print the star in gold, the clover in red, the square in
blue and the ring in pale grey. Matte red and blue keep the gold on top. One colour works too, since the bows are
a star, a clover and a square. Each key is 6 mm thick, with a 2 mm rail on top
of the clover and square keys and a groove under the square and gold keys. The groove side goes down.
The ring is 40 to 48 mm across and 7 mm thick, printed lying down in two halves.

1. Slide the square key onto the rail of the clover key, then the gold key onto the square key, bows
   at the same end. Line up the three shoulders.
2. Push the two halves of the ring together round the keys, next to the shoulders. Two flared pegs on one half
   press into slots in the other. They have 0.15 mm of air all round and three thin ribs each, which crush by
   0.1 mm and hold. They pull apart only sideways, and play never pushes that way.

The gap is 0.35 mm per side. If the keys feel stiff, print with 0.4.

## Checked by computer

- `check.js` says yes on every line for seed 42: at level 1 with gaps of 0.2, 0.35 and 0.55 mm, and at the
  other three levels with the normal gap.
  Legal slides run free. Every blocked move meets at least 1.9 mm of plastic: a key one stop too far at every
  ring height, another key past its last tooth, two keys as one, keys lifted, swung, tipped and rolled, the ring one
  step too high or low, and a key left half way. `check.js --many 5` passes for 20 seeds.
- **Only the gold key leaves.** A search of the real outlines on a grid of 1.5 mm and 2 degrees, with the ring
  leaning up to 30 degrees on a loose and worn print, found no way to get another key off. A separate program
  tried all 256 key sets. `test.js` repeats it for one set at level 1.
- **A leaning ring.** Loose keys would each find their own height and the lock would be gone. So the
  keys ride in dovetails, the ring is 7 mm deep and one tooth step is 4 mm. The dovetails and the
  sides of the ring fit 0.05 to 0.15 mm closer than the teeth. The same search looked for short cuts,
  with all play used at once. About 2,200 key sets were tried. The 256 in the table all keep every slide on a
  loose print (gap 0.55), and also with 0.3 mm worn off every edge. `test.js` repeats that for three sets per
  level. In 12 of them even loose and worn at once changes nothing, and seed 42 is one of these at every level.
  In the others both at once open short cuts. The weakest go from 18 to 12 slides at level 1, 23 to 10 at level 2
  and 40 to 18 at level 3. So for a first print take seed 42.
- **Two keys pushed together** reach no new place. It can save a few hand movements.
- A second solver, written from the rule above, agrees on all 289 key sets in `test.js`. They include
  every set that the four levels can give.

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
