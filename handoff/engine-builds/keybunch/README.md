# Key Bunch

**Partial.** Works: all four levels build, print and play by computer, with colours, bows and ring ears in place. Open: full
checks on the final ring, and the shared friction program on the intended grips. Next: run both.

Three jagged keys share one tight ring. Free the gold key.

![Start](start.png) ![Win](win.png)

## How to play

1. Get the gold key off the ring. Its star is your handle.
2. Slide the keys one at a time. They never move the ring. You do: hold it by both ears and lift or lower it
   to let a tooth through.
3. A tooth that points up needs the ring high. A tooth that points down needs it low. It cannot be both.
4. To start again, push the gold key back in and mix them. Every slide can be undone, so you never get stuck.

The other two keys stay on for good. Each ends in one tooth too tall for the ring, one up and one
down, so no other key can come off first. The gold key alone slides straight off. With the other two
in the ring, its peaks have to wait until the other two stand where the ring may be high, and that
often means pushing a key back in.

One slide is one key moved one way, any distance.

| Level | Stops, ring heights | Fewest slides |
|---|---|---|
| 0 | 7, 4 | 9 to 11 |
| 1 | 8, 5 | 15 to 17 |
| 2 | 9, 5 | 22 to 27 |
| 3 | 9, 6 | 40 to 48 |

A seed picks one of 64 ready key sets per level. They come from 31 sets found by a long search, recut tooth
after tooth while the way out stays long enough, tried as loose prints and as worn ones (see below), and then
picked for their wrong turns.
Other numbers of teeth or ring heights are cut on the spot, without that last test.

## Wrong turns

Length alone is a chore, so the sets were picked by what goes wrong on the way. A wrong turn counts as telling when
it pulls a key outward, looks like progress, and the tooth that stops it belongs to the key that should move next.
Numbers are the middle set of 64, along the shortest way.

| Level | Places with a wrong turn | Wrong turns | that are dead ends | that are telling |
|---|---|---|---|---|
| 0 | 8 | 14 | 2 | 9 |
| 1 | 12 | 17 | 4 | 8 |
| 2 | 16.5 | 25 | 3 | 11.5 |
| 3 | 23 | 28 | 10 | 14.5 |

## Theorem

Shared height, `research/travel/height_bounds.md`: tracks that must stay at one common height force each other
to step back, and the step-backs multiply. In the plastic the tracks are the edges of the keys and the
common height is the one ring that goes round all three. The same note says when there is a choice at all. If all
tracks move in step, the ways on from a place number the product of the steps up plus the product of the steps down,
so a fork needs two tracks that turn at the same height. Without one the puzzle is a single corridor.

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

The gap is 0.35 mm per side. If the keys feel stiff, see Friction below.

## Checked by computer

- `check.js` says yes on every line for seed 42: at level 1 with gaps of 0.2, 0.35 and 0.55 mm, and at the
  other three levels with the normal gap.
  Legal slides run free. Every blocked move meets at least 1.9 mm of plastic: a key one stop too far at every
  ring height, another key past its last tooth, two keys as one, keys lifted, swung, tipped and rolled, the ring one
  step too high or low, and a key left half way.
- **Only the gold key leaves.** A search of the real outlines on a grid of 1.5 mm and 2 degrees, with the ring
  leaning up to 30 degrees on a loose and worn print, found no way to get another key off. A separate program
  tried all 256 key sets. `test.js` repeats it for one set at level 1.
- **A leaning ring.** Loose keys would each find their own height and the lock would be gone. So the
  keys ride in dovetails, the ring is 7 mm deep and one tooth step is 4 mm. The dovetails and the
  sides of the ring fit 0.05 to 0.15 mm closer than the teeth. The same search looked for short cuts,
  with all play used at once. Out of 1,476 key sets that had passed before, the 626 with the best wrong turns were tried
  again with the present teeth. At level 3 some of the chosen sets are close relatives. The 256 in the table all keep every slide on a loose print (gap 0.55), and also with
  0.3 mm worn off every edge. `test.js` repeats that for three sets per level. In 8 of them even loose and worn at
  once changes nothing, and seed 42 is one of these at every level. In the others both at once open short cuts. The
  weakest go from 15 to 4 slides at level 1, 23 to 1 at level 2 and 41 to 7 at level 3. So for a first print take
  seed 42.
- **Two keys pushed together** reach no new place. It can save a few hand movements.
- A second solver, written from the rule above, agrees on all 289 key sets in `test.js`. They include
  every set that the four levels can give.

## Friction

Dry PLA on PLA is about 0.5, and 0.6 at worst. Above its critical friction a move jams however hard you push.

| Move | Critical friction |
|---|---|
| Ring pushed on one side of its rim | 0.15 to 0.18, it jams |
| Ring held by both ears | no limit |
| Clover key pushed at its far lobe | 0.55 |
| Clover key pushed at the middle of the clover | 1.00 |
| Square key pushed at its far edge | 0.84 |
| Gold key held by one tip of the star, just as it leaves | 0.83 |
| Key moved against a ring held up to 1.3 mm off | 0.61 |

- **The ring is the weak spot.** It is 7 mm deep and 40 to 48 mm across, so a push on one side tips it and it bites like
  a collar on a rod. To stop that it would have to be 24 to 29 mm deep, and a tooth is only 9 mm long. So it has two ears
  opposite each other. Use both, which pushes through the middle.
- **A sliding key does not lift the ring.** The flanks of the teeth are upright, since they are the stops. Your fingers
  lift it. Only the last 1.3 mm of a tooth slopes, at 27 degrees from the sliding way, and leads in a ring that is a
  little off.
- **Push a key at its bow, near the rail line.** The rails reach back under the bows, so at least 52 mm of a
  key is guided at the worst place, and 43 mm as the gold key leaves. The sums count the upright sides of
  the rail, which touch first while the keys lie flat on each other. Do not squeeze the bunch.
- **Long flat faces drag when they warp.** The keys touch only on two narrow runners beside the rail. The rest of each
  face lies 0.4 mm lower.
- After printing, scrape off the first-layer lip and run each key back and forth twenty times. Wax helps but is not
  needed. If that is not enough, print with a gap of up to 0.55. The lock holds there.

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
gaps, not searched on its own. The friction values are worked out, not
measured. Open questions for the first print: how two stacked slides feel, the grip of the press pegs, and whether the keys stay put when the bunch is held upright.

## Similar objects

The law is the [mountain climbing problem](https://en.wikipedia.org/wiki/Mountain_climbing_problem). William
Hu's [Simultaneous Maze](https://www.cs.brandeis.edu/~storer/JimPuzzles/ZPAGES/zzzSimultaneousMaze.html)
works three keys at once in a partly hidden maze. One quick search found no set of toothed keys sharing a ring, which proves
little.
