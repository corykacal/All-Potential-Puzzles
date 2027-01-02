# Dome

![Start](start.png) ![Win](win.png)

Seven jagged posts stand in a round base. Turn each one in place until their tops make one smooth hill.

## How to play

1. Mix it: twist posts at random for a minute. Anything you reach by turning can be undone by turning.
2. Turn one post at a time. Each click is a sixth of a turn. The centre turns by the dial sunk in its top.
3. A sharp corner swings past a neighbour only where that neighbour shows a scoop. A round corner always passes.
4. You win when the seven tops make one smooth hill. Then try the flower, with every outer post turned half-way round.

You can read the whole rule from above. The catch is the centre: it never changes the picture, yet it opens and
closes its neighbours.

## The theorem

The Crossbar theorem, `research/universal/crossbar.md`: parts can be cut so that any chosen pairs of positions can never
meet. Here a sharp corner against a flat side is the forbidden pair, and the cuts on the posts choose the pairs.
`crossbar_retract.md` says why stopping half-way, or turning two posts at once, opens nothing new.

## Levels

| Level | Turns to win | Turns open at a time | Turns a hasty player takes | Turns that do not look like progress |
| --- | --- | --- | --- | --- |
| 0 | 10 | 9 to 12 of 14 | 38 | 6 to 19 % |
| 1 | 15 | 8 to 11 | 470 | 16 to 28 % |
| 2 | 22 | 7 to 9 | over 5000 | 29 to 39 % |
| 3 | 32 | 5 to 7 | over 5000 | 40 to 49 % |

The hasty player is simulated. It takes a turn that improves the hill nine times in ten, and never turns straight
back. Middle of 32 games. A random player seldom finishes within 5000 turns at any level. Nobody has played it yet.

There are 16 patterns per level. Each can be turned six ways or mirrored, which gives 192 sets of posts, and every
set has many starts. Any picture of a start can be set by playing its solution backwards from the hill.

## Print and build

15 parts, PLA, 0.2 mm layers, no supports, one colour is enough. Use two plates on a 220 mm bed.

- **Plate 1:** the base (143 mm round) with the seven clips lying flat beside it.
- **Plate 2:** the seven posts, standing up. Each is up to 50 mm across and 50 mm tall.

1. Take the centre post. Set it on the middle hub with the dot under it over the dot on the base. Hold it down and
   press a clip in from below until it snaps and its bar is flush.
2. Do the same with posts 1 to 6, one at a time. Put the number under each post over the same number on the base.
   That also turns every post the right way, so the finished hill appears as you build.

Each clip is a wide U. Its bar cannot turn in the base. Its arms reach up through the hub, hook over a ledge inside
the post and press on six flat walls there, so one part holds the post down and clicks it. The clips do not come
out again. To take the puzzle apart, cut their bars from below. A new seed needs seven new posts and seven clips.
The base fits every seed of the same size.

## Checked by computer

- `check.js`, seed 42: every part prints without supports, and the puzzle goes together. Legal turns run free. All
  blocked moves are stopped, also with a neighbour left half-way or turned at the same time, and with gaps of 0.2
  and 0.55 mm. The weakest stop is 1.7 mm, or 1.4 mm with the widest gaps.
- `test.js`: a second solver works from the printed outlines alone and agrees on the fewest turns. Two neighbours
  turned together in any way slip past nothing. Stops still hold by 2 mm with both posts leaning 1 degree apart.
  Each hook overlaps its ledge by more than 1.2 mm. With all corners rounded the same start needs fewer turns, as it must.
- `node lab/engine/dome/test.js --all` does the same for the outlines of all 64 patterns.

## Not checked

Nothing has been printed. The click is an estimate by hand: about 2 N at the finger and 0.7 % strain in the arms
per click, 1.4 % once when the clip goes in. Print one post, one clip and a piece of the base first. Wear, the feel
of the hill, and how long people take are unknown.

## Similar things

- William Keister's [locking discs](https://patents.google.com/patent/US3637215), sold as
  [Spin-Out](https://jaapsch.net/puzzles/spinout.htm), use the same lock in a row, to free a slide.
- [Turnstile](https://www.jaapsch.net/puzzles/turnstil.htm) has overlapping discs that swap pieces.
- Split pins with hooks, printed lying down, are a common way to hold turning parts in printed gear toys.

We found no earlier puzzle with a cluster of posts like this. That is only what a short search turned up.
