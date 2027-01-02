Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.

# Design for proofs/PunchedCard.lean (whole cells, a push is two cells long)

The written result is research/universal/punched_card.md (index entry punched_card). Its second reading found nothing wrong as long as the
bar stays level. This is a version in unit cubes that `pc/check.py` confirmed on 662 random small trays (every placement of every part,
every group step, one-piece checks). x runs along the tray, y across it (sliders move in y), z is up.

Import UniversalBox and use its definitions: Cells, Place, Face, Path (trans, symm, finish, alongX, alongY, alongZ), OnePiece, one_piece,
Fits, Apart, Legal, Slide (any group of parts moves together by one cell along one axis), Walls, Layer. Do not copy them.
Compile: olean files of UniversalBox and GridMotion are in scratchpad/ub, so
  LEAN_PATH="$(cygpath -w "$SCRATCH/ub")" <home>/lean-4.12.0/bin/lean.exe proofs/PunchedCard.lean

## Data
n sliders, slider i has places 0 .. m i - 1 (1 <= m i <= M, get M from a small lemma `exists M, forall i, m i <= M`).
structure Rule (n) where who : Fin n; low : Nat; ok : Fin n -> Nat -> Prop       needs low + 1 < m who
Rule.joins e x y : every i other than who has y i = x i and ok i (x i), and {x who, y who} = {low, low + 1}.
rules : List (Rule n), E = its length, dock j at x = 3 j. on : Fin E -> Prop says which rules have a hole.
row i = 4 M i + 2 M.  For i < j use the fact row i + 4 M <= row j (omega cannot multiply, pass products as facts).
Pocket e i d : if i = e.who then 2 low <= d <= 2 low + 2 else exists k, d = 2 k and ok i k.

## Cells (all at the home place 0)
Slider i, with d = row i - y and -1 <= d <= 2 m i - 1:
  z = 0: -1 - i <= x <= 3E + 1 + n - i, without the pockets (x = 3j or 3j + 1 with Pocket e_j i d)
  z = 1: 0 <= x <= 3E + 1 and d odd, without the crossing (x = 3j, i = who of j, d = 2 low + 1)
  (the cell at 3j + 1 over the long pocket is the ledge that the toe cannot pass when it is raised)
Bar: beam z = 2, x = 0, -1 <= y <= 4 M n.  For every slider a neck (0, row i, 1) and a toe (0, row i, 0), (1, row i, 0).
  One foot (0, -1, 0), (0, -1, 1).
Card: z = 0, -1 - n <= x <= 3E + 2 + n, row y = -2 full, row y = -1 without the holes x = 3j for j switched on.
Room: z = 0: the slot of slider i (x as its lower layer, |y - row i| <= 2 m i - 1) and the slot of the card (its x range, y = -2, -1);
  z = 1, 2, 3: 0 <= x <= 3E + 1 and -1 <= y <= 4 M n.
Walls = Walls N room for a big N (for example 4 M n + 3E + 2n + 8).

## Facts to prove
1. Every legal arrangement: slider i is at (0, o_i, 0) with 0 <= o_i <= 2 m i - 2 (upper layer pins x, tongue pins the slot: slider i has the
   x range of slot i only), the card is at 0 (it is longer than every other slot), the bar is at (X, 0, h) with h = 0 or 1, 0 <= X.
   h = 1 (raised): every o_i is even. h = 0 (sunk): X = 3j with j switched on and Pocket e_j i (o_i) for every i.
   And these arrangements are legal (raised needs X + 1 <= 3E + 1 when n > 0).
2. read a i = (o_i / 2) as a natural number, so it is less than m i. One step (Slide between legal arrangements) keeps the reading or changes it
   by one rule that is switched on. Steps along x and z move only the bar. A step along y can only move slider `who` while the bar is sunk.
3. Every legal arrangement goes by steps that keep the reading to its home: bar raised at X = 0, all o_i = 2 (read i). If the moved slider is half
   way (o = 2 low + 1, read = low) slide it back first, then raise, then travel.
4. A switched-on rule from x to y: travel to 3j, sink, slide two cells (the reading changes once), raise, travel back.
5. Sliders, bar, card and walls are one piece each. Slider: a lower cell goes along x to the full column 3j + 2, then along y to the outer row
   d = -1, then along x. An upper cell goes down, the ledge first goes one cell to +x. Walls: a cell with z <= 0 goes down to z = -1, a cell
   with z >= 1 goes up to z = 4, both slabs are full and the column at (N, N) joins them.
6. Taking it apart: the walls are two pieces, the base (z <= 0) and the cover (z >= 1), each in one piece. From the home arrangement the cover
   lifts straight up, then the bar, then the card, then the sliders, each past everything still in place. Use the notions Clear and Steps of
   UniversalBox (kit, Spread) or a small version of them: single pieces, one cell at a time, until all pieces are as far apart as you like.

## Statement (a play counts a step when the reading changes)
inductive Play {P V} (room) (shape : P -> Cells) (read : (P -> Place) -> V) (a) : Nat -> (P -> Place) -> Prop
  stay (Legal a), hidden (Slide, Legal, same reading), visible (Slide, Legal, other reading, count + 1)
inductive Route {V} (joins : V -> V -> Prop) (x) : Nat -> V -> Prop     stay, move
theorem punched_card : for all n, m (every m i > 0) and rules (low + 1 < m who) there are N, room, sliders, bar with: room strictly inside N,
  walls, base, cover, every slider and the bar in one piece, and for every `on` there is a card in one piece such that
  (a) every legal arrangement reads a position below m, and every position below m is read by some legal arrangement,
  (b) for legal a, b and every k: Play a k b <-> Route (fun x y => exists j, on j and (rules.get j).joins x y) (read a) k (read b),
  (c) the closed box comes apart piece by piece as in 6.
Corollary every_single_step: for n and m there is ONE tray (same sliders, same bar) such that for every symmetric relation T between positions
  below m that differ in one slider by one place, some card gives Play a k b <-> Route T (read a) k (read b). Rules: every slider, every low and
  every position of the other sliders (ok i k := k = x i).  Needs a list of all positions below m (induction on n).
Corollary for two-place pieces: for every set R of positions of n switches, the card for "flip one switch inside R" gives the puzzle R when the play
  starts in R. Unlike universal_box, positions outside R can be set up by hand, but no play leads from R to them.
State plainly in the header and in the index limits: parts slide and never turn, so the bar stays level. If one end of the bar can drop alone,
  the theorem does not apply. A push is two cells. That is why this does not contradict OneKey.lean, where every push is one cell.
