# Bitten discs: independent check and whole boards

**Question.** Can overlapping discs with round bites gain a move between clicks, above all on boards where every pair
alone is harmless? What can such boards play? This adds to
[bitten_discs.md](../../research/universal/bitten_discs.md).

Units: disc radius 1, axle distance k, bite radius 1+e, click s. f, m, r, g(a) as in that note. T = min of a+g(a).

## Second route to the free set (computed)
A pose is free exactly when the bite circles cover the lens of overlap. Let E be the largest distance from a lens point
to its nearest bite centre, minus 1. E does not depend on e, and free means E <= e. The maximum is at a lens tip, an arc
point farthest from a centre, a bisector on the lens edge, or a point equidistant from three centres. Any number of
bites is allowed. Floating point only; it agreed with a point grid on 12 random poses.

**An even ring turns through a click exactly when e >= e\* = max over x of E(x, s-x).** Sufficient: written, neighbours
turn oppositely. Necessary: needs that g falls, seen only on samples. Values of e\*:

| clicks | k=1.2 | 1.42 | 1.5 | 1.6 | 1.8125 | 1.9 |
|---|---|---|---|---|---|---|
| 6 | .0044 | .0256 | .0396 | .0632 | .1393 | .1820 |
| 8 | 0 | 0 | .0018 | .0098 | .0570 | .0913 |
| 10 | 0 | 0 | 0 | 0 | .0206 | .0473 |
| 12 | 0 | 0 | 0 | 0 | .0050 | .0239 |

Six clicks and 28 mm discs: the ring opens at 3.9 mm for k=1.8125, but at 0.72 mm for k=1.42. Deep overlap is the
danger. **Without clearance the ring opens once s <= f**, cos f = k/2 (computed). Example by this criterion, board not
simulated: four discs in a square, k=1.5, twelve clicks (30 < 41.4 degrees).

**T is below m+r** (computed): 38.3 against 38.5 degrees in Elbow Room, 61.4 against 64.9 at k=1.42, e=.03, and 72.3
against 84.1 at k=1.2, e=.03.

**Loose axles** (written). If each axle shifts by at most w, a free pose stays free for centred discs where disc 2 has
radius 1-2w and its bites 1+e+2w. Proof: disc 2 shifted by v contains the disc of radius 1-|v| less bites grown by |v|.

## Sketches
- **Sharper limit (idea).** With one bite near each lens and g falling, a free pose has one offset at most a0 or the other
  at most g(a0). Use these for r and m in `whole_clicks`. Then s > T and 2a0 < s would suffice, so T would be exact.
  Gaps: several bites of one disc near a lens, and that g falls.
- **Bites on neighbouring clicks (open).** For s > m+r but m >= s/2 nothing is settled. Disc 1 can carry the horn
  between two bites past while disc 2 is 13 degrees off its bite (k=1.8125, e=.0286, s=38.3), or 34 (k=1.42, s=61).
  No failing board was built.
- **One bite a disc is trivial (written).** Assume no slots or stops, each click shows at most one neighbour, and each
  disc can show every neighbour. Each touching pair needs its own disc. More pairs than discs in a connected board: no
  legal position. Equally many: each disc alone guards a pair, so nothing turns. On a tree one disc is spare. All its
  neighbours show it a bite, so it turns freely, and turned to a neighbour it makes that one spare. So the spare walks
  along the tree, all legal positions are reachable, and n turns suffice for n discs.
- **Discs showing all neighbours at one click, none at others (written).** Legal positions are vertex covers of any size.
  Turn first the discs that must open, then the rest. The number of turns is the number of discs that differ. Easy too.
- **Pair rules (written).** A pair forbids one block only: click of i in A and click of j in B.
- **Hardness without slots (open).** The known proof uses slots in its OR disc. Relay and AND discs need none, because all
  three edges point in when an AND vertex changes. No search for a slot-free OR board was made.

## Not done
No failing multi-disc board beyond the ring, no search for long solutions, no interval arithmetic, no Lean. Web searches
gave titles only. Unread, perhaps relevant:
[FUN 2026, paper 22](https://drops.dagstuhl.de/storage/00lipics/lipics-vol366-fun2026/LIPIcs.FUN.2026.22/LIPIcs.FUN.2026.22.pdf),
[Reachability of Independent Sets and Vertex Covers](https://arxiv.org/html/2510.24226v1).

## Files (output was printed, not saved)
- `e1.py`: E, grid check, table of e\* and of the clearance at which a slot opens.
- `law.py`: g, and T against m+r.
- `horn.py`: how far off disc 2 may be while a horn passes. Coarse. Ignore values of a few degrees or of 1.2 clicks.

## Best next step
Search small slot-free boards for an OR vertex. If one exists, boards like Elbow Room are hard in general too.
