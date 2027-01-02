# Which flips can a half-turned wheel spoil?

Row "Which flips can a half-turned wheel spoil?" in `research/open_questions.md`. Written proofs, no second reading, no Lean.

**Model.** At click k a wheel leaves a set P_j(k) of heights free for bar j. Between k and k+1 only P_j(k)∩P_j(k+1) is free. Bars stand free of each other, and end stops count as blocked heights. A turn moves one wheel any way in one direction, and bars settle at every stop. A flip reverses gravity. A *stretch* is a maximal run of free heights, a *common stretch* one of P_j(k)∩P_j(k+1). An end of a common stretch is *held by k only* if the next height is blocked at k and free at k+1.

## Results

**1. Exact condition (written).** A gap is *safe* if, for every choice of one common stretch per bar, a single one of its two clicks has all of them as full stretches. If all gaps are safe, play with half positions has the same fewest moves between whole-click positions, and the same reachable ones.

*Proof.* Replace each half-turned wheel by that click σ (left in a tie) and keep all heights. While a wheel stays in the gap its bars cannot leave their common stretches, so σ stays fixed. A free height is free at σ. A height that stops a bar in the gap is blocked at σ, since the stretch is full there. So rests, falls and flips agree, with any number of half-turned wheels. Step k→gap is idle if σ=k and is the turn k→k+1 if σ=k+1. Step gap→k+1 is the other case. Backward alike. Each move becomes at most one move. Conversely a whole step passes the gap, where settled bars stay settled. ∎

**2. Turning during a fall (written).** The same holds if bars may lag anywhere on their way down, in both games: two drops at σ compose to one. This compares lag with lag. Lag itself can skip a lone open click.

**3. Toothed bars, notched rims (written).** Safe means: of the sets of closed bars at k and k+1, one contains the other. Count the marble as a bar, open only at its hole. Ignore bars that never meet the wheel.

**4. Flips alone (written).** Every flip equals one from a neighbouring click, the same for all bars, exactly when no two different bars have ends in the direction of the fall held by opposite clicks only. If this holds both ways at all gaps, the same whole positions are reachable, and each flip costs at most one extra turn per half-turned wheel.
*Proof.* As in 1, with σ chosen for the present gravity. Before a flip, turn the q half-turned wheels one by one to the click for the new gravity. A falling bar stays in the common stretch of every wheel not yet turned, because σ holds its end, so no turn is blocked. After the flip it returns through its old height to the right stop. ∎
A shortest play has no two flips in a row, so the ratio is at most about 1+q/2. Reached by a family: 2N−1+q against N+(N−1)(1+q) moves.

**5. Converse (written, computed).** Every unsafe gap has a board where it helps. Confine bars by end stops to the heights below. The new bar c also keeps the wheel at the two clicks.
- *Two bars a, b held the same way by opposite clicks:* give each just its rest and the next height. A new wheel passes its gate only with both at rest and c fallen. Half turn, flip, gate: 3 moves. Whole clicks never pass. A long way round makes it 2N−1, so savings are unbounded.
- *Lower end held by one click, upper by the other (one or two bars):* a new wheel has N gates that need both bars in the common stretch and c alternately low and high. 2N moves against 3N−2. With lag, two more wheels and bars c, f: 4N against 5N−2.

**6. Uneven notch edges (written).** With printed notches bars change one after another inside a gap. Then the condition for notched rims is: **at most one bar changes per gap**. If two change, some angle gives a mixture of neither click. This is the Gray code rule of rotary encoders. Trimming edges cannot repair a gap. For Hourglass, rims obeying it within 12 edits need at most 3 moves.

**Idea.** A chamfered notch pushes the wheel to its open click, so two opposed bars can jam.

## Hourglass (computed, second program agrees with `hourglass_half.py`)

10 of 27 gaps are unsafe, 6 without the marble. In the 11-move play wheel 1 stands between clicks 4 and 5: click 4 alone holds bar 2, click 5 alone bar 3.

| Board | Half stops | Half stops, fast | Any edge order |
|---|---|---|---|
| Printed | 14 | 11 | **10, even slowly** |
| Bar 2 `TT..T.TT..T` | 14 | 14 | 14 |
| Bar 3 `...TTT....T` or `.TTTTT....T` | 14 | 14 | 10 |
| Bar 2 as above, rim 2 `u-uu-uuu-` | 14 | 14 | 14 |

The one added tooth also holds on its side and with partial lag, but leaves bar 3 idle (14 without it). The last board needs all bars: 9, 7, 13. If notch play exceeds a click, 5 moves. Dead ends of repaired boards are unchecked. No board within 5 rim or hole edits obeys rule 3 and needs 14.

## Limits, literature

Random tests agree with 1 and 2 (about 2,000 boards) and 5 (556 gaps). Random boards never showed a gain for 4, so only the family tests its bound. No earlier result on flips found in a short search. Only titles were seen, among them [Optimal Non-Binary Single-Track Gray Code](https://arxiv.org/pdf/2607.13588).

## Files

`half_turn_flips.py` solver, `kind` grades gaps, `witness` builds 5 (no Hourglass part yet). `rnd.py` tests 1, `rnd2.py` tests 4 and the family, `wit.py` tests 5. `gaps.py` lists Hourglass gaps. `hs.h`, `gs.h` C solvers. `t1` check, `t2` edits, `t3` boards under rule 3, `t4`, `t6` table, `t5` traces, `t7` repairs using all bars. `e2.txt`, `r2.txt` two edits. `r3.txt` (three edits) and `n0.txt.gz` (rule 3) were cut short. `n1.txt` is empty.

**Next step.** Lean for 1 and the 3-move board in 5, with clicks and gaps as abstract types.
