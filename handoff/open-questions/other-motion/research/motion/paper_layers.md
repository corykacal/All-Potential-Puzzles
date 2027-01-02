# Folded layers are a list of rules about at most three pairs

Status: the statements under "The theorem" are accepted by Lean for lists of layers. They say which folded states exist and nothing about the motion between them. Read a second time, with repairs listed at the end. The place of this note among string, wire, hinges and paper is in [soft_parts.md](soft_parts.md).

Lay a folded paper flat and ask which layer is below which. Each pair of overlapping faces is one piece with two places. The possible foldings are exactly the settings that obey short rules. In the other direction, layers can enforce every rule that stays true when the paper is turned over, and every rule at all if one pair is held. This second half is proved for lists of layers, and no sheet was drawn for it.

## The theorem

All statements in this list are accepted by Lean in [PaperLayers.lean](../../proofs/PaperLayers.lean). The crease pattern is fixed and only the order of the layers is open.

- **Short rules** (`folded_iff`). A choice of who is below is a flat folded state exactly when it obeys a list of rules about at most three pairs each. No hidden pieces are needed.
- **Three are needed** (`two_not_enough`). Three loose squares in a stack can't be described by rules on two pairs, also with hidden pieces.
- **Which rules layers can enforce** (`shown_iff`). Some finite arrangement of folded sheets enforces a rule on n pairs exactly when the rule stays true after all pairs are turned.
- **Every rule with one pair held** (`held_shows`). If the order of one more pair is fixed, as by a table under the paper, every rule is possible.
- **Single changes** (`alone_iff`). Says exactly when two faces can change places while all other orders stay.
- **Strips** (`end_squares`, `every_direction`). Fold a strip of equal squares into one stack, with at least two creases. Only the first two squares, the last two, or the two ends of a strip with an even number of creases can change places alone. Every choice of fold directions is possible.
- **Bands** (`band_frozen`). In a closed band of four or more squares, folded into one stack, no two squares can change places alone. The number of squares is then even.

## What was known

The rules at folds are due to Justin. The form for faces is from [Akitaya, Demaine and Ku](https://erikdemaine.org/papers/FlatFolder_OSME2024/paper.pdf), where one rule is an equation about four pairs. Bern and Hayes (1996) showed that folds can build hard rules.

## What is not covered

A place is only a name. The proof of `shown_iff` uses several sheets and does not show that the places fit side by side in the plane. Thickness, stiffness and the motion between two folded states are not modelled.

## For a designer

Folded paper holds many short rules at once and has no loose parts. To try: a folded strip whose ends are held by a sliding plate, so that the plate decides which folds are possible.

## Partial work

These statements are drafts in `proofs/unfinished/PaperStripsBend.lean` and `proofs/unfinished/PaperStripsCount.lean`. Lean has not accepted them.

- A strip with two long ends folds exactly when the numbers of mountains and valleys are as equal as they can be (`balanced`). The program `lab/soft_parts.py` found this to be true for up to seven creases.
- This rule can't be said with rules on at most half of the creases and no hidden pieces (`few_say_nothing`).
- Folding plays like a finite mechanism (`folding_small`).

Next step: repair the arithmetic about bends and heights in `bend_eq`, near the middle of the first file, then check the second file.

## Open

- Does one uncut sheet enforce every rule that stays true after turning? First step: draw the crossing of two rules for three pairs on one sheet.

## Second reading

Every definition and main statement was compared with this note, and the file was run again. It has no gaps and uses only the three usual axioms. The program `lab/soft_parts.py` listed all flat foldings of strips with up to six creases and of bands with four and six squares. It gave the same pairs that can change places alone, and every choice of fold directions.

| Claim | Verdict |
| --- | --- |
| `folded_iff` | Right. The equation about four pairs is split into rules on three pairs, and both forms agree. |
| `two_not_enough` | Right. The example is three loose squares and no fold. |
| `shown_iff`, `held_shows` | Right for lists of layers. "A designer can build almost every rule" was overstated, since places need not fit in the plane and several sheets are used. |
| `alone_iff`, `end_squares`, `every_direction`, `band_frozen` | Right. "Change places alone" compares two folded states. To get from one to the other the paper has to be opened. |

Checked in the source: the conditions of Akitaya, Demaine and Ku on three and four faces.
