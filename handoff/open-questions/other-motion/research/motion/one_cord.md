# One cord counts many parts at once, and a channel of wedges does the same

Status: statements 1 to 4, 6 and 7 are accepted by Lean, statement 5 is a written proof. Read a second time, with repairs listed at the end. The place of this note among string, wire, hinges and paper is in [soft_parts.md](soft_parts.md).

**Here a cord is only a limit on length. Such a cord makes no puzzle that solid parts cannot make. A row of wedges in a channel does the same, move for move. But if the plates have only two places and no side play, hidden solid parts need many places for what one cord does. For "at most k of n plates are in" a single hidden part needs exactly as many places as there are ways to choose k of n things. A cord that remembers on which side of a post it runs is a different thing, see [winding_string.md](winding_string.md).**

The Lean proofs are in [OneCord.lean](../../proofs/OneCord.lean). They use the language of [Motion.lean](../../proofs/Motion.lean).

## The model

There are n parts. While part i is in place p, the cord around it uses up the length w(i, p), a whole number. A cord of length L allows a setting when the used lengths add up to at most L. A plate that is laced w times uses w units when it is in and none when it is out. A plate mounted the other way round uses them when it is out. So one cord can also express "x + y is at most z + L", with the plate z mounted the other way round. With two-place plates one cord is exactly one linear inequality (a threshold rule).

A move changes the place of one part. Slack cords have no say. The used lengths simply add up. This fits a cord that runs through a fixed guide on each side of every part. If the cord runs straight from one moving part to the next one, its length depends on both places, and the model does not cover it.

## The theorems

**1. Cords add nothing (Lean, `wedges_are`, `cords_alike`).** Take any number of cords around n parts with any places. Replace each cord by a channel of the same length. In the channel each part has a wedge. It is w(i, p) wide while the part is in place p, and it can shift along the channel. Wedges stand in a row, and each touches only its neighbors or an end. This box shows exactly the settings that the cords allow. Plays with k visible moves join exactly the settings that k moves join with the cords.

For a single cord the wedge can be the tip of the part itself. Then nothing is hidden, and the price is side play of the parts. With several channels each tip has to shift by itself.

**2. Hidden solids pay for every largest setting (Lean, `solids_need`).** Now plates have two places and no side play, and the contacts are between two parts at a time. Take a rule that pulling a plate out never breaks and under which any two plates may be in together. If m hidden parts with q places each enforce it, then $q^m$ is at least the number of largest legal settings, those to which no plate can be added.

**3. One hidden solid, exactly (Lean, `one_solid`).** One hidden part with q places is enough exactly when q is at least that number.

**4. Counting (Lean, `count_need`, `count_one`).** For $2\le k\le n$ and the rule "at most k of n are in":

$$q^m\ \ge\ \binom nk ,\qquad\text{and for } m=1 \text{ this is also enough.}$$

One cord, laced once around each plate with slack for k of them, is the same rule. So it replaces at least $\log\binom nk/\log q$ hidden solids with q places each. This is a bound on places. It does not say that one cord beats one solid part, since by statement 3 one loose part with enough places is enough. For three of ten plates that part needs 120 places.

**5. Counters in groups (written).** With places $q=(k+1)2^g$ it takes at most $\lceil n/g\rceil$ hidden parts. *Proof.* Cut the plates into groups of g. The hidden part of a group stands at a pair (c, S), where S is a set of plates of the group and $c+|S|\le k$. A plate may be in only if it is in S. Neighbors with (c, S) and (c', S') need $c+|S|\le c'$. Then at most k plates are in. For a move of plate i, first shrink every S to the plates that are in, from left to right, and lower every c as far as it goes. Then raise the counts right of the group of i as far as they go, from right to left. If the new setting is legal, there is now room for one more in this group. Only hidden parts moved so far, and then i can move. $\square$

For $n=2k$ and $2^g\ge k+1$ we have $\log_2 q\le 2g$. Theorem 4 asks for at least $(n-\log_2(n+1))/2g$ parts, and $\lceil n/g\rceil$ are enough. So up to a factor of about two, the number of hidden solids that replace one cord is n divided by $\log q$.

**6. Which rules cords make (Lean, `cords_iff_closed`).** If plates that are out leave the cords alone, cords make exactly the rules that allow some setting and that pulling out never breaks.

**7. The fewest cords (Lean, `fewest_cords`, known).** Some pairs of plates may not be in together, and no three plates are forbidden pairwise. The fewest cords are then the fewest plates that meet all forbidden pairs. So k separate pairs need exactly k cords (Lean, `pairs_cords`). A ring of n plates, n at least 4, in which neighbors exclude each other needs n/2 cords, rounded up (written, by counting the plates that meet all neighbors). Weights and lacing from the other side do not help.

## Why it works

*Channel.* Wedges that fit side by side have total width at most the length of the channel. In the other direction, push the wedges before part i to the left end and those after it to the right end. All free room is then at part i, and it is enough for every setting that the cord allows.

*Places.* Suppose the hidden parts stand still and two settings x and y both fit. Then every mixture fits, because contacts are between two parts only. The mixture "in if it is in under x or y" has more plates in than x. If x and y are largest settings, it is illegal. So different largest settings need different places of the hidden parts.

*Cords.* Take two forbidden settings, and swap the places of some parts between them. The used lengths keep their sum. If both new settings are legal, one cord cannot forbid both old ones (`Cord.trade`).

## A row of plain blocks counts only to one

It is tempting to put plain blocks with a total gap of k units into a channel and to let plates push between them at fixed spots. For k = 1 this works. For k at least 2 it fails. Say that the tip of plate i fills the unit from $p_i$ to $p_i+1$, measured against the block on its left when that block is pushed to the left end. Two plates $i<j$ can be in together only if $p_i+1\le p_j$. If all pairs are allowed, the tips increase by at least one each time, and the blocks between them fit for all plates at once. The blocks can only refuse one plate for good, never a third plate because two others are in. So the tips need side play, as in theorem 1.

## What was known

- V. Chvatal and P. L. Hammer, [Aggregation of inequalities in integer programming](https://ftpmirror1.infania.net/sites/bitsavers/pdf/stanford/Stanford_CS_TR_Collection_2025-12-12/OCR/CS-TR-75-518-ocr.pdf) (report 1975, printed 1977). Theorem 3 is statement 7 above for inequalities. For every graph the number is at most that of the vertices minus the largest set without an edge. Finding it is NP-hard (Corollary 3B). Their statements were read in a summary of the report.
- Deciding whether two inequalities are enough is easy (Raschle and Simon 1995), and for three it is NP-complete (Yannakakis 1982). Both are quoted in [The lexicographic method for the threshold cover problem](https://arxiv.org/abs/1912.05819).
- R. Dechter, [On the expressiveness of networks with hidden variables](https://cdn.aaai.org/AAAI/1990/AAAI90-084.pdf) (1990). One hidden variable with one value for each solution is enough, and "exactly one of n" needs n values.
- F. Westwinkel, [Flexible anti-tipping mechanism](https://patents.google.com/patent/US5062678) (1991), a band through a filing cabinet whose slack is enough for one drawer.

A short search found no earlier source for statements 1 to 5.

## What is not covered

Cords are thin, do not stretch, do not rub and never catch. A real cord rubs at every bend, and the pull that is needed grows fast with the number of bends. So with many parts the slack may not reach the far end. The length used on the way between two places is not treated, and neither is the width of a wedge on the way. With two places this matters only if more is needed halfway than at both ends. Contacts are given as pairs of places, not as shapes. A hidden part may go between any two of its places that fit the plates. Statement 2 holds for every way in which hidden parts move. It says nothing about rules that already forbid pairs, where direct contacts between plates help.

## For a designer

The building block is a cord that counts: "no more than three of these ten", with one part and no mechanism to see. Lacing a plate twice makes it count double. One combination to try: run one cord around the plates and around a hidden drum with a few stops. Each stop takes up another length, so the drum changes how many plates fit, and some plates have to come out before the drum can turn.

## Open

- How many hidden parts with q places does "at most k of n" need when q is small, such as 3 or k + 1? First step: compute n = 4, k = 2, q = 3 and compare with [two hidden bars for every three switches](../bars/hidden_two_thirds.md), which settles "not all in" for parts on straight tracks.
- Can solids with two-place plates and hidden parts on straight tracks reach the bound for one cord up to a constant? First step: put the pairs (c, S) of statement 5 on a line for g = 1 and test which moves are lost.

## Second reading

Every definition and main statement was compared with this note, and the file was run again. It has no gaps and uses only the three usual axioms.

| Claim | Verdict |
| --- | --- |
| 1 `wedges_are`, `cords_alike` | Right. The statement is about a box given by a table of places, and the hypotheses are met by every list of cords. |
| 2, 3, 4 `solids_need`, `one_solid`, `count_need`, `count_one` | Right. They bound places. The old title and "saves hidden solids" sounded like a bound for solids with any number of places, and that is false. |
| 5 groups | Right. Each step of the proof was checked. |
| 6, 7 `cords_iff_closed`, `fewest_cords`, `pairs_cords` | Right. The ring example is not in Lean and is now marked as written. |
| Blocks count only to one | Right as a written argument. |
| "A cord adds nothing" | Overstated before. It holds for a cord that only limits length. |

Repairs: title, first paragraph, the rule for adding lengths, the remark on places after statement 4, the mark on the ring example, and friction. Checked in the sources: the patent on the filing cabinet, and Dechter's statements on one value for each solution and on "exactly one of n". The report of Chvatal and Hammer was not opened again.
