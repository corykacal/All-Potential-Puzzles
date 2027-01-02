# Filing: DialBars

Accepted by Lean 4.12.0. Number of sorry: 0. Axioms: propext, Classical.choice, Quot.sound. About 6 seconds to compile. Imports: BranchedTracks (which imports StandIn and StraightBars, so these three have to be compiled first).

File: `proofs/DialBars.lean`, 0 warnings.

## Row for index/lean.csv

```csv
DialBars,half_bound half_bound_same middle ring_bound no_fixed_number twoBarDial ring_four row_does ring_between Dial.replaces,"Straight bars that stand in for a part on a graph without cut vertices and tell each position by single bars number at least half the vertices; a ring of n needs at least n/2, and the ring of four needs exactly two",BranchedTracks StandIn StraightBars,M bound
```

## Changed entry for index/theorems.md

```markdown
### tracks_reading_bound
- status: lean
- where: research/universal/branched_tracks.md; proofs/DialBars.lean `half_bound`, `half_bound_same`, `ring_bound`, `no_fixed_number`, `twoBarDial`, `ring_four`, `row_does`, `ring_between`
- says: Let a graph with n vertices stay connected when any one vertex is removed. Straight bars that stand in for a part on it, and tell each position to the other parts by single bars, number at least n/2. A dial with n positions is such a graph. Two bars with three places and one post attain this for a dial with four positions, so two is the exact number there. For a graph without triangles n bars do.
- limits: The exact least number for a dial with n positions, between n/2 and n, is open for n above 4. Bars may have any number of places, and hidden bars are counted too. Machines that tell a position only by several bars together are not covered.
- for: M bound
- needs: stand_in_part row_of_bars
```

## Sentences to change in research/universal/branched_tracks.md

1. In Limits, replace
   "Lean proves the number of bars and the bound of four places per bar. The total $4N-4$, the numbers of posts, the dial made of two bars, Theorem 2 and the remark on shapes are proved here in words only."
   by
   "Lean proves the number of bars, the bound of four places per bar, the dial made of two bars and Theorem 2. The total $4N-4$, the numbers of posts and the remark on shapes are proved here in words only."
2. In Reproduce, replace
   "[BranchedTracks.lean](../../proofs/BranchedTracks.lean) for Step 4. They contain no unproved assumptions."
   by
   "[BranchedTracks.lean](../../proofs/BranchedTracks.lean) for Step 4, [DialBars.lean](../../proofs/DialBars.lean) for Theorem 2 and the dial made of two bars. They contain no unproved assumptions."
3. Replace
   "**Theorem 2.** Let $G$ be a connected graph"
   by
   "**Theorem 2** (`half_bound`). Let $G$ be a connected graph"
4. Replace
   "The dial with four positions attains this bound with two bars. So no fixed number of bars can stand in for all graphs in this way."
   by
   "The dial with four positions attains this bound with two bars (`ring_four`). So no fixed number of bars can stand in for all graphs in this way (`no_fixed_number`)."
5. Replace
   "The dial made of two bars is an example. Its eight legal pairs form a ring and correspond to the four positions and four edges."
   by
   "The dial made of two bars is an example (`twoBarDial`). Its eight legal pairs form a ring and correspond to the four positions and four edges."

## Other places

* `research/families.csv`, row `tracks_reading_bound`: the field `proof` becomes `lean`.
* `research/open_questions.md`, "Fewest bars for a dial": no change needed. The bound and the case of four positions named there are now in Lean.

## Errors or gaps in the note

None. The proof of Theorem 2 is right as written. Two assumptions are not needed: that $G$ is connected, and that $n\ge2$. The proof uses only that $G$ without any one vertex is connected. It also needs less than the assumptions of Lemma 4. It is enough that the machine stands in for the part with its edges as positions, and that the demands are right (`half_bound_same`).

Still without a Lean proof in this note: the sentence that the walk of the two bars around the post cannot be shrunk. By `Tight.same` it amounts to the same statement for the ring of four.
