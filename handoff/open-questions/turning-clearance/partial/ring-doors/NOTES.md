# Ring board with shaped doors: when is every mix solvable?

**Model.** Ring A has N places, ring B has N′. They share X (place 0 of both) and Y (place c of A, c′ of B). Each ring turns one place at a time. Both doors lie at X, between places 0 and 1. Bells cannot pass A's door, mushrooms cannot pass B's, pins pass both. Other door sides are mirror images. α, β turn A, B forward (X to place 1). Put u = N−c, v = N′−c′. Solved supply: N′−2 bells, N−2 mushrooms, 2 pins.

## Results

- **computed.** 48 of 362 is right. It fits six equal pairs (ring, second crossing): (6,2), (7,2), (7,3), (8,2), (8,3), (10,3). The list is inferred, the source names none. For (10,3) only the shared-crossing doors were searched, the rest follows from the next line.
- **written.** If the door edges share no place, put two bells at A's door and two mushrooms at B's. Nothing can move.
- **written.** The row's pattern is false in general. Both locks hold for all lengths:
  1. 2c′ = N′ and 2c ≤ N, at least two bells. Two bells opposite on B, or at A-places −k and c−k (1 ≤ k < c), stay paired for ever. Likewise with the rings exchanged.
  2. c = 1, g = gcd(c′,N′) > 1, at least N′/g bells. Bells filling a class mod g of B stay there: when it covers X and Y, both ends of A's door are bells. Likewise exchanged. Smallest equal rings: N = 6, c = 1, c′ = 2, 2,940 of 3,150 mixes.
- **computed.** With at least one pin, fewer than N′ bells and fewer than N mushrooms, these are the only failures up to 11 places, all supplies, apart from both crossings opposite (fails without doors) and N = N′ = 4 with adjacent crossings and two of each.

**Theorem (written, one reading).** If gcd(c,N) = gcd(c′,N′) = 1 and 2 ≤ c ≤ N−2, 2 ≤ c′ ≤ N′−2, every mix of the solved supply is solvable.

*Proof, one pin.* Take N′−2 bells, N−1 mushrooms (or N′−1, N−2). Play forward: bell at X, β. Mushroom at X, α. Pin at X: act as the piece at Y. Soon places 1..c−1 of A hold no bell and 1..c′−1 of B no mushroom (if one ring turns for ever, it is already pure). Let D = bells on A beyond Y + mushrooms on B beyond Y + [X, Y are a bell and a mushroom]. D never rises, and drops when the pin reaches Y and the next piece at X differs in kind from the last turn. Write turns as a word. Since the piece at Y has the kind of the last turn, "a β came just before this α" has period u among the α's, and likewise v among the β's. In a periodic orbit the pin keeps one role. Its index at Y among turns of that kind advances by c mod u (or c′ mod v), a unit, so it meets the end of a run and D drops, unless D = 0. Counting excludes a word with D > 0 and no run end for the pin. D = 0 states form one ring orbit.

*Two pins.* Treat one pin as a mushroom: now A holds only mushrooms and pins. With a pin at X, W = β α⁻¹ β⁻¹ α β (left first) is legal and swaps A-places 0,1 and c,c+1, turning B's other places by one. So pin distance δ becomes δ−1, except c+1 → c−1 and c → c. As δ ~ N−δ and N ≠ 2c, all distances join. ∎

**idea, for the remaining cases (c, c′ ≥ 2).** With a pin at X, T = W α⁻¹ fixes X and Y and turns A's other places by −1, B's by +1. Legal if A-place 1 is no bell and B-place −1 no mushroom. T slides the run ends past the pin. T, forward play, αβα⁻¹ and βαβ⁻¹ never needed to raise the count of wrong inner pieces for 2c < N, 2c′ < N′, one pin, up to 15 places. They do get stuck in the abstract version with c′ = 4, N′ = 12.

## Comparison with `partial/ring-doors-second` and `ring_doors_many.md`
Same recount, same locks, same criterion (names of shapes exchanged, p = c, q = c′). One gap there: recolouring pins down to one loses which piece was a pin, so one-pin connection does not imply two-pin connection (4,1,4,1 is a counterexample). W repairs this. My unequal-ring tables "ex2, pot, lim" use N−2 bells, the wrong supply; `ex3` covers all supplies.

## Read
Sai, Uehara, Viglietta, [Cyclic shift problems on graphs](https://arxiv.org/abs/2009.10981): via the repository entry. Bagiński, Gromadzki, [two cycles](https://impan.pl/en/publishing-house/journals-and-series/colloquium-mathematicum/all/150/2/92234/on-generation-of-the-symmetric-or-the-alternating-group-by-two-cycles): abstract only. No source with doors found.

## Files
ex: connectivity. ex2: failing crossings. ex3: criterion test. dall: recount. big1: one pin, large. comp: components. link: words joining pure states. red, red2, pot, lim, lim1: which moves lower D. tok, cfg, cfg2: abstract run ends. path, path2, st: single cases. c8, e9: output.

**Next step.** Prove the remaining cases from T, first N = N′ = 12, c = c′ = 4. No Lean exists.
