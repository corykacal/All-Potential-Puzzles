# GenusBars.lean

1. Accepted by Lean 4.12.0. 0 sorry. Axioms: propext, Classical.choice, Quot.sound. About 100 seconds on a busy machine, half of it for one finite check in the kernel. Imports Lean (only for a four-line tactic that hands a decidable goal straight to the kernel) and PairGates.

2. Row for `index/lean.csv`

```csv
GenusBars,genus_bars five_bars closed oriented counts euler euler_unique count_studs,"For every g >= 2 five straight bars, four with 3 positions and one with 2g-1, and 3g-1 studs between pairs have a space of legal poses that is a closed connected oriented surface of squares with Euler number 2-2g",PairGates,M bound example
```

3. Entry for `index/theorems.md`

Lean covers the construction and not the lower bound (four bars never) or the classification of surfaces. So the entry keeps its status (`written` in the repository, `reviewed` if the second reading in handoff/puzzle-motion-3/manifold_bars_review is merged first), and the part that Lean covers gets its own entry.

New:

```
### genus_bars
- status: lean
- where: proofs/GenusBars.lean `five_bars` `genus_bars` `closed` `oriented` `counts` `count_studs`; research/universal/manifold_bars.md
- says: For every g >= 2 there are five straight bars, four with places 0, 1, 2 and one with places 0 to 2g-2, and 3g-1 studs between pairs, whose legal poses with all legal edges, squares and cubes form a closed connected oriented surface. Every two legal poses are joined by steps, no cube is legal, every legal edge lies in exactly two legal squares, the edges and squares at every pose form one ring, and an explicit sign turns all squares consistently. With t = 1 for even g and 0 for odd g there are 70g-6-8t poses, 144g-16-16t edges and 72g-8-8t squares, so V-E+F = 2-2g.
- limits: Combinatorial. That a closed connected oriented surface with V-E+F = 2-2g is the surface of genus g is the classification of surfaces and is not in Lean. Neither is the lower bound that four bars never give genus two or more.
- for: M bound example
```

Changed:

```
### five_bars_every_genus
- status: written
- where: research/universal/manifold_bars.md; lab/manifold_bars.py `genus_machine`; proofs/GenusBars.lean `five_bars` `genus_bars`
- says: Every closed orientable surface of genus at least two is the exact pose space of five straight bars with contacts between pairs, and four bars never give one. Four bars have three positions and the fifth has 2g-1, with 3g-1 studs. The torus needs four bars, the sphere is impossible.
- limits: Ideal slots give the surface itself, positive clearance gives a thickening of the same shape. The least travel is not known. Lean covers the five bars for every genus as a combinatorial closed oriented surface with Euler number 2-2g. The lower bound, the torus, the sphere and the classification of surfaces are written proofs.
- for: M bound example
- needs: half_the_bars genus_bars
```

4. Sentences of `research/universal/manifold_bars.md` to change

* The note has no line that says it has no Lean proof. Replace the last sentence of the proof of Theorem 3, "Its Euler characteristic is $2(-h)=2-2g$. $\square$", by "Its Euler characteristic is $2(-h)=2-2g$. $\square$" followed by a new paragraph: "Lean checks this machine for every $g\ge2$ ([GenusBars.lean](../../proofs/GenusBars.lean)): the number of studs, that all poses are connected, that no cube is legal, two squares at every edge, one ring of squares around every pose, an explicit orientation, and the counts. With $t=1$ for even $g$ and $t=0$ for odd $g$ there are $70g-6-8t$ poses, $144g-16-16t$ edges and $72g-8-8t$ squares. That four bars are not enough, and that these properties name the surface of genus $g$, is not in Lean."
* In "Limits and open points" replace "The theorems are written proofs without a second reading." by "Lean checks the machine of Theorem 3. The lower bound of Theorem 2 is a written proof without a second reading." If filing/SwitchRing.md is applied too, join its sentence with this one. The repaired copy no longer has this sentence. There nothing is to be replaced.

5. Errors and gaps in the note

* None in Theorem 3 or its construction. The marked places can be described without the two cases: they are the places $c$ with $c\equiv2g$ modulo 4.
* The example of genus two with five studs in "Try it" is exactly the case $g=2$ of this machine, so Lean covers it too, with its 126 poses.
