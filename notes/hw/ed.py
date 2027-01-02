p="proofs/HiddenWork.lean"
t=open(p,encoding="utf-8").read()
i=t.index("/-!"); j=t.index("-/",i)+2
t=t[:i]+'''/-!
WORK IN PROGRESS. How many hidden pushes a visible move takes.

In the boxes of this library hidden parts move between the moves that a person sees, and the
theorems about these boxes count only the visible moves. A person has to make the hidden pushes
too. This file counts them.

**The box of plates and rods** (`PlatesOnRods`: one hidden rod with four places for every rule of at
most three pieces).

* `rod_step`: before a move of a piece, a rod is pushed at most twice, and only if its rule names
  the moved piece.
* `few_pushes`: so a tour of the pieces needs at most two hidden pushes for every move and every rule
  that names the moved piece. With a little foresight three quarters are enough instead of two, apart
  from five quarters for every rule once.
* `few_pushes_each`: if every piece is in at most `d` rules, a solution with `k` moves costs at most
  `(2 * d + 1) * k` pushes in all, and at most `(3 * d + 4) * k / 4` plus five quarters for every rule.
* `two_needed`: three pieces, the rule that at least one of them is on, written `d` times, and a goal
  one move away. Every solution takes at least `2 * d + 1` pushes.
* `three_quarters`: with the same rules there are tours of every length `4 * j + 1` for which the box
  needs exactly `d * (3 * j + 2)` hidden pushes. This is the bound of `few_pushes`, so three quarters
  is the right number for long tours.
* `run_tour`: every run of the box is a tour of the pieces, so nothing else can happen.

The two lower bounds are for three pieces. That a puzzle forces its solver to take the tour of
`three_quarters` is not shown.

Unfinished: the counts for the box of `UniversalBox`, and a general law for boxes with few hidden
parts.
-/'''+t[j:]
i=t.index("#print axioms")
t=t[:i]+"".join("#print axioms HiddenWork.%s\n"%x for x in ["few_pushes","few_pushes_each","two_needed","three_quarters","run_tour"])
open(p,"w",encoding="utf-8",newline="\n").write(t)
