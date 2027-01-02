# Filing for research/departure/second_try.md

Files: research/departure/second_try.md, proofs/SecondTry.lean (about one second), lab/second_try.py and lab/test_second_try.py (about ten seconds, standard library).

Status: written, no second reading. Lean covers only the two arithmetic steps named in the note.

## research/open_questions.md

The question at allowance three is settled: the play space is contractible there and just above. Replace the row "One-exit stack at extra allowance three" in "Exact departure and affordable paths" by

| [One-exit stack between three and eight](departure/second_try.md) | The play space is contractible from two up to 3 + τ excluded, where τ is the smallest positive birth or death price, so in particular at three. Below eight every homology class at allowance e is gone at any allowance above e + 2(e-3)/5. At eight one stack with three extra marks has a loop that cannot be shrunk. | (E) Is the play space contractible for every allowance below eight? The continuous shortest prefix fails at poses past halfway whose label is a cone's apex. Start with one cone over two points and preset at its base, and lower such a turn while moving the midpoint label toward the apex. |

## research/departure/slider_escape.md

In the second paragraph replace "The higher homotopy type from three onward is left open for a general stack." by

[A second try at the exit](second_try.md) shows that the whole space is contractible at three and just above, and that a loop can appear at eight.

After the last sentence of "Consequences for the stack" add

The [follow-up](second_try.md) makes the choice by continuous shortest prefixes and removes the gap.

## research/spaces/slider_stack.md

In the third paragraph replace "At three it proves path connectedness. Higher homotopy at that threshold remains open." by

At three and just above it the whole play space is [contractible](../departure/second_try.md).

## index/theorems.md

Nothing. The result does not serve the universal goal.

## research/families.csv

second_try,A second try at the exit,departure/second_try.md,Statements,motion,one charged slider exit,return to the slider and try again,all legal timed paths,account for every affordable play,extra allowance,proof,contractible from allowance two to three plus the smallest positive birth or death price and every homology class below eight dies within two fifths of the excess over three,homotopy type between that range and eight is open and only price inequalities are in Lean,slider_escape slider_stack
second_try_loop,A loop from reaching the end twice,departure/second_try.md,Proof of Theorem 3,motion,one charged slider exit with three extra marks,reach the end and return and go again,all legal timed paths,find a family that cannot be shrunk,extra allowance eight,proof,the first homology of the play space at allowance eight maps onto the integers and the class survives a little longer,one explicit family of stacks over two points with preset one,second_try slider_parallel

## index/lean.csv

SecondTry,gap_price far_price early_turn,The midpoint before a pose pays for its reading gap by its own gap plus missing mass and with second mark below one half an early turn near the end costs more than it saves,,cost

## index/known.md

Nothing. No published result was used beyond those already cited in slider_escape.

## index/dead_ends.md

### shrink_first_attempt
- tried: Remove a failed first attempt at a paid exit by shrinking its progress while keeping its labels.
- why: If the label changes just past the midpoint, the price rises before it falls. With preset 1/10 on a bare slider a play of price 8 goes above 8.05, so nearby plays without slack cannot be moved.
- where: research/departure/second_try.md
- instead: Replace longer and longer beginnings of the play by shortest paths chosen continuously. This works up to extra allowance 3 + τ.
- for: cost

### apex_prefix
- tried: Choose shortest beginnings continuously at all poses past halfway, for every allowance below eight.
- why: At the apex of a cone on L the shortest beginnings form a copy of L. A continuous choice near the apex would contract L.
- where: research/departure/second_try.md, Proposition 4
- instead: Radial beginnings, which are continuous and cost at most 2(e-3)/5 more. They show that homology dies soon but not that none appears.
- for: cost
