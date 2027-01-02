# Filing for research/travel/fold_beyond.md

Files: research/travel/fold_beyond.md, proofs/FoldReturnPrice.lean (about 2 seconds), lab/fold_beyond.py and lab/test_fold_beyond.py (about 15 seconds).

## research/open_questions.md

Replace the row "Beyond the folding arm window" in "Exact departure and affordable paths" by

| [Spheres of solutions on a return trip](travel/fold_beyond.md) | Pointing below horizontal changes nothing before one link can make a full turn, at half-budget π. If the bridge is so short that returning is cheaper, the first new component appears at exactly 2C + 3α, where α is the cheapest bend (for 3α at most π/2). One link is settled at every budget. | (cost) With two or more links, do loops and spheres of solutions also stay unchanged up to 2C + 3α? On each pattern of signs the words form a polyhedron with a concave price. Glue these patterns along zero angles. A grid for two links and three passes finds no earlier change. |

## research/travel/fold_budget.md

At the end of the section "A family that survives arbitrary extra motion" replace "We leave other possible changes beyond the window open." by

[When a folding arm gains more solutions than its poses explain](fold_beyond.md) finds the first change beyond the window. With $C=2$ the last rows of the table hold up to $b=\pi$, where full turns add six components for the short arm and eight for the long arm.

## index/theorems.md

Nothing. The result does not serve the universal goal.

## research/families.csv

fold_beyond,The first change beyond one pose,travel/fold_beyond.md,Theorem 1: pointing below horizontal changes nothing,motion,upright articulated arm,move through one bridge,joint angles,change a whole family continuously,total travel,proof,one pose describes all plays up to half-budget pi if the bridge is long and full turns then add two contractible components per long enough link,ceiling rule at pi and solid parts only below pi with a last link at least as long as the required lowering,fold_budget fold_return filtration
fold_return,A return trip that cannot be shortened away,travel/fold_beyond.md,"Theorem 4: any number of links, going back",motion,upright articulated arm,go back under the bridge and return,joint angles,join every play to a single pass,total travel,proof,the first new components appear at exactly 2C plus three cheapest bends and there are two per longest link,three cheapest bends at most a quarter turn and components only as higher families are open for two or more links,fold_beyond fold_budget

## index/lean.csv

FoldReturnPrice,first_extra_price full_turn_price return_price,Every reduced play of one turning link other than the two basic ones pays at least the smaller of one full turn and one return trip with two reversals and both prices occur,,cost

## index/known.md

Nothing.

## index/dead_ends.md

### first_order_return_words
- tried: Find the first useful return trip of a folding arm by listing words of poses whose price no small change lowers to first order.
- why: Two equal links have such a word of price 2√2 cheapest bends, below the true value 3, and turning one pose lowers it to second order.
- where: research/travel/fold_beyond.md
- instead: Write each pose by its lowerings. The price is then concave and the corners of a polyhedron decide.
- for: cost
