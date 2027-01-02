# Filing for inner_cut

Files: research/universal/inner_cut.md, proofs/InnerDiamond.lean, lab/test_inner_cut.py

## research/open_questions.md

Replace the row "Optimal price of a universally compatible control" with

| [Optimal price of a universally compatible control](universal/inner_cut.md) | With equal ordinary prices d and progress price p the exact threshold is p + 3d for every noncontractible label complex. Below it one deformation respects every budget, and at it each budget agrees separately. For [mutually incompatible labels](travel/price_flat.md) with unequal prices it is p plus twice the cheapest price plus the second cheapest. | (cost) At exactly p + 3d with overlapping labels, shrink the radius while keeping the absolute offset of a near turn, to get a single deformation. For unequal prices replace constant labels by shortest paths from the pole and test one edge first. |

## research/universal/universal_sublevels.md (optional pointer)

In "Boundaries and checks", replace the sentence "This leaves open the optimal general price condition between the proved guarantee and such counterexamples." with

With equal ordinary prices [the exact condition](inner_cut.md) is $c_\star\le p+3d$ for every noncontractible complex.

## research/travel/price_flat.md (optional pointer)

Replace "The general bound for arbitrary complexes remains open." with

For equal ordinary prices [the same bound holds for arbitrary complexes](../universal/inner_cut.md).

## research/README.md

Add after the row with the all-budget theorem

| How expensive may a control be that fits every legal combination? | [The exact price for equal ordinary prices](universal/inner_cut.md) · [Exact checks](../lab/test_inner_cut.py) |

## research/families.csv

inner_cut,The exact price of a control that fits everything,universal/inner_cut.md,Statements,motion,arbitrary label complex and a common control,press onto an inner diamond then cut,full timed play space,contract to canonical solutions,total variation,proof,for equal ordinary prices a compatible control up to p plus 3d gives the canonical answer at every budget and any higher price fails for noncontractible complexes,equal ordinary prices and no single deformation at exact equality,universal_sublevels price_apex price_flat
inner_window,Three traverses bound the window,universal/inner_cut.md,The remaining cases,motion,arbitrary label complex with equal prices,cut and straighten along constant labels,full timed play space,find the first additional solutions,total variation,proof,below three p plus 6d the affordable plays have the type of the label complex,equal ordinary prices,inner_cut universal_sublevels
inner_lean,Increment bound for pressed plays,../proofs/InnerDiamond.lean,theorem pressed_play,motion,finite sampled plays with any number of labels,rescale readings onto an inner diamond,weighted travel,prove the pressed bill is no larger,travel,lean,finite increment and price inequalities behind the exact threshold,three traverse bound and continuity and topology are separate,inner_cut peak_lean
inner_cut_test,Sampled deformation checks,../lab/test_inner_cut.py,class Cut,motion,sampled plays on three label complexes,run every stage with fractions,intermediate bills,check that no bill rises,exact sample costs,census,720 sampled plays at four price lists and 45 tight three-traverse cases pass,prescribed finite grids,inner_cut

## index/lean.csv

InnerDiamond,step pressed_play pressed_price lower_radius,Pressing a sampled play onto an inner diamond never raises its bill when the common control costs at least an ordinary one,,A

## lab/check_station.py

Entry for the table of audited theorems

    'InnerDiamond': ('step', 'pressed_play', 'pressed_price', 'lower_radius', 'three_before_center'),

## index/known.md, section "Shapes made by mechanisms"

### bott_samelson
- cite: Bott-Samelson theorem, as quoted in the introduction of Grbic, Theriault and Wu, Decompositions of looped co-H-spaces and applications, https://arxiv.org/abs/1011.1414
- says: The homology of the loop space of a suspension of a connected space is the tensor algebra on the reduced homology of the space, with field coefficients. Only the quotation was read.
- gives: Going out, back and out again yields classes of tensor degree two that single trips never yield. It has no length or price filtration.
- for: A
- where: research/universal/inner_cut.md

## index/dead_ends.md

### pointwise_inner_projection
- tried: Press a play onto an inner diamond by a fixed map that never lengthens the charged readings and progress, as works for mutually exclusive labels.
- why: With three overlapping labels no such map that fixes the diamond exists, at any positive prices. Raising one reading by e gives a pose at distance e from three poses of the diamond, and no single image is that close to all three.
- where: research/universal/inner_cut.md
- instead: Lemma 1 of that note. Charge the change of level too, which is affordable because the common control costs at least an ordinary one.
- for: A
