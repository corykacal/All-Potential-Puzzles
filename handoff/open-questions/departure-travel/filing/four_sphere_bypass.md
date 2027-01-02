# Filing for four_sphere_bypass

Files: research/departure/four_sphere_bypass.md, research/departure/four_sphere_bypass_review.md, lab/tip_push.py, lab/test_tip_push.py, lab/test_push_twist.py, proofs/PushLift.lean.

## research/open_questions.md: replace the row "Can the extra four-sphere hypothesis be bypassed?" by

| [Timed motion with a standard setup beyond dimension five](departure/four_sphere_bypass.md) | With a section the link test is unconditional [through dimension five](departure/four_sphere_bypass.md) when the source dimension is free. At source dimension equal to the target it is [equivalent](universal/departure_limits.md) to the PL four-dimensional Poincaré conjecture. For cones on compact contractible four-manifolds a five-dimensional source always exists exactly when every homotopy four-sphere is invertible under connected sum. From dimension six on the section is known when the non-manifold points form closed manifolds with product neighborhoods. | (D) Take a six-dimensional cone whose five-dimensional link has one point with a nonstandard link. Find controls on the device over that link that keep the limiting directions able to follow every path. Separately lower the source dimension 12 for the suspension of a nonstandard four-sphere, where the lower bound is six. |

## research/open_questions.md: in the closing list, the line that starts "The link theorem with a section"

- [The link theorem with a section](departure/section_links.md) already handles dimension four, and [dimension five](departure/four_sphere_bypass.md) once the source may have larger dimension. Without a section [the dimension-three theorem](departure/exit_links.md) permits projective-plane cone points.

## index/theorems.md, section Departure

### section_five
- status: reviewed
- where: research/departure/four_sphere_bypass.md; research/departure/four_sphere_bypass_review.md; lab/tip_push.py; proofs/PushLift.lean `bundle` `lift_reads` `section_reads`
- says: A finite complex of dimension five has a device with a standard setup for every reading and exact timed lifts between any two poses exactly when its links pass the connectivity test. No assumption on four-spheres is used. The same holds in higher dimensions when the points where the complex is not a manifold form closed manifolds with product neighborhoods.
- limits: The source has dimension up to 14, more than the target. With equal dimensions the statement is equivalent to the PL four-dimensional Poincare conjecture. General complexes from dimension six on are open. Single paths only, not families. Lean covers only the exact algebra of the cone device.
- for: D
- needs: section_links departure_necessary

### invertible_spheres
- status: reviewed
- where: research/departure/four_sphere_bypass.md; research/departure/four_sphere_bypass_review.md; proofs/PushLift.lean `double_iff`
- says: Every cone on a compact contractible PL four-manifold has a five-dimensional source with a section and timed lifts from each start exactly when every homotopy four-sphere is invertible under connected sum. It is enough that the double of the four-manifold is invertible. The double need not be standard.
- limits: Cones only. Uses the published five-fold branched covers of the four-sphere. Lean covers only the connected sum calculation.
- for: D limit
- needs: cone_fold

## research/families.csv

section_five,Standard setups without the four-sphere assumption,departure/four_sphere_bypass.md,The device over a cone,motion,finite five-complex or manifold singular set with product neighborhoods,move continuously from any hidden start,decoder with standard setup for each reading,remove the PL four-sphere proviso,source dimension,proof,link conditions suffice in dimension five with a closed source of dimension at most fourteen,source larger than target and general complexes from dimension six open,section_links cone_fold exit_links
invertible_spheres,Equal dimension cones and invertible homotopy four-spheres,departure/four_sphere_bypass.md,Proof of Theorem 3,motion,cone over a compact contractible four-manifold,follow any path from prescribed starting pose,open semialgebraic decoder with section,realize departure at equal dimension,source dimension,proof,all such cones pass exactly when every homotopy four-sphere is invertible under connected sum,cones only with free final pose,cone_fold finite_lifts

## index/lean.csv

PushLift,bundle lift_reads section_reads double_iff,Off the tip the corrected reading of the cone device is a bijection with exact lifts and a section and a punctured sphere has an invertible double exactly when it is invertible,,D

## index/known.md, section "Departure and open maps"

### five_fold_covers
- cite: Iori and Piergallini, 4-manifolds as covers of the 4-sphere branched over non-singular surfaces, https://arxiv.org/abs/math/0203087
- says: Every closed connected orientable PL four-manifold is a simple five-fold cover of the four-sphere branched over a locally flat PL surface.
- read: abstract and main theorem
- gives: The branched covers behind `invertible_spheres`.
- for: D
- where: research/departure/four_sphere_bypass.md

### stable_four_spheres
- cite: Kervaire and Milnor, Groups of homotopy spheres I (1963); Verjovsky, https://arxiv.org/abs/2612.09805, Corollary 17
- says: Every homotopy four-sphere bounds a contractible five-manifold. Its product with a circle is the product of the standard sphere with a circle.
- read: secondary
- gives: The first step of `section_five`. The second paper is background only. It discusses a December 2026 manuscript claiming nonstandard and noninvertible four-spheres. A separate Lean proof that the smooth conjecture fails in dimension four is reported to build. Neither was read and no result here rests on them.
- for: D
- where: research/departure/four_sphere_bypass.md

## index/dead_ends.md

### product_removes_bad_link
- tried: Make a complex with a nonstandard four-sphere link into a manifold by multiplying it with a line or a disk, then project.
- why: The product still has the same four-sphere as the link of a face. Also a device whose tip fiber has large codimension cannot have a section over such a link.
- where: research/departure/four_sphere_bypass.md
- instead: section_five. Multiply only the link by a disk, scale the disk with the radius and correct small errors with five controls.
- for: D

### line_in_place_of_disk
- tried: Save a dimension in the cone device by multiplying the nonstandard four-sphere by a line in place of a disk.
- why: A semialgebraic homeomorphism between the two products with a line would extend over the cone tips and make the four-sphere standard.
- where: research/departure/four_sphere_bypass_review.md
- instead: section_five. The disk allows a radial and hence semialgebraic extension.
- for: D

## Small changes in existing notes

- research/departure/section_links.md, end of the paragraph "Sufficiency": add "In dimension five [a larger source](four_sphere_bypass.md) removes the hypothesis."
- research/departure/finite_lifts.md, after "This extra condition is automatic through target dimension four, where those links do not occur.": add "For a cone it is enough that the double is [invertible under connected sum](four_sphere_bypass.md)."
- research/universal/departure_limits.md, item 3 of "Remaining": add "Dimension five is settled in [four_sphere_bypass.md](../departure/four_sphere_bypass.md), and so are the iterated suspensions used in the proof of Theorem 5."
