# Filing for one_opening and letter_sections

Files: research/spaces/one_opening.md, research/spaces/letter_sections.md, lab/test_one_opening.py, lab/test_letter_sections.py

All results are written proofs without a second reading. No Lean.

## research/open_questions.md

Replace the row "Can one meter realize a single higher sphere?" with

| [Can one meter realize a single higher sphere?](spaces/letter_sections.md) | No if every connected piece of a critical section has at most one hole, for any number of levels, openings and any cap. [No for two rooms with one connected opening](spaces/one_opening.md), however tangled the holes are. A shell around a floating core leaves exactly one two-dimensional class but also a permanent loop. With four coordinates, or with [two meters](spaces/two_meter_sphere.md), single spheres occur. | (C) Two rooms with two openings whose holes have no common basis. Extend the cube argument of Case IV, where a trip through the second opening replaces a loop of the section and costs two more crossings. |

## index/theorems.md, section "Travel meters"

### one_meter_spheres
- status: written
- where: research/spaces/letter_sections.md; research/spaces/one_opening.md
- says: A point in a solid with one capped travel meter never has a component of plays of the type of a single sphere of dimension two or more, if each connected piece of a critical section has at most one hole, or if the solid is two rooms joined by one connected opening.
- limits: Sections with tangled holes and several openings are open. With a point in four coordinates one meter gives every finite complex that embeds in three-space.
- for: C limit

## research/README.md

Replace the row "Can adding roof levels isolate one finite sphere?" with

| Can adding roof levels isolate one finite sphere? | [Nested planar levels](spaces/roof_forests.md) · [One opening](spaces/one_opening.md) · [Any number of levels](spaces/letter_sections.md) · [Grid example](spaces/roof_gates.md) |

## research/families.csv

one_opening,No single higher sphere with one opening and one meter,spaces/one_opening.md,Step 4. The remaining components,motion,two planar rooms joined by one connected opening,translate and reverse,homotopy type per component,exclude a single higher sphere,vertical variation,proof,each component is aspherical or has a homology loop of infinite order or has zero or infinite reduced homology at every cap,starts and finishes in the outer slabs with one connected opening,roof_forests single_meter letter_sections
opening_shell,One class in every degree around a floating core,spaces/one_opening.md,The shell: exactly one class,motion,hollow shell with a floating core,translate and reverse,integral homology,leave exactly one two-dimensional class,number of crossings,proof,at most m crossings give one integral class in each degree through m and the circle in degree one never dies,the core is not attached to the housing,one_opening
four_coordinates,One meter and four coordinates give every complex in three-space,spaces/one_opening.md,One more coordinate is enough,motion,point in a four-dimensional housing,pass one gate at least travel,homotopy type,realize a single sphere,variation of one coordinate,proof,a gate of any compact polyhedral shape between contractible rooms gives a solution space of that shape,four translation coordinates and no physical mechanism,one_opening two_meter_sphere
letter_sections,No single higher sphere for holes filled one by one,spaces/letter_sections.md,Step 5. The complex splits by types,motion,polyhedral housing with any number of levels,translate and reverse,integral homology per component,compute all homology at every cap,vertical variation,proof,without a doubly filled hole each homology group in positive degree is zero or not finitely generated and is a sum over types of small complexes,holes must behave as letters of a common basis which holds with at most one hole per critical component,single_meter one_opening roof_forests
one_opening_test,Exact shell homology and sphere detection,../lab/test_one_opening.py,def shell_homology,motion,words of opening positions with cancellation,take simplicial boundaries,homology ranks,check the shell and the orbit claims,crossings,census,ranks are one in each degree through six crossings modulo two primes and detection words are distinct through five,finite model of one shell and prescribed words,one_opening
letter_sections_test,Betti numbers of truncated word complexes,../lab/test_letter_sections.py,def check,motion,random trees with up to three letters,replace a filling by z minus one,Betti numbers per component,compare with the sum over types,shortest walks,census,2069 components from 400 random trees and two capped rings agree,nonnegative exponents of total weight at most four modulo one prime,letter_sections

## index/known.md, section "Shapes made by mechanisms"

### pushout_path_spaces
- cite: David Wärn, Path spaces of pushouts, https://arxiv.org/abs/2402.12339
- says: The path space of a pushout is the limit of an alternating sequence of pushouts, each adding the zigzags with one more step along those with a backtrack (Construction 3.8 and Theorem 3.6).
- read: statements, through a digest
- gives: The uncapped form of the stages used for one travel meter. A cap on travel selects a finite stage.
- for: C
- where: research/spaces/one_opening.md; research/spaces/letter_sections.md

## index/dead_ends.md

### join_of_merging_stages
- tried: Build a single sphere with one meter from independent stages that each have two cheap families of plays merging at a higher price.
- why: A merger crosses a filled loop, and that loop can be wound any number of times for free just below the filling. So infinitely many classes merge at once and every sphere repeats infinitely often.
- where: research/spaces/letter_sections.md; research/spaces/one_opening.md
- instead: two meters, or a gate with a section that is not planar
- for: C
