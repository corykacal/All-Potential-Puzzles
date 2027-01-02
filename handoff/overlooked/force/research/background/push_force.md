# Which pushes move a part, and when is a whole box free of jams?

**Rule for a maker.** Guide every part over a length of at least 1.2 times the distance from the finger to the middle of its guide, and at least 0.6 times its width. Then it moves at every friction below 0.6, as long as the gap is small. Let no part drive another through a sloped face if you can avoid it, and never more than one in a row.

A box that keeps this rule needs one bounded force for every move. In a row of parts that drive each other through sloped faces the work grows at least like (1 + 2μ)ⁿ, whatever the slopes are. Boxes of plates and rods have no such rows, but their plates break the length rule. Crossed bars keep both rules.

**Status.** The algebra of sections 2 to 5 is checked by [Lean](../../proofs/PushForce.lean). What turns a mechanism into these formulas, the lower bound for any turning angle and section 6 are written proofs without a second reading. [The program](../../lab/push_force.py) has a [test](../../lab/test_push_force.py) that compares the formulas with a linear program over contact forces. Nothing was printed.

## 1. Model

Parts are stiff and move slowly. A wall that presses with force N rubs with any force up to μN, against the motion when the part slides. A part **can be held** under a push if some forces of this kind balance it. Balance along the guide, across it and in turning is counted, all in one plane. If a part cannot be held it must move. If it can be held it may still move, because stiff parts leave open which forces really arise.

| Letter | Meaning |
| --- | --- |
| L, B | length of the guided stretch, width of the part |
| g | air on each side |
| G, C | distance of the two corners that a leaning part touches, along the guide and across it |
| P, e | push along the guide, and its distance from the middle line |
| Q, q | load against the push, and its distance from the middle line on the other side. Weight on rough ground, clicks and springs are loads |
| μ, φ | friction number, and the angle with tan φ = μ |

The point that e and q are measured from lies halfway between the two corners, with the part leaning. A finger that is s ahead of it is off by about 2gs/L more than in the drawing.

**The two corners.** With some air a part leans until two opposite corners touch.

- A short *block* in a long channel: G² = L² - 4g(B + g) and C = B + 2g.
- A short *sleeve* on a long rail of width B, or a short frame around a long bar: G² = L² + 4g(B + g) and C = B.
- A *drawer* that is half inside: G is the depth inside, up to terms of the size of the lean.

*Proof.* The block has its opposite corners √(L² + B²) apart, and across the channel they are C = B + 2g apart. For the sleeve exchange the two parts: its mouth has the diagonal √(L² + (B + 2g)²) and its corners touch the rail, B apart. ∎

If 4g(B + g) ≥ L², a block can turn freely. Then it has no guide at all. Short wide plates lose their guide this way long before they feel loose.

## 2. One part

**Theorem 1.** Let Q ≤ P and eP + qQ ≥ 0. The part can be held exactly when

$$G\,(P-Q)\le 2\mu\,(eP+qQ)\qquad\text{or}\qquad G<\mu C .$$

*Proof.* Nothing else acts across the guide, so both corners press with the same N. They rub with S and T, each between -μN and μN. Along the guide S + T = P - Q. Turning gives 2NG = 2(eP + qQ) + C(T - S). If S = T, this needs N = (eP + qQ)/G and P - Q ≤ 2μN, which is the first condition. In general T - S ≤ 2μN - (P - Q), so 2N(G - μC) ≤ 2(eP + qQ) - C(P - Q). Let G ≥ μC. Multiply P - Q ≤ 2μN by G - μC and insert. The terms with C cancel and the first condition is left. Let G < μC and let the first condition fail. Then T = μN and S = P - Q - μN solve the turning balance with N = (C(P - Q) - 2(eP + qQ)) / (2(μC - G)). This N is positive and large enough. ∎

So there are three cases, and the size of the push decides none of them.

| Case | What happens |
| --- | --- |
| G > 2μe and G ≥ μC | The part moves for every push above **Q (G + 2μq) / (G - 2μe)**, however it leaned before |
| G > 2μe and G < μC | The same push moves it if it starts freely. If it was squeezed between the two corners before, any push can be held |
| G ≤ 2μe | It jams. Every larger push is held as well |

**Every small gap.** For a block the limit as g goes to 0 is L > 2μe and L ≥ μB. If L > 2μe and L > μB, the part moves at every gap up to some size, and that size follows from G above. If L ≤ 2μe, it jams at every gap. For a sleeve, air helps a little. With no air at all nothing is promised: two corners that face each other directly can squeeze a stiff part with any force, and then every push is held.

**Push in line with the load.** With the finger on the same side and at the same distance as the load, q = -e, the push is exactly Q. Distance from the middle then costs nothing, as long as G > 2μe.

The case without load is also in the friction study `friction.md`, found independently, together with handles that stand above the part. There the distances to the side and upward add. Use e + h for e if the finger pushes at height h.

## 3. One part drives another

The driver moves by s while the driven part moves by p at a right angle. Write α for the slope, tan α = p/s.

**Lemma.** A sideways push Y acts on a part at distance x ahead of the middle of its guide, and G ≥ μC. Then the guide rubs with at most kμY, where **k = max(1, |2x + μC| / G)**. Sliding forward it rubs with exactly that much.

*Proof.* Let n and n' be the sideways forces of the front and back corner, with sign. Then n + n' = -Y. Full friction has the turning force μYC/2 in all cases, so (n - n')G/2 = -(xY + μYC/2). The sum |n| + |n'| is the larger of |n + n'| and |n - n'|. Unequal friction does not help when G ≥ μC, as in Theorem 1. ∎

So k = 1 when the push meets the guide well between its ends, and about 1 + 2a/L when it meets the part at a distance a beyond a guide of length L.

**Theorem 2.** Let the driven part have the leverage k, and the driver 1. With

$$\text{room}=(s-\mu p)-\mu k\,(p+\mu s),\qquad \text{price}=(p+\mu s)+\mu\,(s-\mu p),$$

both parts can be held only up to P = Q · price / room if room > 0. If room ≤ 0 the slope locks: every push P ≥ Q/(μk) can be held. With k = 1 the ratio is tan(α + 2φ), and the slope locks from α + 2φ = 90° on. If the driver has a leverage of its own, it multiplies the last μ in the price.

*Proof.* The face presses with N and rubs with T ≤ μN. It pushes the driver back with H = Np + Ts and the driven part forward with V = Ns - Tp, up to a common factor. So H(s - μp) ≤ V(p + μs), with equality at T = μN. The driven part is held only if V ≤ Q + μkH, which gives V · room ≤ Q(s - μp). The driver is held only if P ≤ H + μV. Together P · room ≤ Q · price. If room ≤ 0, full friction at the face holds the parts at every P, and if s < μp a smaller T does. ∎

Either part can drive the other through some slope exactly when **μ < √2 - 1 = 0.414**. The slope of 45° then works. This is again also in `friction.md`. At friction 0.5 a face that makes both parts move equally far always locks.

**Theorem 3. No slope saves work.** Let the motion turn by an angle γ < 180° from the driver to the driven part, and let t = tan(γ/2). With every slope, the work that goes in is at least

$$\left(\frac{1+\mu t}{1-\mu t}\right)^2$$

times the work that comes out, if both guides rub with at least μ times the sideways push. If μt ≥ 1, no slope works. If only the face rubs, the same holds with tan(φ/2) in place of μ. At a right angle the face alone costs at least the factor (1 + sin φ)/(1 - sin φ), which is more than **1 + 2μ**.

*Proof.* Let the face without friction push along a line at angle a from the driver's path and b from the other path, a + b = γ. Sliding friction turns this line by φ towards the driver's path. The guides rub, so the push is at least R cos(a - 2φ)/cos φ and what comes out at most R cos(b + 2φ)/cos φ. The paths have the lengths cos b and cos a, up to a common factor. So the share of the work that gets through is at most

$$\frac{\cos(b+2\varphi)\cos a}{\cos(a-2\varphi)\cos b}=\frac{\cos(\gamma+2\varphi)+c}{\cos(\gamma-2\varphi)+c},\qquad c=\cos(a-b-2\varphi)\le 1 .$$

It grows with c. At c = 1 it is cos²(γ/2 + φ)/cos²(γ/2 - φ), which is the square above turned over. For the face alone write φ for 2φ. At a right angle the bound 1 + 2μ also follows from μ(v(s - p)² + 2up²) ≥ 0 with μ = u/v, and the bound with guides from ((v - u)s - (v + u)p)² ≥ 0. ∎

The best face has a = γ/2 + φ. Many small turns are cheaper than one, but a total turn Γ still costs at least exp(2μΓ) if every guide feels each sideways push in full. The logarithm of each factor is at least 4μt, and t is at least half the turn. Parts that fill a bent track and push each other end to end pay exp(μΓ) (`friction.md`), as a rope does on a post.

| At a right angle | μ = 0.25 | 0.5 | 0.6 |
| --- | ---: | ---: | ---: |
| Steepest slope that drives | 61° | 36° | 28° |
| Push for each newton of load, slope 1 in 1 | 3.3 | locks | locks |
| slope 1 in 2 | 1.4 | 5.5 | 38 |
| slope 1 in 3 | 1.1 | 3.0 | 5.9 |
| Least factor of work, guides rub | 2.8 | 9 | 16 |
| Least factor of work, face alone | 1.6 | 2.6 | 3.1 |

## 4. Rows and trees of parts

One finger pushes a part. It may drive others, and these may drive more. Nothing drives itself back, so there is a longest row from the finger to each part v. Let D(v) be the number of driven contacts on it. Part v has the drag d(v) of its own. Let every contact have a ratio of at most R, with R ≥ 1.

**Theorem 4.**

1. The parts cannot all be held once the push is above the sum of R^D(v) · d(v) over all parts.
2. Let w be the least factor of work at a contact, for the face alone. While the parts move, the finger does at least the work of all w^D(v) · d(v) · x(v) together, where x(v) is the travel of part v and the contacts form a tree.
3. So with at most D contacts in a row the push grows only in proportion to the sum of the drags. In a row of n + 1 parts through n sloped faces at right angles, all with drag d and a travel of at least x, the work is at least d x (1 + 2μ)ⁿ.

*Proof.* (1) Several sideways pushes on one guide cause at most the sum of their frictions. Let Y be what a contact passes on, less the friction that its sideways push causes in the guide of the driven part. Theorem 2 says that the driver needs at most R · Y for it, and Y is not negative. So while u is held, the sum of all Y that arrive at u is at most d(u) + R · (sum of all Y that leave it). Multiply this line by R^D(u) and add all lines. A contact from u to v appears with R^(D(u) + 1) on the right and with R^D(v), which is at least as much, on the left. So all contacts drop out. What is left is the push of the finger and the sum. (2) A part takes its own d(v)x(v) and passes the rest on, and each contact needs w times what it delivers. Start at the ends of the tree. (3) Count only the last part. ∎

Parts that push each other straight ahead and in line have R = 1. Then the push is the sum of the drags. Parts that push each other off centre have R = (G + 2μq)/(G - 2μe), from Theorem 1. A zigzag of such pushes also grows like a power. In a staircase of sloped faces the two sideways pushes on a part partly cancel, so it costs less than R^D. It still costs w^D.

**How many parts can one finger move?** Take 11 N, the most that a [military standard](https://hfcc.dot.gov/publications/docs/GeneralGuidance/zz_FAA_GeneralGuidanceDoc_Chapter_06_Section_04.html) asks of one finger on a push button. A thumb may get 23 N. Let every part drag with 0.5 N, which is an assumption. All parts travel equally far, and the finger too.

| Parts in a row | μ = 0.25 | 0.5 | 0.6 |
| --- | ---: | ---: | ---: |
| In line, straight ahead | 22 | 22 | 22 |
| Any sloped faces, at most | 5 | 3 | 3 |
| If every guide feels each sideways push in full, at most | 3 | 2 | 2 |
| With faces of 45° | 3 | 1 | 1 |

More force hardly helps, because each further part multiplies it. What helps is a push beside others instead of after them. A finger that drives 20 parts side by side through one sloped face each pays the ratio once.

## 5. A whole box

Take a puzzle with finitely many kinds of moves. In each move one part is pushed along its guide. All other parts stand still with air around them, lie on a moving part and are dragged along, or are driven without loops as in section 4.

**Theorem 5.** Suppose that in every move

- the pushed part has G > 2μe all the way,
- every moving part has G ≥ μC all the way, and
- every driven contact has room > 0.

Then one force makes every move from every legal arrangement, however the parts leaned before. It is at most **K · R^D · W**. Here K is the largest (G + 2μq)/(G - 2μe) of a pushed part, where q also covers the places at which driven parts push back. R ≥ 1 is the largest ratio of a contact, D the largest number of contacts in a row, and W the largest sum of drags in one move. K, R and D do not depend on how many arrangements or moves the puzzle has.

If no part drives another, the first two conditions are also necessary. If it fails in one move, then for every force F there is a push above F that the guide of this part can hold.

*Proof.* Theorem 4 bounds the load on the pushed part by R^D · W, and Theorem 1 turns it into a push. A part that cannot be held at any place on its way goes on to the end of it. Nothing in the bound depends on earlier moves, since Theorem 1 covers every way to lean. The converse is the other half of Theorem 1. ∎

So if the gaps add no move, the box plays exactly the moves of the ideal puzzle, and no play can end in a jam. To test a box, list its moves, not its arrangements. `box` in the program does this and names the moves that fail.

**What fails without the conditions**

| Missing | What goes wrong |
| --- | --- |
| G > 2μe | The move is lost for every force. If only its way back is lost, the puzzle can become a trap |
| G ≥ μC | The move works most of the time. A knock or a second finger can squeeze the part, and then pushing harder does not help. Wiggling does |
| Air | A part that is squeezed by its own stiffness can be held at every friction |
| No loops | If driven parts push back on the driver in a ring, the sum in Theorem 4 does not cancel. A full ring [can lock](../../index/known.md) at every friction |
| One part at a time | A move in which two parts must go together needs two fingers, or one part that drives the other |

## 6. Plates on rods, and crossed bars

[PlatesOnRods.lean](../../proofs/PlatesOnRods.lean) builds a box for every puzzle of N plates and M rules, with one loose rod for each rule.

**Theorem 6.**

1. *No exponential growth.* Every play of this box moves one part by one cube while all others stand still. If all parts are made a little smaller than their cubes, the moving part keeps its air to all of them. So D = 0. A plate of weight w that carries rods of total weight r needs at most K · μ(w + 2r). That grows in proportion to the number of rods.
2. *But the plates have no guide.* Plate i is one cube thick and 8M + 2 + i cubes wide, and it moves across its own plane. So L = 1 cube. The finger has to push within 1/(2μ) cubes of the middle, which is one cube at friction 0.5. Pushed at a side edge, the plate jams at every friction from **1/(8M + 2)** on, for every small gap. That is 0.04 for three rules.
3. *Rods that move by themselves do not work at 1 to 1.* Suppose a plate had sloped faces that push its rods aside. The plate and the rod both move by one cube. So the slope is 45° and locks at every friction from 0.414 on. With a plate that moves three cubes the ratio at friction 0.5 is 3, and D = 1.

*Proof.* (1) On a straight slide by one cube between two full arrangements, the part only passes cubes that it covers before or after. None of them belongs to another part, so the trimmed part keeps its gap. Its load is the friction of its own weight and that of the rods, which may rub at the plate and under it. (2) Theorem 1 with e at least (8M + 2)/2 cubes. The gap makes G smaller. (3) Theorem 2 with p = s, and with 3p = s. ∎

At 3 mm for a cube and 0.3 mm of air, 4g(B + g) is larger than L² for every such plate with a rule. So the plate is not guided at all. Its one side goes ahead and the other stays behind. The Lean theorem is not touched, because there the parts never turn.

**Ways out.** Give each plate a stem or sleeve that guides it over half its own width at friction 0.5, or 0.6 of it at 0.6. Or let two fingers push opposite edges. The difference of their pushes must stay below the share L/(μB) of their sum. For three rules, one cube of guide and friction 0.5 that is 8 percent, too little to rely on.

**Crossed bars are free of jams.** Let every part be a straight bar that slides along its own length, guided over at least its own width, with the finger and the load somewhere on its end. Then e and q are at most B/2, and as the gap goes to 0 both conditions say μ < 1. So for every friction below 1 and every small enough gap all moves work, and K goes to (1 + μ)/(1 - μ), which is 3 at friction 0.5. Bars only block each other, so D = 0. The force is that of one bar, however many bars there are. This covers every table of rules between crossed bars ([crossbar](../universal/crossbar.md)). Hidden straight bars also realize every set of legal settings of finitely many two-place switches (`every_rule`), but how all of them lie in space has not been worked out. A hidden bar still needs a handle.

## 7. What Lean has checked

[PushForce.lean](../../proofs/PushForce.lean) uses whole numbers and the friction number u/v. Contact forces may be any fractions.

| Theorem here | In Lean |
| --- | --- |
| 1, both directions | `held_iff`, with `moves` and `sticks` |
| The rule with the gap, for a block | `grip_rule`. The distance of the corners is an assumption there |
| 2 | `slope_most`, `slope_moves`, `slope_jams`, `two_way_slope` |
| 3, at a right angle | `contact_work` with 1 + 2μ, `stage_work` with guides |
| 4, for equal ratios | `tree_most` for trees, `row_of_slopes` from the contact forces, `row_least`, `row_power`, `row_line`, `work_row` |
| 5, for boxes in which no part drives another | `jam_free_iff` |
| 6, the side handle | `side_handle_jams` |

The lemma on leverage, other turning angles, parts with several drivers and the first part of Theorem 6 are only written.

## 8. Not covered

- Parts here are flat pictures in one plane. Bending, warp, dust, a part that leans in two planes at once, and friction that grows while parts lie still are left out.
- Pivoted levers turn a motion without a sloped guide and lose less. They are not worked out here.
- "Can be held" does not mean "will be held". For the middle case of section 2 nobody can tell from stiff parts alone.
- Friction numbers for printed parts are collected in the friction study. Its design value is 0.5 and its worst case 0.6.
- The drag of a real part, and the force that feels pleasant, have not been measured.

## Earlier work

- The limit L/(2e) is classical. [PBC Linear](https://media.pbclinear.com/pdfs/pbc-linear-white-papers/white-paper-demystifying-the-2-1-ratio-and-stick-slip-phenomenon.pdf) derives it for slides. [Crossbar tolerance](../universal/crossbar_tolerance.md) has both limits of Theorem 1 for two fixed corners without load (`two_corner_friction`).
- Jamming and the lasting squeeze are the two troubles of a peg in a hole. [Goli and others, 2024](https://research.birmingham.ac.uk/files/222504654/goli-et-al-2024-jamming-problems-and-the-effects-of-compliance-in-dual-peg-hole-disassembly.pdf) give the balance with both forces and a turning force, and credit Whitney.
- A wedge that holds itself: [NPTEL, lesson 16](https://archive.nptel.ac.in/content/storage2/courses/112105164/lec16.pdf). Cam handbooks limit the slope for the same reason, for example to 30° for a sliding follower ([UC3M, unit 8](https://ocw.uc3m.es/pluginfile.php/2605/mod_page/content/13/unit8_cams_design2.pdf)).
- That losses of machines in a row multiply is [textbook knowledge](https://en.wikipedia.org/wiki/Simple_machine).
- Forces that balance are necessary for rest and not sufficient. [Haas-Heger and others](https://arxiv.org/pdf/1905.00134) say so for grasps and report that deciding real stability is hard. That is why the theorems here say "can be held".

No earlier source was found for the exact condition with a load off the middle, for Theorem 3, or for a condition under which a whole puzzle is free of jams. The search was short.
