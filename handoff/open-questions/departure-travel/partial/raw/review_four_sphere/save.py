base='/mnt/project-files/handoff/open-questions/departure-travel/'
p=base+'research/departure/four_sphere_bypass.md'
s=open(p).read()
a="Replacing the disk $D^2$ by an interval does not work with a semialgebraic reading, as explained in"
assert s.count(a)==1
s=s.replace(a,"Replacing the disk plane by a line in this construction is impossible with a semialgebraic identification $h$, as shown in")
open(p,'w').write(s)
review=r'''> A second written check of the proof. Lean covers only the algebra named below.

# Review of [four_sphere_bypass](four_sphere_bypass.md)

In target dimension five the connectivity test on links alone decides whether a visible shape has a mechanism that can leave every hidden pose on time and has a standard setup for every reading. The note proves this by letting the hidden state have up to 14 dimensions. This review finds the argument sound after small repairs.

Status: Theorem 1, Corollary 2 and Theorem 3 of the note are reviewed. The algebra in [PushLift.lean](../../proofs/PushLift.lean) is Lean-accepted. The remark on a line in place of the disk plane and the remark on separating three-spheres below are written. The explanation of what stops the proof from dimension six on is unchecked.

## Verdict per step

| Step | Verdict | Reason |
| --- | --- | --- |
| Reduction of Corollary 2 to Theorem 1 | Holds | In dimension five links of faces of positive dimension have dimension at most three. If $v\notin D$ its link has no boundary ridge, since a boundary ridge of the link together with $v$ would be a boundary ridge of $K$ |
| Step 1, $S^4\times D^2\cong\Sigma\times D^2$ fixing a ball | Holds | The dimensions are 6 and 7, all pieces are contractible or have group $\mathbb Z$, and the two product structures on the side agree on $S^3\times[0,1]\times S^1$. A second proof is below |
| Radial extension of $h$ | Holds | $h$ carries $S^4\times S^1$ to $\Sigma\times S^1$, so $\lvert h_2\rvert=\lvert w\rvert$ for $\lvert w\rvert\ge1$ and $\lvert h_2\rvert\le1$ for $\lvert w\rvert\le1$. The round disk needs one word, now added |
| Step 2, the push $\psi_r$ and its limit $q$ | Holds | $\lvert\chi_r(s)-(2s-1)\rvert\le1/(2r)$ on $[1/2,1]$. Continuity at $s=0$ and $s=1$ holds because $\chi_r(s)=s/r$ and $1-\chi_r(s)=2(1-s)(1-1/(2r))$ there |
| Step 2, $A$ lies in a PL ball | Holds after a repair | The note moved points by changing $s$ alone. On a simplex the coordinates on $T$ are then multiplied by $(1-s/r)/(1-s)$, which is not linear, so the image of a PL ball need not be PL. Step 1 needs a PL ball. Repair 1 |
| Step 2, properties (a) and (b) | Hold | $\max(1,\lvert w\rvert)=\max(1,\lvert h_2\rvert)$ is `top_eq` in Lean |
| Step 3, $\Sigma$ as a hypersurface in $\mathbb R^5$ and the correction $\kappa$ | Holds | $x+\kappa=y+\tau\nu(y)$ projects to $y$. The Lipschitz constant is $1+b\,\mathrm{Lip}(\nu)$ |
| Step 4, trivial bundle off the tip | Holds | $\lvert w\rvert\le1$ means $\lvert w/\rho\rvert\le1/\rho$ with $1/\rho\ge1$. The bijection is `bundle` in Lean |
| Step 4, lifts near the tip | Holds | $\bar c=(1-\mu)c_0$ leaves room $b\mu$ at the boundary of the control ball. All bounds depend on $\rho$ and the reference alone, so infinitely many visits cause no problem |
| Step 4, both ends and section | Hold | Only finitely many components of the complement of $Z$ reach $\rho_0$. The section has $\lvert w'\rvert<1$ because $h$ maps the interior to the interior. Exact readings are `lift_reads` and `section_reads` in Lean |
| Step 5, gluing, open and closed source | Holds after a repair | Repair 2. Both pieces carry the same product structure for all $\rho>0$. The closed source is the boundary of $Y\times D^2$ up to a collar change |
| Step 5, boundary ridges | Holds | A face outside $D$ with a face in $D$ cannot lie in $S$, because $S$ is closed and misses $D$. So its link is a standard sphere, which is all that the section theorem needs near $D$ |
| Counts 69 and 76 | Hold | $3\cdot13-1+31$ and $3\cdot14-1+35$ |
| Theorem 3, part 1 | Holds | The five balls over $B_1$ are all glued with the same orientation, so the cover has total space $5DL\#Q_5=5(DL\#Q)\cong S^4$. The section lives over $DL\setminus\operatorname{int}B_2$, which contains the first half |
| Theorem 3, part 2 | Holds after a repair | Repair 3 |
| Theorem 3, part 3, and the least dimension six | Hold | $\Sigma\#(-\Sigma)\#Q\cong S^4$ for some $Q$ exactly when $\Sigma$ is invertible. This is `double_iff` in Lean. In $CL$ every vertex except the tip lies in $D$ and the tip link has boundary ridges, so the circle construction needs no hypothesis |
| First paragraph of the note | Corrected | It said that the hypothesis cannot be dropped at equal dimension. What is proved is that dropping it is equivalent to the PL four-dimensional Poincaré conjecture |

## Repairs in full

**Repair 1.** $T$ and $\Gamma$ are disjoint full subcomplexes of the barycentric subdivision and contain all its vertices. For $0<t<1$ star each simplex that meets both, in order of decreasing dimension, at an interior point with $s=t$. No simplex of the result meets both $T$ and $\Gamma$. Simplices spanned by vertices of $\Gamma$ and starring points lie in $s\ge t$, the others in $s\le t$. So $\{s\ge t\}$ is a subcomplex. Two values of $t$ give isomorphic subdivisions, hence a PL homeomorphism of $\Sigma$ carrying $\{s\ge1/2\}$ to $\{s\ge1-\varepsilon\}$. For small $\varepsilon$ this lies in the PL ball around $\Gamma$. Pull that ball back.

**Repair 2.** (i) The closed neighborhoods $S_i\times C\Sigma_i$ might touch $D$ along $\rho=1$, and then the profile $g_K$ would vanish there. Use the part $\rho\le1/2$. It misses $D$, since a point with $\rho<1$ has the local homology of a $d$-manifold and interior points of boundary ridges have none in degree $d$. (ii) The radius $b$ of the control ball depends on $\Sigma_i$. Take the smallest. (iii) The division times of the clock must have positive radius unless they are clock ends, so the visits to $S$ are put in the interiors of the chosen intervals.

**Repair 3.** Capping the complement of $L$ in $S^4$ needs that complement to be a PL manifold with boundary $S^3$. At a point of $\partial L$ the link of $\partial L$ is a PL two-sphere in the three-sphere link of $S^4$. By Alexander's theorem it bounds a PL ball on each side. So the closure of the complement is a PL manifold. It is connected because $L$ is contractible, by Alexander duality.

## A second proof of Step 1

The note names the relative s-cobordism argument as its weakest step. Here is an independent derivation from the absolute theorem.

*The circle.* $\Sigma$ bounds a contractible five-manifold $V$. Remove an open ball from the interior of $V$. What is left is an h-cobordism from $\Sigma$ to $S^4$. Its product with $S^1$ has dimension six and group $\mathbb Z$, whose Whitehead group is zero. The absolute theorem gives a diffeomorphism $f:\Sigma\times S^1\to S^4\times S^1$.

*Fixing a ball.* Let $p$ be the centre of $B$. After a reflection of $S^1$ the circle $f(p\times S^1)$ is homotopic to $p'\times S^1$. Homotopic circles in a five-manifold are isotopic. After a reflection of $S^4$ and by uniqueness of tubular neighborhoods, $f$ carries $B\times S^1$ to $B_0\times S^1$ by $(x,\theta)\mapsto(g_\theta x,\theta)$ with a loop $g$ in $SO(4)$. The group $\pi_1SO(4)$ has order two. If $g$ is not contractible, compose with $(u,\theta)\mapsto(\varrho_\theta u,\theta)$ for the nontrivial loop $\varrho$ of rotations of $S^4$ about $p'$. Now $g$ is contractible and an isotopy makes it constant. Restricting to the complements gives $W\times S^1\cong B'\times S^1$, equal to the identity on $S^3\times S^1$. Triangulate by Whitehead's theorem relative to the boundary.

*The disk.* Together with the identity on $S^3\times D^2$ this is a PL homeomorphism $\partial(B'\times D^2)\to\partial(W\times D^2)$. The first space is the boundary of a six-ball, so the second is a PL five-sphere. $W\times D^2$ is a contractible PL six-manifold with that boundary, so it is a PL six-ball by the h-cobordism theorem. Extend the homeomorphism of boundaries over the balls by coning. Add the identity on $B\times D^2$. ∎

The second half replaces the seven-dimensional relative theorem by a cone. Both proofs work for every PL ball $B$.

## The preprint mentioned in the note

No proof uses it, directly or through the paper that quotes it. The note cites that paper for the circle step, whose argument is general and is given in full, and for background on invertibility. The old sentence said only that the conjecture should be treated as open. That was incomplete, so the paragraph was rewritten. It now separates three things: the manuscripts, a separate Lean proof of the bare failure of the smooth conjecture that is reported to build and to match its statement, and the stronger claim on inverses, which is reported as unverified. All of this is known here only from reports. The Lean statement itself could not be opened.

If the bare failure is right, the equal-dimension rows of the table in the note describe statements that are false for some targets, and the theorem in dimension five becomes the only positive answer for those targets.

## What was tested by program

* The programs of the note run and pass.
* [test_push_twist.py](../../lab/test_push_twist.py) is independent. It uses an $h$ that is not the identity: over a cap around the centre of a triangle it turns $S^4$ and moves the disk, by up to about 0.7. On that cap $s$ stays below about 0.41. Round trips through the bundle, the section, joins between prescribed poses, and lifts from tip poses with $\lvert w_0\rvert=1$ or $\lvert c_0\rvert=b$ were exact within $10^{-10}$. In those lifts $\lvert c\rvert\le b$ and $\lvert c-c_0\rvert\le2b\mu$ held at every sampled time down to $2^{-44}$.

These programs use the standard sphere, so they cannot test Step 1.

## What was tried beyond the note

**A line in place of the disk plane.** From $V\times S^1\cong W\times S^1\times[0,1]$ the infinite cyclic cover gives a homeomorphism $S^4\times\mathbb R\to\Sigma\times\mathbb R$ that is the identity on $B\times\mathbb R$. Using $\psi$ with strength $\max(1,\lvert h_2\rvert)$ property (a) needs no norm rule. This would save a dimension. It fails because that homeomorphism is periodic and not semialgebraic at infinity. No other choice helps if $\Sigma$ is not standard. Suppose $S^4\times\mathbb R\to\Sigma\times\mathbb R$ is a semialgebraic homeomorphism. Add one point at an end on each side. This gives a semialgebraic homeomorphism between neighborhoods of the tips of the cones on $S^4$ and $\Sigma$. Semialgebraically homeomorphic polyhedra have the same PL links, by the theorem of Shiota and Yokoi used in [departure_limits.md](../universal/departure_limits.md). So $\Sigma\cong S^4$. This excludes a semialgebraic $h$ on a line. It does not exclude other devices of dimension less than 12.

**Invertible spheres and separating three-spheres.** Every invertible homotopy four-sphere is standard if and only if every PL three-sphere in $S^4$ bounds PL balls on both sides. Proof: if $\Sigma\#Q\cong S^4$, the separating three-sphere bounds the two punctured summands. If both are balls then $\Sigma$ is standard. Conversely a PL three-sphere in $S^4$ separates it into two manifolds by the link argument of Repair 3. Capping them gives $\Sigma_1\#\Sigma_2\cong S^4$. Both are simply connected with the homology of a sphere, so they are invertible homotopy four-spheres. If they are standard, the two sides are balls. So SPC4 is equivalent to invertibility of all homotopy four-spheres together with the PL Schoenflies statement in dimension four. This explains why the two rows of the note's table are different questions.

**Fewer than five controls.** A family of homeomorphisms with four parameters that corrects every small error at every point would trivialize the tangent microbundle of $\Sigma$. That bundle is not trivial, since the Euler characteristic is two. So five is the least number for controls of this kind. This is an observation with no full proof.

## Not checked

* The cited theorems were used as quoted. In the scan of Kervaire and Milnor the entries of the table for $n=4,5$ were not legible. The quotients of $\Theta_4$ and $\Theta_5$ by the spheres that bound parallelizable manifolds are listed as zero in their section 4, and these subgroups vanish too. A published wording of the relative s-cobordism theorem was not read. The second proof above does not need it.
* The main theorem of Iori and Piergallini was read and says what is claimed.
* The repository results used here were taken as given: the section theorem and its local model, the cone theorem with its branched cover form, the physical composition, and Shiota's theorem as cited in bridge_atlas.md.
* The section on dimension six describes an obstacle and proves no impossibility. Its statement that semialgebraic homeomorphisms near the identity fix nonstandard points is right. The rest was not checked.

## Open steps

1. Dimension six: find controls on the device over a five-dimensional link with one nonstandard point such that the limiting directions still follow every path.
2. Find the least source dimension, between 6 and 12, for the suspension of a nonstandard four-sphere.
3. Decide whether source dimension $d+1$ suffices with boundary ridges and a nonstandard interior link.
'''
assert '—' not in review
open(base+'research/departure/four_sphere_bypass_review.md','w').write(review)
p=base+'filing/four_sphere_bypass.md'
f=open(p).read()
def r(a,b,n=1):
    global f
    assert f.count(a)==n,(f.count(a),a[:60]); f=f.replace(a,b)
r("Files: research/departure/four_sphere_bypass.md, lab/tip_push.py, lab/test_tip_push.py. No Lean file, so no row for index/lean.csv.",
  "Files: research/departure/four_sphere_bypass.md, research/departure/four_sphere_bypass_review.md, lab/tip_push.py, lab/test_tip_push.py, lab/test_push_twist.py, proofs/PushLift.lean.")
r("- status: written","- status: reviewed",2)
r("- where: research/departure/four_sphere_bypass.md; lab/tip_push.py","- where: research/departure/four_sphere_bypass.md; research/departure/four_sphere_bypass_review.md; lab/tip_push.py; proofs/PushLift.lean `bundle` `lift_reads` `section_reads`")
r("""### invertible_spheres
- status: reviewed
- where: research/departure/four_sphere_bypass.md
""","""### invertible_spheres
- status: reviewed
- where: research/departure/four_sphere_bypass.md; research/departure/four_sphere_bypass_review.md; proofs/PushLift.lean `double_iff`
""")
r("Single paths only, not families. No second reading and nothing in Lean.","Single paths only, not families. Lean covers only the exact algebra of the cone device.")
r("Uses the published five-fold branched covers of the four-sphere. No second reading and nothing in Lean.","Uses the published five-fold branched covers of the four-sphere. Lean covers only the connected sum calculation.")
r("## index/known.md, section","""## index/lean.csv

PushLift,bundle lift_reads section_reads double_iff,Off the tip the corrected reading of the cone device is a bijection with exact lifts and a section and a punctured sphere has an invertible double exactly when it is invertible,,D

## index/known.md, section""")
r("The second paper also discusses a December 2026 preprint claiming nonstandard four-spheres, which its author had not seen verified. No result here rests on that claim.","The second paper is background only. It discusses a December 2026 manuscript claiming nonstandard and noninvertible four-spheres. A separate Lean proof that the smooth conjecture fails in dimension four is reported to build. Neither was read and no result here rests on them.")
r("## Small changes in existing notes\n","""### line_in_place_of_disk
- tried: Save a dimension in the cone device by multiplying the nonstandard four-sphere by a line in place of a disk.
- why: A semialgebraic homeomorphism between the two products with a line would extend over the cone tips and make the four-sphere standard.
- where: research/departure/four_sphere_bypass_review.md
- instead: section_five. The disk allows a radial and hence semialgebraic extension.
- for: D

## Small changes in existing notes
""")
open(p,'w').write(f)
