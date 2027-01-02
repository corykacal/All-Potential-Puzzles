base='/mnt/project-files/handoff/open-questions/departure-travel/'
p=base+'research/departure/four_sphere_bypass.md'
s=open(p).read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:70]); s=s.replace(a,b)
r("the assumption cannot be dropped, and a version",
  "dropping the assumption is equivalent to the PL four-dimensional Poincaré conjecture, and a version")
r("from five on): written.","from five on): reviewed.")
r("unconditional in dimension five): written.","unconditional in dimension five): reviewed.")
r("invertible homotopy four-spheres): written.","invertible homotopy four-spheres): reviewed.")
r("* Nothing here is in Lean.","""* The exact algebra of the device over a cone and the connected sum calculation in Theorem 3: Lean-accepted, in [PushLift.lean](../../proofs/PushLift.lean). Continuity, limits and all statements about manifolds are outside Lean.

[The second reading](four_sphere_bypass_review.md) found the three results sound after small repairs to Step 2, Step 5 and Theorem 3, which are in the text below. It also gives a second proof of Step 1.""")
r("""The circle step alone is the known fact $\\Sigma\\times S^1\\cong S^4\\times S^1$, see for instance [Verjovsky, Corollary 17](https://arxiv.org/pdf/2612.09805).

Write $h=(h_1,h_2)$.""","""The circle step alone is the known fact $\\Sigma\\times S^1\\cong S^4\\times S^1$. The same argument is the proof of [Verjovsky, Corollary 17](https://arxiv.org/pdf/2612.09805), which is worded for particular manifolds. Nothing here is taken from that paper.

In the claim $D^2$ is a polygon. Carry it radially to the round disk, which is a semialgebraic change. Write $h=(h_1,h_2)$.""")
r("""Hence $\\Gamma$ lies in the interior of a ball. A homeomorphism of $\\Sigma$ that only changes $s$ shrinks $A$ into any neighborhood of $\\Gamma$. Its inverse carries the ball to a ball containing $A$. Use that ball in Step 1.""",
"""Hence $\\Gamma$ lies in the interior of a PL ball $B_1$. For $0<t<1$ star every simplex that meets both $\\Gamma$ and $T$ at an interior point with $s=t$, in order of decreasing dimension. In the resulting subdivision no simplex meets both $\\Gamma$ and $T$, so $\\{s\\ge t\\}$ is exactly the union of the simplices spanned by vertices of $\\Gamma$ and starring points. The subdivisions for two values of $t$ are isomorphic by matching the starring points. This isomorphism is a PL homeomorphism of $\\Sigma$ that carries $\\{s\\ge1/2\\}$ to $\\{s\\ge1-\\varepsilon\\}$. For small $\\varepsilon$ the latter lies in $B_1$. The inverse carries $B_1$ to a PL ball that contains $A$. Use that ball in Step 1. (Changing $s$ alone along the join lines is semialgebraic but not PL, and Step 1 needs a PL ball.)""")
r("""First let $K$ have no boundary ridges. Remove""","""Replace each neighborhood by its part $\\rho\\le1/2$ and rescale $\\rho$. The neighborhoods are then disjoint from $D$: a point of $S_i\\times C\\Sigma_i$ with $\\rho<1$ has the local homology of a $d$-manifold, an interior point of a boundary ridge has none in degree $d$, and $D$ is the closure of such points. Use one small $b$ for all $\\Sigma_i$.

First let $K$ have no boundary ridges. Remove""")
r("on each of which the path stays in one $S_i\\times\\{\\rho<1\\}$. On these","on each of which the path stays in one $S_i\\times\\{\\rho<1\\}$, with the visits to $S$ in their interiors relative to the clock. On these")
r("Its boundary $S^3$ also bounds the closure of the complement. Cap both sides","Its boundary $S^3$ also bounds the closure of the complement. This closure is a connected PL manifold: it is connected by Alexander duality, and at a boundary point the link of $\\partial L$ is a PL two-sphere in a three-sphere, which bounds a ball on each side by Alexander's theorem. Cap both sides")
r("| Source dimension $d+1$ with a section, boundary ridges and a nonstandard interior link | Not settled. Theorem 1 gives $d+9$ |",
  "| Source dimension $d+1$ with a section, boundary ridges and a nonstandard interior link | Not settled. Theorem 1 gives $d+9$ for its targets |")
i=s.index("SPC4 should be treated as open."); j=s.index("## What was checked by program")
s=s[:i]+"""No proof in this note depends on whether SPC4 is true. In December 2026 manuscripts were posted that claim it is false. One of them also claims homotopy four-spheres that have no inverse under connected sum. [Verjovsky](https://arxiv.org/pdf/2612.09805) derives consequences of that one and knew of no published independent verification on December 6, 2026. A separate Lean proof of the bare statement that the smooth conjecture fails in dimension four is [reported to build without gaps](https://isitsolved.com/lean/receipts/d02985e9d68f) and to [pass a comparison with its intended statement](https://web.stanford.edu/~qren18/blog/s4pc/2026-12-05-initial-thoughts.html). The second report also says that the manuscript with the claim on inverses remains unverified. These are second-hand reports. Neither the manuscripts nor that Lean proof were read for this note.

If SPC4 fails, then for every $d\\ge5$ some target without boundary ridges satisfies the link conditions and has no source of dimension $d$ with a section, while Corollary 2 is unaffected. If some homotopy four-sphere is not invertible, then some cone in Theorem 3 needs source dimension six.

"""+s[j:]
r("This tests Steps 2 to 4 only where $\\Sigma$ is standard. It says nothing about Step 1.","""[A separate test](../../lab/test_push_twist.py) shares no code with it and uses an $h$ that is far from the identity over a small cap. It checks the bundle off the tip, the section, joins with both ends prescribed, and tip lifts whose references lie on the boundary of $E$, with errors below $10^{-10}$. Run `python3 -B lab/test_push_twist.py`, about seven seconds, with numpy. Both programs test Steps 2 to 4 only where $\\Sigma$ is standard. They say nothing about Step 1.""")
r("## Sources\n","""## Open steps

* Dimension six and above in general. The missing piece is a family of controls on the device over a five-dimensional link with one nonstandard point, as described above.
* The least source dimension for the suspension of a nonstandard four-sphere lies between 6 and 12. Replacing the disk $D^2$ by an interval does not work with a semialgebraic reading, as explained in [the second reading](four_sphere_bypass_review.md#what-was-tried-beyond-the-note).
* Whether source dimension $d+1$ suffices with boundary ridges and a nonstandard interior link.

## Sources
""")
r("Corollary 17 for the product with a circle, Remarks 3 and 13 for invertibility.","Corollary 17 for the product with a circle, Remarks 3 and 13 for invertibility. Background only, no proof here uses it.")
assert '—' not in s
open(p,'w').write(s)
import shutil
w='/root/work/review_four_sphere/'
shutil.copyfile(w+'PushLift.lean',base+'proofs/PushLift.lean')
shutil.copyfile(w+'test_push_twist.py',base+'lab/test_push_twist.py')
