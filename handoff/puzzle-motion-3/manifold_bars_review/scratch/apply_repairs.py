from pathlib import Path
src = Path('/home/user/lib/research/universal/manifold_bars.md').read_text()
out = src
changes = []
def rep(a, b):
    global out
    assert out.count(a) == 1, (out.count(a), a)
    out = out.replace(a, b); changes.append((a, b))
rep("A simple closed curve $c_A$ in $|R_{ij}|$ runs around $A$ inside its ranges.",
    "Let $W$ be the unbounded piece of the plane outside the closure of $A$. Its boundary is a finite plane graph in $\\partial A\\subseteq|R_{ij}|$, and every edge of it has $W$ on one side and $A$ on the other. This graph separates $A$ from $W$. A smallest part of it that still does so is a simple closed curve $c_A$, with $A$ inside. It lies in the closure of $A$, hence inside the ranges, and every edge of $c_A$ has $A$ on its inner side.")
rep("If $A_e\\neq A'_e$ lies inside that curve, then the curve around $A_e$ encloses a smaller area.",
    "If $A_e\\neq A'_e$ lies inside that curve, then so does the curve around $A_e$, since it lies in the closure of $A_e$. The two curves are different, because the inner side of a common edge would belong to both holes. So the curve around $A_e$ encloses a smaller area.")
rep("So five is the least number, with or without clearance.",
    "So five is the least number. This stays true for every shape of collision between two bars, with or without clearance, and when the surface is only a separate piece of the space or only its homotopy type is asked for ([second reading, Theorem A](manifold_bars_review.md#repair-2-five-bars-are-needed-for-every-shape-of-collision)).")
rep("From any pose move the halfway bars to 0 and then bring the other bars to 0 one at a time.",
    "From any pose move the halfway bars to the end $-1$ and then bring the other bars to $-1$ one at a time.")
rep("*(d) If $|P|$ only has the homotopy type of a closed d-manifold $M$, the same bound holds,",
    "*(d) If $|P|$, or a component of it, only has the homotopy type of a closed connected d-manifold $M$, the same bound holds,")
rep("Bar $i$ slides on its own straight track and has positions $0,1,\\dots,m_i$.",
    "Bar $i$ slides on its own straight track and has positions $0,1,\\dots,m_i$ with $m_i\\ge1$.")
rep("because $2|I|$ still bounds the number of straight bars involved.",
    "because $2|I|$ still bounds the number of straight bars involved. (For $k\\le c$ there is nothing to prove, since $c\\le(N+c)/2$.) Equality again gives only tori, so a wheel counts as two bars. A bar with only two positions counts nothing ([second reading, repair 3](manifold_bars_review.md#repair-3-wheels-count-twice-two-position-bars-count-nothing)).")
rep("All surfaces found are orientable. The checker below confirms the examples and does not repeat the search.",
    "All surfaces found are orientable. A second search with another program gave the same genera and the same least numbers for three positions on each bar, also for surfaces that are only a separate piece of the space. The checker below confirms the examples and does not repeat the search. With bars alone no closed surface of genus at least two has fewer than 15 positions in all. With two wheels and one bar, 11 positions and 38 poses are enough for genus two ([second reading](manifold_bars_review.md)).")
rep("Which closed surfaces without orientation occur? Four bars give none by Theorem 2.",
    "Which closed surfaces without orientation occur? Some do. Eight bars with three positions each have one of Euler characteristic $-24$ as their space of poses, and up to homotopy every genus from six on occurs ([second reading, Theorem B](manifold_bars_review.md#the-count-as-one-theorem)). Four bars give none by Theorem 2.")
rep("The searches above found no surface without orientation.",
    "The searches above with five bars found no surface without orientation. So the least number of bars lies between 5 and 8.")
rep("Theorem 1 is known mathematics in another language. Spaces of this kind and their groups go back to Davis.",
    "Theorem 1 is known mathematics in another language. Spaces of this kind and their groups go back to Davis. The surface of the ring of $n$ bars, with its genus, was found by [Servatius, Droms and Servatius](https://users.wpi.edu/~bservat/surface.pdf) in 1989 as a set of squares of the $n$-cube.")
rep("Theorem 2 answers a small part of the corresponding question for a fixed number of straight bars.",
    "Theorem 2 answers a small part of the corresponding question for a fixed number of straight bars. The number five belongs to straight tracks. By a theorem of Kuperberg every closed orientable surface except the sphere embeds in a product of two graphs ([Theorem 1.3 there](https://arxiv.org/pdf/0712.3470)), so two parts on branched tracks give every genus from one on.")
rep("The theorems are written proofs without a second reading.",
    "The theorems are written proofs. A [second reading](manifold_bars_review.md) confirmed them, and its repairs are included here.")
Path('/home/user/swarm/manifold_bars_review/patched/manifold_bars.md').write_text(out)
text = ["## (h) Every change in manifold_bars.md", "", "Each old text occurs exactly once. `patched/manifold_bars.md` has all of them applied.", ""]
for k, (a, b) in enumerate(changes, 1):
    text += ["%d. Old:" % k, "", "   > " + a, "", "   New:", "", "   > " + b, ""]
p = Path('/home/user/swarm/manifold_bars_review/INTEGRATE.md'); s = p.read_text()
if '## (h)' in s: s = s[:s.index('## (h)')]
p.write_text(s.rstrip('\n') + '\n\n' + '\n'.join(text))
print(len(changes), 'changes')
