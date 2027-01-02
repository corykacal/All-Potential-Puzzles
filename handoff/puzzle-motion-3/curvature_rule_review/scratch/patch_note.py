p='/home/user/swarm/curvature_rule_review/research/curvature_rule.md'
s=open(p).read()
def rep(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a[:80])
    s=s.replace(a,b)
rep("The cause is a pair of gates that fit together again only after a loop has been walked twice.",
    "The cause is a pair of gates that fit together again only after a loop has been walked twice. No rule on fewer than seven switches has this second cause.")
rep("A list says which positions of two parts collide. A pose without collision is legal.",
    "No edge of a track leads from a position to itself. A track need not be connected. To connect it, add a position that collides with every position of some other part. A list says which positions of two parts collide. A pose without collision is legal.")
rep("If no wall separates two disjoint walls, some vertex is next to both.\n",
    "If no wall separates two disjoint walls, some vertex is next to both.\n\nThe statement on convex subcomplexes follows from medians. Any three vertices $a,b,c$ have a vertex $m$ that lies on shortest paths between each two of them. If $a\\in B\\cap C$, $b\\in A\\cap C$ and $c\\in A\\cap B$ for convex $A,B,C$, then $m$ lies in all three. For more sets $A_1,\\dots,A_k$ replace them by $A_1\\cap A_k,\\dots,A_{k-1}\\cap A_k$, which meet in pairs by the case of three, and use induction.\n")
rep("A cellular map between finite complexes with contractible point preimages is a homotopy equivalence, by [Cohen's theorem as stated in Barmak, Theorem 5.1](https://mate.dm.uba.ar/~jbarmak/thmafinal.pdf#page=7). $\\square$",
    "Number the positions of every track, with off before on for a switch, and cut each product of edges into simplices by increasing chains. Reading the switches forgets coordinates, so it is a simplicial map between finite simplicial complexes. Such a map is a homotopy equivalence when the preimage of every point is contractible, by [Cohen's theorem as stated in Barmak, Theorem 5.1](https://mate.dm.uba.ar/~jbarmak/thmafinal.pdf#page=7). $\\square$")
rep("**Proposition 3.** If all parts of an exact machine for $R$ have two positions, the hidden ones included, then $R$ is closed under majority and every switch has at most one wall in each piece of $X(R)$.",
    "**Proposition 3.** An exact machine for $R$ all of whose parts have two positions, the hidden ones included, exists exactly when $R$ is closed under majority. Then the $n$ switches alone are such a machine, and every switch has at most one wall in each piece of $X(R)$.")
rep("So switch $i$ can be changed along the whole walk, and both changes belong to one wall. $\\square$",
    "So switch $i$ can be changed along the whole walk, and both changes belong to one wall.\n\nConversely let $R$ be closed under majority. Let two switches collide at a pair of values that no setting in $R$ has. We show that a setting $v$ without collision is in $R$. More generally, for every set $S$ of switches some setting of $R$ agrees with $v$ on $S$. This holds for $|S|\\le2$. For larger $S$ leave out one of three switches of $S$ at a time. The majority of the three settings found agrees with $v$ on $S$. So the legal poses are the settings in $R$. $\\square$")
rep("So the two steps span a square, and the two walls cross there.\n",
    "So the two steps span a square, and the two walls cross there. Exclusive labels are different by (L1).\n")
rep("**Proof.** No power of $z$ other than 1 fixes a vertex. By [Haglund, Theorem 1.4]",
    "**Proof.** No power of $z$ other than 1 fixes a vertex, and no power exchanges the two sides of a wall. By [Haglund, Theorem 1.4]")
a=s.index("**Fewer switches.** Take a connected rule on four switches as base")
b=s.index("## Walls that cross and touch")
s=s[:a]+"""**Fewer switches.** Seven is the least number of switches for a double crossing, see [below](#seven-switches-are-needed). A complete search agrees in the simplest case. Take a connected rule on four switches as base, of which 42 classes have a loop, and add two gates, each open on a connected set in which every closed walk can be shrunk in the base. No double crossing arises.

"""+s[b:]
a=s.index("## Reproduce"); 
rev=open('/home/user/swarm/curvature_rule_review/research/curvature_rule_review.md').read()
i=rev.index("Let $R$ have no Borromean corner. For walls $H,K$ of $\\tilde X$"); j=rev.index("## 6. The example rebuilt")
sec=rev[i:j].rstrip()
sec=sec.replace("Walls that belong to the same switch are disjoint, and no vertex is next to two of them. By the remark in the proof of Proposition 9, Lemma 5 and steps 1 and 2 of Theorem 4 are true in $\\tilde X$ with the switch as label.",
 "Walls that belong to the same switch are disjoint, and no vertex is next to two of them. As in the last proof, Lemma 5 and steps 1 and 2 of Theorem 4 are true in $\\tilde X$ with the switch as label.")
assert "As in the last proof" in sec
s=s[:a]+"## Seven switches are needed\n\n**A rule without a Borromean corner on at most six switches has no double crossing.** The proof first finds two walls that touch, then a board between four walls, and then shows that the way back from the board does not fit into four further switches.\n\n"+sec+"\n\n"+s[a:]
rep("python -B lab/test_curvature_rule.py\n~~~","python -B lab/test_curvature_rule.py\npython -B lab/curvature_rule_review.py\npython -B lab/test_curvature_rule_review.py\n~~~")
rep("It repeats the search over all bases on four switches and tests the ring with seven places. It takes a few seconds.",
    "It repeats the search over all bases on four switches and tests the ring with seven places. It takes a few seconds. The last two commands rebuild the rule on seven switches from the picture of the board and look for the way back in Theorem 11, which ends after five partial paths.")
rep("The other theorems and propositions are proved here from the cited facts about CAT(0) cube complexes, and the proofs have not been reviewed.",
    "The other theorems and propositions are proved here from the cited facts about CAT(0) cube complexes. A [second reading](curvature_rule_review.md) found them right after small repairs, which are included. Lemma 10, Theorem 11 and the second half of Proposition 3 were added by that reading and have not been read again.")
rep("Two questions are open. Is there a rule on five or six switches with a hidden loop that no Borromean corner explains? Does every rule whose complex is special have a machine without hidden loops?",
    "Two questions are open. Is there a rule on five or six switches with a hidden loop that no Borromean corner explains? By Theorem 11 it would need a cause other than a double crossing. Does every rule whose complex is special have a machine without hidden loops?")
rep("The Helly property is stated in [Hagen, Remark 2.4](https://arxiv.org/pdf/2005.09536).",
    "The Helly property is mentioned in [Hagen, Remark 2.4](https://arxiv.org/pdf/2005.09536). The second half of Proposition 3 is the theorem of Baker and Pixley for two values.")
open(p,'w').write(s)
