# A fixed housing for all finitely presented group diagrams on a panel

Choose the finite set of travel settings **before** learning the groups, their maps or the challenges. The same three-dimensional housing then suffices for every diagram of finitely presented groups on those settings, as marked subgroups. Neither the geometry nor the readings need change between diagrams. What changes is the list of loops the player uses.

This distinction matters. A fixed group cannot be isomorphic to every group. It can contain faithful copies of them. Here we also require that raising limits carries each chosen copy into the next one by the specified homomorphism. The homomorphisms can kill elements, merge elements or fail to reach newly available ones.

## A universal projection diagram

Let $Q$ be any nonempty finite subset of the product of $r$ finite chains, with coordinatewise order. Use one translating solid of fixed orientation, contact allowed, fixed endpoints, and the uniform topology on continuous successful timed paths. All paths must respect the selected upper bounds on total variation in fixed projection directions. A letter is a based loop of these paths. A relation says that the loop obtained by concatenation contracts through successful paths while fixing the base path.

**Theorem.** There is one such experiment with at most nine fixed readings and $r$ adjustable readings for which the diagram of fundamental groups contains every commuting $Q$-diagram of finitely presented groups as a subdiagram. For $r\ge1$ the horizontal selector can reduce the total to $8+r$. For compatible assignments of letters at different settings, the same geometric loops can be used at every setting. All words, identities and exact orders on those letters are then preserved and reflected.

**Proof.** Fix a finitely presented group $U$ containing every finitely presented group. This uses [Higman's embedding theorem](https://doi.org/10.1098/rspa.1961.0132). In particular apply [Chiodo's uniform version, Theorem 2.2](https://arxiv.org/pdf/1107.1489#page=3) once to the recursively presented free product of all finite presentations on disjoint alphabets. Each factor injects by free-product normal form.

Use the following fixed diagram.
$$
D_p=\prod_{q\in Q,\ p\le q} U .
$$
The map for $p\le t$ forgets coordinates no longer present. Given a target diagram $(G_p,f_{pq})$, choose any injections $j_q:G_q\hookrightarrow U$. At request $p$ use
$$
I_p(x)_q=j_q(f_{pq}(x))\qquad(q\ge p).
$$
The coordinate $p$ itself witnesses injectivity. For $p\le t\le q$, $f_{tq} f_{pt}=f_{pq}$ proves naturality. This is the familiar product construction behind right adjoints to evaluation, compare [Holm and Jørgensen, Construction 3.6 and Theorem 3.7](https://arxiv.org/pdf/1604.01517#page=10) for quiver representations. We need no extension of homomorphisms out of a subgroup.

To build $D$, present $U^Q$ using a separate copy at each $q$ and commutation relations between generators of different copies. Start with all these generators and relations. For each factor $q$ and each axis, attach disks killing that factor's generators at the first axis level strictly above the corresponding entry of $q$, other coordinates at the bottom. Skip an axis with no such higher level. A factor survives at $p$ exactly when $p\le q$. The inclusions give the required projections on groups, all with the same base trajectory.

Use the [nine-reading presentation construction](group_axes.md#from-charges-to-marked-loops) with these disk births. Every generator loop is already available at the bottom. The [grade rows](../spaces/incidence_limits.md#the-graded-construction) test the $r$ coordinates. The optional [horizontal selector](../spaces/axis_births.md#making-the-horizontal-test-select-vertices) consumes one coordinate. This realizes the entire diagram without knowledge of the target subgroups.

### When one alphabet works throughout

For a letter with values $x_p\in G_p$ satisfying $f_{pq}(x_p)=x_q$, concatenate marked words for $j_q(x_q)$ in the separate factors at the bottom. At every $p$ its image in the surviving factors is precisely $I_p(x_p)$. In particular this preserves the meaning of every composite word, even when one cannot decide if the word is trivial. Every compatible family of elements of $D$ has a unique tuple in $U^Q$ obtained by taking the own coordinate at each setting.

If an arrow is not surjective, one common alphabet of compatible letters cannot generate the entire designated subgroup at both ends. The theorem then permits additional markings for the target. The embeddings are tests of equality of elements and group words. They make no assertion that subgroups are physically isolated subspaces or that arbitrary deformations stay among the marked words.

For example, the [partial word-order criterion](../spaces/loop_panel.md#the-general-criterion) assigns a presentation at each setting by imposing the accumulated power relations. Its generator letters are compatible. The same fixed housing realizes **every feasible finite table** at these settings by a choice of marked words. Producing candidate words from the accumulated presentations does not decide feasibility.

### Short codes for the changing letters

There is even a choice of fixed $U$ giving words of length linear in the description of a presentation and its named generator. Use a distinct binary string for every presentation-generator pair, by an unambiguous linear-size encoding. Let $H$ be the free product above and $a_w$ the element identified by a valid code $w$. In $H*F(b_0,b_1,c)$ form $u_w=w c w^{-1}$, reading the bits as the positive generators $b_0,b_1$. These conjugates freely generate a subgroup. In a reduced product, combine consecutive powers with the same code. Between different codes a nonidentity bit word separates the powers of $c$. The elements $u_w a_w$ are likewise free since projecting away $H$ gives the first family.

Form the [HNN extension](https://encyclopediaofmath.org/wiki/HNN-extension) identifying the two free bases by $t^{-1}u_wt=u_w a_w$. The base embeds. Eliminate every named generator using
$$
a_w=u_w^{-1}t^{-1}u_wt .
$$
The remaining countably many relations on four generators are recursively enumerable. Embed this one group into a finitely presented group by Higman's theorem. The four generator images have fixed finite lengths there. Each named generator therefore takes at most a constant times $4|w|+4$ letters in $U$. One letter of the final product presentation takes four marked legs. Costs for a tuple add over its coordinates. There is no linear bound here on the amount of work required to find a contraction.

## Which extra comparisons are harmless?

Let $P$ be a finite request poset, with a monotone placement $\rho:P\to Q$ that can tie requests. A realization of a target diagram means one subgroup embedding at each request, compatible along its arrows. At equal settings one may select different subgroups in the same ambient group.

**For a specified diagram**, at every $t\in Q$ take the group colimit $C_t$ of all $G_x$ with $\rho(x)\le t$. Concretely take their free product and equate each source generator with its image under every included arrow. This is a finite presentation, including the trivial group for an empty subsystem. The placement works exactly when all canonical maps
$$
G_p\longrightarrow C_{\rho(p)}
$$
are injective. Indeed any realization gives a compatible family of maps from the system below $\rho(p)$ into the ambient group there, hence factors through this colimit. Conversely the colimits themselves give a $Q$-diagram and embed in the fixed housing by the theorem. This is a criterion and need not be decidable.

**For every diagram**, the placement works exactly when
$$
z\le x,\quad z\le y,\quad \rho(x)\le\rho(y)
\quad\Longrightarrow\quad x\le y.
$$
For necessity, if the implication fails, give each request above $z$ but not above $x$ the group $\mathbb Z/2$. Give all others the trivial group. The nontrivial region is order convex, so identity maps within it and trivial maps elsewhere form a diagram. The same element from $z$ would vanish at $x$ and survive at $y$, impossible under the extra comparison.

For sufficiency, retract $C_{\rho(p)}$ to $G_p$ by the prescribed maps from $G_x$ when $x\le p$ and by trivial homomorphisms from all other included objects. Consider an arrow $x\le y$ included in this colimit. If $x\le p$ then $y,p$ share the predecessor $x$ and $\rho(y)\le\rho(p)$, forcing $y\le p$. If $x$ is outside the downset then so is $y$. This proves compatibility and supplies a left inverse to the canonical map.

Consequently the exact adjustable count for a universal placement is the least number of monotone rankings reversing every forbidden ordered pair in at least one ranking. Enumerate rankings and solve finite set cover. A common bottom forces ordinary order reflection, giving order dimension with zero axes allowed for a singleton. For a chain of $n$ requests, one unrestricted axis suffices and $n-1$ binary axes are necessary and sufficient. Two incomparable sources pointing to one common successor can tie below it on one axis. Two incomparable successors of one source require two axes. The distinction comes from which elements have a shared past. Compare [preserving a whole diagram by isomorphism](../spaces/diagram_cost.md#exact-dimension-by-extension).

## One test for all placements

One binary diagram already detects every violation of the shared-predecessor condition above. Give each request the same group of binary vectors, one coordinate per request $c$. The arrow $x\le y$ erases bit $c$ exactly when $c\not\le x$ and $c\le y$. Every other bit passes unchanged. These masks compose because an increasing chain enters each upper set at most once. In a forbidden triple $z,x,y$, the vector at $z$ supported just at $x$ disappears at $x$ and survives at $y$. The extra panel comparison cannot do that.

A direct construction handles every safe placement. For request $x$ and retained coordinate $t$, look for $p\ge x$ at rank $t$. At most one such $p$ exists by safety in both directions. Use $j_p f_{xp}$ there if it exists and the identity element otherwise. The candidates agree along each arrow on coordinates surviving it, by safety with that arrow's source as common predecessor. The own coordinate gives injectivity.

**If every compatible letter family must be realizable by a single global word, every new comparison is forbidden.** Use the same probe with the family for $c$ equal to the singleton bit $c$ at requests outside its upper set and zero inside. This is compatible. Any extra comparison from $x$ to $y$ would carry the zero value for $c=x$ to a nonzero value. Conversely, if the placement reflects the whole order, distinct requests have distinct ranks. Put each compatible value in its own coordinate as above, leaving unused coordinates at the identity. One word works everywhere.

[Lean](../../proofs/PanelRanks.lean) verifies both criteria, the direct embedding, the binary probe and the ranking requirements. The individual-diagram criterion uses supplied colimits and their universal properties. The ambient group must admit the component embeddings, including the binary group for the fixed probe. Existence of finite presentations, the geometric realization and the search implementation remain external.

## Verification and a smaller working model

[Lean](../../proofs/UniversalPanel.lean) checks identity, multiplication, naturality, injectivity, reflection of powers and orders, the global tuple and simultaneous interpretation of words. The word construction uses a complete duplicate-free enumeration and generators spanning the common ambient group. The formal proof assumes the diagram laws and faithful maps into that group. The universal group, geometric construction, short-code argument and colimit criterion above are separate mathematical steps.

For finite groups there is an [explicit housing with a decision procedure](../words/fixed_v.md), including [compatible changes of codes](../words/fixed_v.md#keeping-old-loops-through-every-upgrade). For modules with group actions see the [higher homotopy extension](next_panel.md). The stronger existence results use embeddings whose finite presentations have not been compiled here.

The [compiler](../../lab/universal_panel.py) accepts a **supplied** finite presentation as the factor in place of $U$. It implements $9+r$ readings, with an $11+r$ option for better precision. It also computes optimal universal rankings for small inputs. We have not generated a presentation of the Higman universal group or its physical geometry. For a small concrete test, use the cyclic group of order twelve on a square of settings.

~~~python
from itertools import product
from lab.universal_panel import projection_panel

p = projection_panel(1, [(1,)*12], product(range(2), repeat=2))
w = p.encode({(0, 0): [1], (1, 0): [1]*4, (0, 1): [-1]*3})
v = p.encode({(1, 1): [1]*6})
assert p.kits[0, 0].model.n == 743
assert all(len(k.caps) == 11 for k in p.kits.values())
print(w, v)
~~~

| Setting | Factors left | Order of $w$ | Order of $v$ |
|---|---:|---:|---:|
| 00 | 4 | 12 | 2 |
| 10 | 2 | 3 | 2 |
| 01 | 2 | 4 | 2 |
| 11 | 1 | 1 | 2 |

These loops use exactly the same housing and caps. In each case compute the least common multiple of the surviving coordinate orders. [The tests](../../lab/test_universal_panel.py) decode the active disk words from the compiled travel limits, check that the marked legs pass at all four settings, and test the ranking algorithm on forks, chains and an impossible panel. Run **python -B lab/test_universal_panel.py** and **python -B lab/check_station.py**. These are model and formal results. No physical trials or historical priority claims are made.
