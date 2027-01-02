# One mechanism with independently chosen spaces of shortest solutions

Divide 21 visible switches into three groups of seven. Each group is a station. At a station all seven switches in its group are on and all others are off. To play, transfer from one station to another in as few flips as possible.

All 210 pairs of switches are legal. Every pair of stations has **14 flips** and **109,900,800 shortest orders**. Yet there are three different answers to the question “Can I transform this shortest solution into that one a swap at a time?”

| Transfer | Strategy groups | Space of monotone plays up to homotopy |
|---|---:|---|
| 1 to 2 | 1 | A point |
| 1 to 3 | 2 | A circle and a separate point |
| 2 to 3 | 3 | Two circles meeting at one point, plus two separate points |

The entire configuration space is contractible. Unrestricted detours erase all these distinctions. All 21 switches participate in transfers. These are properties of one fixed rule set with no change of clamp or hardware.

## Simultaneous realization theorem

Choose $m\ge3$ and a finite simplicial complex $W$ on $m$ vertices containing every edge, with each edge in at least one triangle. For **each unordered pair** $i,j$ choose any nonempty finite simplicial complex $L_{ij}$. These choices need no compatibility conditions. There is a single nonempty-face puzzle $K$ with the following properties.

1. The controls partition into $m$ equal groups $V_i$ of size $s$, with no unused controls. Any $s\ge 1+\max_{i<j}|V(L_{ij})|$ works.
2. Every pair of controls is allowed. Distance between any two legal states equals the number of differing controls. In particular every station transfer costs $2s$ flips.
3. The full configuration space is homotopy equivalent to $|W|$. In fact $K$ simplicially collapses onto $W$.
4. The space of **all monotone plays** from $V_i$ to $V_j$ is homotopy equivalent to $|L_{ij}|$. These paths change each coordinate only in its required direction. They include simultaneous motion and pauses. They are precisely the minimizers of summed visible travel in the unit cubical model between those stations.

Time reversal identifies the two directions of each mission. Every pair can have its own independently specified type. The claim concerns homotopy types, not equality of path lengths under other costs, and does not prescribe how optimizers for different pairs concatenate.

### Building the common part

Give each group a distinguished root $c_i$. Identify the roots with the vertices of $W$. Build a base $B$ by taking each face of $W$ and allowing **at most one** of its roots to expand into the whole corresponding group. Include all subsets. A face of $B$ can use nonroot switches of at most one group.

For each nonroot $v\in V_i$, every face containing $v$ remains legal after adding $c_i$. Thus it can be deleted by elementary collapses, pairing the faces containing $v$ but missing $c_i$ with their extensions by $c_i$ in decreasing order of size. This reduces $B$ to $W$.

Restrict to two groups. By the [equal-weight slice theorem](face_path_space.md), the space of monotone solutions is represented up to homotopy by the union of $\Delta_I\times\Delta_J$ for nonempty $I\subseteq V_i$, $J\subseteq V_j$ with $I\cup J$ allowed. The base supplies two contractible axes meeting in a single point,

$$
(\{c_i\}\times\Delta_{V_j})\ \cup\
(\Delta_{V_i}\times\{c_j\}).
$$

### Inserting an individual mission

Take $i<j$, write $a=c_i,b=c_j$, choose a nonroot $x\in V_i$ and place the vertices of $L_{ij}$ at distinct nonroot labels of $V_j$. Choose one of these labels $y_0$. Begin with the two-group restriction of $B$.

* For each face $F$ of the target allow $\{x\}\cup F$. In the slice this inserts a disjoint copy of the target in the row of $x$.
* Allow $\{x,b,y_0\}$. This joins one vertex of the copy to the axes by one interval. Disconnected components of the target stay separate.
* For each still missing pair $(z,y)$ with $z\in V_i$ and $y\in V_j$, allow $\{a,z,y\}$. In the slice each is a new leaf attached at $(a,y)$.

Include subsets. Call the result $K_{ij}$. The leaves collapse away. The axes contract to their point of attachment and the single connecting interval can be contracted. This gives exactly the requested homotopy type. The mixed-pair graph is now complete.

### Preserving the global space

Choose a third station $k$ with $\{i,j,k\}\in W$. Add to $B$ the entire cone on $K_{ij}$ with apex $c_k$. Do this independently for every pair.

A new face outside $B$ contains nonroots from both $i$ and $j$ and no nonroots from other groups. Thus no other pair's cone can supply it. Restriction to $V_i\cup V_j$ recovers precisely $K_{ij}$. In particular an outside switch cannot affect a shortest solution, since switching it on and off would cost extra.

Pair each new face $\sigma\in K_{ij}\setminus B$ with $\sigma\cup\{c_k\}$. Removing these pairs in decreasing order of $|\sigma|$ is an elementary collapse sequence. No other cone or base face contains $\sigma$, and its larger cofaces have gone. After all pairs are removed the base collapses to $W$. This proves both independence statements. The [distance formula](face_census.md) on a complete graph proves the distance assertion.

### Choosing the global type

Every **connected** finite simplicial homotopy type can be used if the number of stations may grow. First add each missing edge at graph distance two together with a filling triangle through a common neighbor. This is an elementary expansion and repetition gives a complete graph. Replace each vertex by two copies, allowing a face if its projection is allowed. The second copy can always be collapsed into the first. Now every edge is in a triangle when the original had at least two vertices. For a point use a full triangle instead. Further duplications permit any larger station count.

This gives an existence bound. The [station limits](face_atlas_limits.md) sharpen it and give an exact station count for graph types. The [three-station theorem](face_three.md) characterizes which global types work at three and gives a pair of puzzles whose every two-group rule agrees. A disconnected global space is excluded by complete pair compatibility.

## Equalizing the visible solution counts

For the example take $W$ to be a filled triangle and $s=7$. The three targets are a six-vertex path, a hollow triangle disjoint from a three-vertex path, and a complete four-vertex graph missing one edge together with two isolated vertices. No triangle is filled in these graphs. Each has six vertices and five edges. Their connected components and independent cycles differ.

Here is why matching face counts suffice in this example. In every two-group rule all mixed positions have just one member on at least one side. Every shortest order therefore passes exactly once through a pair $(z,y)$ of last old and first new members. Split the word at that pair. For fixed $z,y$ the number of prefixes is

$$
P(z,y)=\sum_{z\in S\subseteq V_i,\ S\cup\{y\}\in K} (s-|S|)!\,(|S|-1)!.
$$

Remove everything outside $S$, insert $y$, then remove everything except $z$. The reverse expression $Q(z,y)$ counts suffixes. The count is $\sum P(z,y)Q(z,y)$.

When every nonroot column is used, the only target-dependent terms are $Q(x,y)$ at nonroot $y$. At these cells $P(x,y)=(s-1)!$ for every $y$. Summed over the columns, the suffix contribution is

$$
(s-2)!+\sum_{\varnothing\ne F\in L_{ij}} |F|!\,(s-|F|)! .
$$

The first term comes from the single connection to the axes. Each face in the sum contributes once per possible first new member. Thus equal face counts by size give equal shortest counts. The [test](../../lab/test_face_atlas.py) independently runs breadth-first search over the full 1,951-position machine, checks these counts and recovers all three sets of Betti numbers by cell boundaries over the field of two elements.

## Physical interpretation and replay

The [generator](../../lab/face_atlas.py) accepts anchor facets, group size and one list of target facets per pair. Number stations from one and target vertices from one through $s-1$. A singleton face can specify an isolated vertex. Save or modify the example input to choose different targets. The summary and rules outputs enumerate faces and can be exponential in the sizes of the supplied facets. The faces output produces generating sets directly.

~~~console
python -B lab/face_atlas.py --mode input
python -B lab/face_atlas.py
python -B lab/face_atlas.py --mode rules --pair 2 3
python -B lab/face_atlas.py --mode moves --pair 2 3
python -B lab/test_face_atlas.py
~~~

The 21-switch example has 864 forbidden triples and three forbidden four-sets. The [translating compiler](face_lift.md) produces 42 bars and 889 plates. This is a large theoretical realization. The [path transfer argument](face_path_space.md) requires ideal guides and free helper motion. Registered visible endpoints differ by 14 strokes, so monotone visible realizations attain the 336 mm travel minimum. Actual handle effort, simultaneous hand access and manufacture are untested. The example is intended to test independent prescription of solution spaces, with mechanical size reduction left open.

## Nearest precedents and scope

[Ziemiański's Proposition 5.6](https://arxiv.org/pdf/1502.04498#page=9) already realizes arbitrary finite homotopy types for a directed path space. [Raussen](https://arxiv.org/abs/1812.09507) and [Ziemiański](https://arxiv.org/abs/1805.05061) study comparisons between directed path spaces for multiple source and target points. Here the direction of a switch is chosen by the mission. Optimal paths through a third station generally fail to be optimal between outer stations. The proposed result prescribes all unordered station pairs simultaneously in one reversible puzzle, while the whole complex collapses to an independently chosen anchor complex under the stated hypotheses. Historical priority remains open.
