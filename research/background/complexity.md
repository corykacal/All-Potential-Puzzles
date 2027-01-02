# What does it cost to discover or solve a puzzle?

**State the question, the family of inputs and the encoding before assigning a complexity class.** For example, [Ferry](../puzzles/ferry.md) has 66 departure packings, one viable departure and a 16-slide optimum. These are three results about one specified object. To make an asymptotic claim we would have to say which boards, inventories, berths and moves can vary.

This note separates published theorems, deductions from the [model contract](model_contract.md) and proposed extensions. The deductions concern ideal mathematical models. They do not certify a print or predict how long a person will play.

## 1. Choose a size measure

Let $N$ be the input length in bits. List the supplied data and what the algorithm must generate. A board given cell by cell, a rectangle given by binary dimensions and a program generating a board have very different sizes. An $O(WH)$ scan of a $W$ by $H$ rectangle can be exponential in the bit length of its two dimensions. Include coordinate precision, obstacle descriptions, controller tables, goal predicates and any costs or thresholds.

Use $V$ and $E$ for numbers of vertices and directed transitions in the **complete state graph for the mission**. These may be outputs of a modeling step. A graph with a million vertices supplied explicitly and the same graph described by twenty switches have different input costs. A fixed product with no variable instance has a constant mathematical answer. Reading an arbitrary proposed route for it still costs time in the length of that route.

| Question | Positive evidence | What remains to prove |
|---|---|---|
| Does a packing exist? | A placement with a checked coverage and collision test | Assembly order and extraction |
| Can this state reach a goal? | A legal walk, including relevant memory | Optimality |
| Can it finish within $K$ events? | A walk within budget | Whether a smaller budget suffices |
| Is $K$ optimal? | A matching walk and lower bound | Whether the model covers the physical motions |
| Can a player force success? | An observation-based policy covering every allowed outcome with a progress proof | Whether the stated cues and uncertainty match the device |
| How many solutions? | A counting argument with precisely defined objects and symmetries | Whether those objects correspond to different player experiences |
| Can a kit realize a class of mechanisms? | A general construction with an interface and a correctness proof | Resource growth, geometry and control fidelity |
| Does a good design exist in a family? | A candidate and evidence for every required property | Optimality over that family or novelty outside it |

## 2. A graph on the table and a graph behind a mechanism

For an adjacency list and unit costs, breadth-first search finds a shortest walk or exhausts the reachable set in $O(V+E)$ time and $O(V)$ auxiliary words. A closed set containing the start and no goal proves impossibility. A potential $d$ with $d(g)=0$ at every goal and $d(u)\le c(u,v)+d(v)$ on every allowed edge gives a lower bound $d(s)$ by summing along a walk. A witness at that cost proves optimality. Check all relevant edges or prove the inequality for a whole class of moves. A list of successful moves alone gives no lower bound.

For nonnegative integer weights use a weighted shortest-path algorithm. Dijkstra's algorithm with a binary heap takes $O((V+E)\log(2+V))$ comparisons and heap operations. The bit cost of arithmetic also depends on the weights. With zero-cost cycles there can be infinitely many minimum-cost walks. Decide whether to collapse silent motion or count only specific events before reporting a count.

For an implicit mechanism suppose a complete state has at most $b=\operatorname{poly}(N)$ bits in a fixed-width code, and the start, goal and legality of a proposed transition can be checked in polynomial space. There are at most $2^b$ states. For ordinary reachability a shortest witness can be simple in **complete states**, hence has fewer than $2^b$ moves. Guess one successor at a time, retaining a state, a counter and checking workspace. [Savitch's theorem](https://www.sciencedirect.com/science/article/pii/S002200007080006X) gives deterministic polynomial space. This **PSPACE upper bound** gives neither a polynomial time bound nor a reason to store all visited states. For a PSPACE-hardness claim one must also reduce an appropriate hard family to the exact rules.

With polynomial-time step checks and polynomial-size action descriptions, a polynomial move limit gives an **NP** upper bound by direct replay. A unary limit is polynomial in its own encoding length. A binary limit can authorize exponentially many moves. A bound on paid events alone may also leave an unlimited number of free actions between events. Either supply a short normalization argument or account for the free actions separately.

Published distinctions worth carrying into new designs include the following.

- On a square board with labeled unit tiles and one hole, arbitrary reachability has a polynomial parity test. Deciding whether a target can be reached within $K$ slides is NP-complete as board size varies. See [Demaine and Rudoy, introduction and reduction](https://erikdemaine.org/papers/FifteenPuzzle_TCS/paper.pdf).
- On a growing square board with one vacancy, horizontal-only, vertical-only and fixed unit blocks, moving a designated block to the left edge is PSPACE-complete. See [1 × 1 Rush Hour with Fixed Blocks](https://erikdemaine.org/papers/RushHour_FUN2020/paper.pdf). [Hearn and Demaine, §4.1](https://erikdemaine.org/papers/NCL_TCS/paper.pdf#page=11) also prove PSPACE-hardness for moving a specified block among dominoes. Ferry has different pieces, vacancies and a different goal. These citations provide no hardness proof for Ferry.
- An agent pushing one movable unit block at a time on a grid gives the PSPACE-complete Push-1 problem. Two useful proof methods are [DeStefano and Liang's automated verification of local behavior](https://arxiv.org/abs/2508.17602) and [the MIT Hardness Group and coauthors' checkable constructions](https://arxiv.org/abs/2508.19759). A transferable idea is to test all externally observable traversals of a component, including failed attempts that alter its internal state.

## 3. Growth in this project

### Synchronized profiles

For $n$ expanded profiles with $L_i$ unit edges, let $v_i(h)$ count occurrences of height $h$ and $c_i(h)$ count crossings of the band from $h$ to $h+1$ in either direction. The numbers of joint vertices and undirected edges **before restricting to the start component** are

$$
V_{\rm all}=\sum_{h=0}^H\prod_i v_i(h),\qquad
E_{\rm all}=\sum_{h=0}^{H-1}\prod_i c_i(h).
$$

Each vertex is a choice of occurrences and each edge is a choice of local band crossings. The reachable component can be smaller. At a state there are at most $2^n$ candidate tuples of neighboring indices. Enumerating these naively costs $O(n2^n)$ per state with direct array access. For fixed $n$ both the graph size and this search are polynomial in expanded word length. Binary turn heights can make explicit expansion expensive.

For the plain bounded profiles escape existence follows from the parity argument in [height bounds](../travel/height_bounds.md). There is no need to enumerate the graph to answer that yes/no question on validated inputs. With strict endpoints, fixed $H$ and $M$ total bends, the same note bounds a shortest escape by $O_H((M+1)^{\lfloor(H-1)/2\rfloor})$. This gives polynomial-length witnesses for the ordinary unit-event threshold question at fixed $H$ with explicitly listed turns. Even a very large graph can have such witnesses.

When $H=2n+1$, three runs per nested track force $2\cdot3^n-1$ events. The turning heights need $O(n\log(2+n))$ bits as explicit binary lists. The exponential is in **track count**. The minimum itself needs only $O(n)$ bits. The recursion describing the repeated forward and reverse passes, plus the forced-passage argument, certifies this family without printing the route. An expanded route still takes at least one output operation per event.

### Discovery cost

For a catalogue of $C$ candidates, selecting $n$ distinct tracks without order gives $\binom Cn$ combinations before further equivalences. The [track census](../tracks/track_census.md) gives $C=37,n=3$ at height 5 with up to four bends, hence 7,770 sets. A maximum over those sets needs coverage or a bound excluding better candidates. The independent capped proof of 45 in [height bounds](../travel/height_bounds.md) supplies such a bound even without the distinctness restriction. Changing the cap to a total of twelve bends with no individual limit permits 65.

For $r$ rails and $s$ sectors in [the original frame search](../../search.py), there are $(2r-1)s$ candidate openings and $(r-1)s+1$ cuts per candidate. The subset loop alone visits the corresponding binomial coefficient. A symmetry filter applied after generating each subset saves downstream work. Report the visited count, retained count and per-candidate verification cost separately.

## 4. Counting and compact evidence

**#P** counts polynomial-length certificates accepted by a polynomial-time verifier, with a fixed unambiguous encoding of the objects to be counted. For finite lattice regions supplied cell by cell, [Pak and Yang, Theorems 1.1 and 1.2](https://www.math.ucla.edu/~pak/papers/yang-short10.pdf) give a fixed finite tileset of translated rectangles for which existence is NP-complete and counting tilings is #P-complete. A fixed tileset still permits a growing input region. A one-of-each inventory with flips requires its own analysis.

All shortest **unit-cost** walks in an explicit graph can be counted by propagating totals along edges that increase distance from the source by one. Every shortest walk uses such edges. This takes $O(V+E)$ additions and graph visits, with additional bit cost for large counts. Counting all simple source-to-target paths in general graphs is #P-complete under the reductions of [Valiant, problem 14](https://www.math.cmu.edu/~af1p/Teaching/MCC17/Papers/enumerate.pdf#page=4). These are different counting problems.

The [interaction experiment](../tracks/interaction_search.md) starts with 265 reachable position tuples and 303 undirected edges. Its four missions have optima 57, 75, 91 and 135. A seen-checkpoint bit at most doubles a finite state space. An unbounded word record needs a different analysis. The reported 2,304 joint optima count ordered tuple walks under the specified stopping rule. Counting every continuous finger motion or every parse tree of a cancellation proof would change the objects counted.

**A size test for future counters.** Imagine $2^p-1$ successive diamonds in a reversible track. Each diamond has two distinct intermediate positions between the same consecutive junctions. Encode a state by a $p$-bit junction number and a constant-size phase. The rules plus a unary width $p$ take $O(p)$ bits. Any shortest escape takes $2(2^p-1)$ events and there are $2^{2^p-1}$ shortest walks. The binary count alone takes $2^p$ bits. It cannot be a #P output under this succinct encoding because polynomially many witness bits permit only a count with polynomially many bits. This is an abstract test family. Its concise rule does not supply a small mechanical construction.

A compressed route is useful only if its semantics and verification costs are specified. For a PSPACE-complete family, a polynomial-size certificate checkable in polynomial time for every yes instance would imply NP = PSPACE. Family-specific recurrences can still work extremely well. See [Bäckström and Jonsson on compact plans](https://arxiv.org/abs/1401.5848).

## 5. A sharp boundary for crossing records

### One independent cancellation record

Take the explicit graph of [Tangles](../words/tangles.md). Each directed edge has a nonnegative integer cost and emits one signed letter or silence. Adjacent inverse letters cancel. The record does not guard the moves. A win requires an empty record at the target. There may be infinitely many records at one position.

The pair-table method has a polynomial version. Use one variable per ordered vertex pair. A proof for a pair is an empty walk, a silent edge, two neutral proofs concatenated, or one neutral proof wrapped by inverse edges. These rules are complete by the first cancellation of the first emitted letter. They implement a special case of [Barrett, Jacob and Marathe, §5.3](https://wwwmayr.in.tum.de/personen/jacob/Publications/regpath.pdf#page=9).

Choose a minimum-cost proof with the fewest nodes. No root-to-leaf branch can repeat a pair variable. Replacing the outer occurrence by the inner one would preserve its endpoints and neutrality, never increase cost and strictly reduce node count. Thus height at most $V^2$ suffices, counting variable nodes. Start with infinities. At round $j$ take the minimum over leaves and all rules whose children use the previous round's table. This covers precisely the proofs of height at most $j$. There are $O(V^3+E^2+V^2)$ rule checks per round, so $O(V^2(V^3+E^2))$ arithmetic operations suffice. Binary branching bounds the size of each represented proof by $2^{V^2}$ nodes. With maximum edge cost $W$, finite costs need $O(V^2+\log(2+W))$ bits. Backpointers to earlier rounds give an acyclic shared witness. Other orders of updating the table need their own runtime analysis.

[Afterimage](../words/tangles.md) illustrates the output gap. At depth $n$ the shortest expanded word costs $8\cdot 2^n-6$ letter crossings including exit. Its recursive witness and inverse-substitution lower bound avoid enumerating those events. Ambiguous concatenation rules are appropriate for taking minima. Summing their proof counts can count the same walk repeatedly.

### Two independent cancellation records

Here is a mathematical extension of the petal mechanism using [Mihailova's subgroup construction, reviewed by Bogopolski and Ventura, §1](https://arxiv.org/pdf/0810.0690#page=1). With **two separately reducing, unbounded records**, deciding whether both can be cleared together is undecidable in general, even for a fixed finite list of reversible petals and a variable exit word. No intermediate record tests are required.

Take a fixed finite group presentation $\langle X\mid R\rangle$ with undecidable word problem, whose existence is the Novikov–Boone theorem. Each record itself still uses only free cancellation. Write $1$ for the empty word. At a hub provide petals emitting $(x,x)$ for each generator $x$ and $(r,1)$ for each defining relator $r$. Reverse traversal emits the inverse pair. For input word $w$, the exit emits $(w^{-1},1)$ and checks both records. A private chain of edges can emit any fixed petal in individual letters. Turning back partway just undoes a prefix.

A win requires producing $(w,1)$ at the hub. Every petal has equal images in the presented group, so winning implies that $w$ represents the identity there. Conversely, every word representing that identity is a product of conjugates $t r^{\pm1} t^{-1}$ in the free group. A diagonal traversal for $(t,t)$, a signed relator petal and the reverse diagonal traversal produce exactly $(t r^{\pm1}t^{-1},1)$. Concatenation gives a win. A general decider would therefore decide the chosen word problem.

This boundary concerns simultaneous independent records. Two letters in one record, a record plus a checkpoint bit, and two fixed-capacity trays are different models. For $a$ generator names and cap $D$, one tray has at most $1+\sum_{j=1}^D 2a(2a-1)^{j-1}$ reduced contents for $a\ge1$. With both caps fixed the product with a finite graph is finite. Declare how overflow behaves and test each intermediate letter. Failure at one cap says nothing conclusive about larger caps.

## 6. Continuous motion, hidden state and universality

**Fit and motion.** [Abrahamsen, Miltzow and Seiferth](https://theoretics.episciences.org/13474) show that packing convex polygons of at most seven corners each into a square with translations and rotations is $\exists\mathbb R$-complete. This class concerns polynomial reductions to feasibility of existential real polynomial constraints. A floating-point placement can miss exact contacts. Path connectivity adds another requirement. [Canny's generalized movers result](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1988/6041.html) establishes PSPACE-completeness in the associated motion-planning model. Neither theorem assigns that complexity to Relay, a given CAD mesh, or dynamics with unspecified friction. For a real build check swept motion, excluded shortcuts and uncertainty as in [the wire projection](../puzzles/wire_projection.md).

**Guarantees.** With $V$ finite world states, up to $2^V-1$ nonempty beliefs may be needed for the [hidden-state model](hidden_state.md). A policy must cover every possible clue under the chosen outcome semantics. [Chatterjee et al., Theorem 2](https://research-explorer.ista.ac.at/download/3858/7872/2010_LPAR_Chatterjee.pdf#page=8) establish EXPTIME-completeness for sure reachability in their general partial-observation games. A single concealed but fixed choice can have much more structure. Check who chooses outcomes and whether success must be observed.

**Three meanings of universal.**

1. Every permitted start has a path to a goal. On an explicit graph a reverse search from the goals checks this. Different starts can require different actions.
2. Every input word has some accepting run. This is automaton language universality. It is PSPACE-complete even for certain partially ordered nondeterministic automata over a fixed nonunary alphabet, as shown by [Krötzsch, Masopust and Thomazo](https://arxiv.org/abs/1609.03460). The order of the quantifiers differs from existence of one online policy.
3. A kit can simulate every member of a specified class. Give port meanings, state correspondence, permitted wiring, scaling and an argument that no unintended traversal spoils the simulation. [Chung et al.'s formal simulation framework](https://arxiv.org/abs/2612.10147) studies closure and universality within such classes. Computational universality with unlimited memory is a further claim. For example, the [Turing Tumble construction](https://arxiv.org/abs/2110.09343) uses an infinitely long board and unlimited pieces. Every fixed finite-state board with effective rules has decidable reachability.

## 7. Designing a puzzle changes the quantifiers

Suppose the design description, move descriptions and lengths $L\le U$ are polynomially bounded in input size, every action costs one, and design validity, route legality and success can be checked in polynomial time. To ask for a design whose optimum lies in $[L,U]$, guess a valid design and a winning route of length at most $U$. Require that **every** route of length less than $L$ fails. This gives a $\Sigma_2^P$ upper bound through an existential block followed by a universal block. Requiring one solution and excluding every distinct alternative of polynomial length has a similar form. Unbounded alternatives, continuous tolerances or large implicit graphs require fresh arguments.

For an actual hardness precedent, [Demaine et al., The Fewest Clues Problem](https://erikdemaine.org/papers/FewestClues_TCS/) prove $\Sigma_2^P$-completeness for specific clue-design problems. That result does not classify this repository's generator. For a polynomial-bit design space with a polynomial-space verifier, enumerating designs sequentially and reusing the verifier's workspace gives a PSPACE upper bound, even if the candidate list is exponentially long.

### Evidence to retain for each claimed discovery

1. **Example.** Preserve the smallest reconstructable rules, start, goal, observations, cost and witness. Label any unverified fit or route.
2. **Instance theorem.** Add a checkable lower bound or obstruction. Record the precise object counted and test at least one intentionally broken candidate.
3. **Population theorem.** Give the complete parameter range, symmetry action, excluded cases, coverage argument and tie handling. Report samples as samples.
4. **Family theorem.** State the encoding and resource measured. Supply an algorithm and bound for membership, or a size-controlled reduction proving hardness. Exponential witness length alone establishes an output cost.
5. **Physical transfer.** Separately prove that the intended motions lift, that allowed physical motions respect the counted abstract events, and that required observations survive. Record tests under manufacturing variation independently. A tested prototype and a complexity theorem answer different questions.
