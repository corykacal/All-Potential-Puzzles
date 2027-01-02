# When does one dial suffice?

A designer gives four challenges, specifies how solutions should merge as the limits rise, and asks for a minimum control panel. **Which feature of a solution do we preserve?** With finite component sets or binary homology there is an exact terminating search. With fundamental groups even the decision between one and two dials is undecidable. The latter holds with all four groups fixed, each requested map injective and the same first homology diagram for every instance.

## What the controls must do

Start with a nonempty finite partially ordered set $P$ of requests. At each request there is an object, at each increase a map, and every two ways up give the same map. Use one of these observations throughout.

* Components of the space of successful motions, as finite sets with functions. Optionally one component is pointed, represented by the same successful motion throughout.
* First homology of that space over a fixed prime field, as finite-dimensional vector spaces with linear maps.
* Fundamental groups at a common successful motion, specified by finite presentations and generator images. The input promises that the maps are well-defined and compose as required.

Each request sets $d$ scalar upper limits. At most $k$ ordered positions per limit may be imposed. Each requested increase must be nondecreasing in **every** coordinate. Ties and extra comparisons are allowed, with the setting controlling all behavior. Zero adjustable limits means the same experiment throughout. The price is $d$, excluding any number of permanent tests, stages and amount of precision. Independent experiments can share a panel if each position has a fixed increasing calibration for each device. Their observations are then specified separately.

A trial here is a timed translation of one fixed-orientation solid between fixed ends in its own fixed three-dimensional housing. A setting admits every collision-free trial within its projection travel limits, allowing contact. Paths carry the uniform topology. Increasing the limits includes every previously affordable motion. The requirement is natural isomorphism on the requested observations, allowing a change of labels at each request. There is no requirement on unrequested settings or on other features of the solution spaces.

## Exact dimension by extension

For $d$ ordered coordinates choose ranks $q_a$ at each request $a$, respecting its required increases. Write
$$
a\,R\,b\quad\Longleftrightarrow\quad q_a\le q_b
$$
coordinatewise. **The least possible number of controls is the smallest $d$ admitting such ranks for which every specified diagram extends to $R$.** The extension supplies all the missing maps simultaneously, in the same category as the input. It must preserve identities and every composition. Equivalently minimize the dimension of the quotient order of such a preorder containing $P$, where dimension counts chains in a product embedding, respecting the optional position bound. A singleton quotient costs zero.

**Necessity.** Rank the actual limits, retaining ties. Inclusions of affordable motion spaces at all comparisons of $R$ give all the required maps. Transport them along the given isomorphisms. This direction uses only monotone admission, so it also applies to much more general mechanisms.

**Sufficiency.** At equal ranks the two maps are inverse by composition. Pick one representative per rank tuple. The maps to those representatives give a natural isomorphism to the pullback from the quotient. There is a concrete realization for each observation on these distinct tuples.

1. For sets put a station at every element with its request as birth tuple. Join it to its image at every covering increase by a link born at the upper tuple. At a query every visible station connects to its image there and no path joins two different images. This is the [component construction](../universal/merger_slots.md). For pointed sets take a station for the distinguished element of the minimum, or adjoin a new least tuple with a singleton sent to the distinguished elements. Its constant representative supplies the common trial.
2. For groups apply the [graded presentation construction](../universal/loop_space.md#programming-changes-in-the-group). The same marked trial persists at every tuple.
3. For first homology put a loop on every basis element when its tuple appears. At the target of each cover impose a disk for each source basis vector identifying it with its image, a word with the indicated exponent sums. Use integer lifts over a finite prime field. Over the rationals clear denominators in each vector equation, including the source coefficient. In first homology a disk gives exactly this linear relation. At any query the target basis spans by elimination along covers. Mapping every earlier basis vector to its assigned image at the query is a left inverse, by commutativity. These identifications are natural.

The stable constructions use one adjustable reading for each rank coordinate and strict margins at every queried position. Empty sets use an impossible travel test when the entire record is empty. Constant experiments can freeze every reading. These arguments prove attainment in the ideal model. They give no uniform margin as the diagram grows.

This extends the [individual diagram criterion](bare_diagrams.md#a-criterion-for-an-individual-diagram) and [merger optimization](resource_dimension.md#the-exact-solver-for-arbitrary-merger-tables). The set extension test was already present there. Geometric realization of prime-field homology is also classical, see [Lesnick, Proposition 5.8 and §5.3](https://arxiv.org/pdf/1106.5305#page=21). Here the same control cost applies to different observations with direct realizations in a three-dimensional motion model.

## Exact finite search

One axis induces a weak total order. Enumerate all monotone rankings without skipped values using at most $\min(k,|P|)$ levels, or $|P|$ when unrestricted. Intersect the universal relation with these orders one axis at a time, breadth first. Store each resulting preorder just once. The future comparisons and extension test depend only on that relation. For a finite set or a finite prime field, enumerate legal maps on missing pairs and propagate identities and compositions after each choice. Any contradiction rejects that branch. Thus the first successful preorder has minimum cost. With two or more available positions, at most $|P|$ coordinates suffice by taking indicators of all principal upper sets, which recover $P$ exactly.

A pair of experiments can need more controls together than either needs alone. On a diamond with two outcomes at its bottom and one at the top, let the left intermediate merge both and the right preserve both. Exchange left and right for the second experiment. Each requires just one switch. Taken together they force both intermediate ranks incomparable, requiring two. One binary homology diagram can also do this by killing different basis vectors on the two sides, even though the intermediate dimensions agree.

## Four settings and one input word

**Theorem.** There is no algorithm to tell whether one adjustable upper limit realizes a specified fundamental group diagram. The inputs below have exactly four settings, four injections, two fixed groups and one varying generator image. Their exact minima are one or two with arbitrary dials, one or three with binary switches. All have identical integral first homology diagrams, costing one switch.

Fix a finitely presented group $G$ with undecidable word problem by the [Novikov–Boone theorem](../universal/loop_space.md#the-undecidable-question). Form the finitely presented group
$$
H=\mathbb Z\times(G*\langle u\rangle).
$$
Here $u$ generates a fresh infinite cyclic free factor. The first factor has generator $t$. Add only the commuting relations of $t$ with the other generators to the presentation of the free product. Given a word $w$ in $G$, put $z=wuw^{-1}u^{-1}$. By the normal form for a free product, $z=1$ exactly when $w=1$ in $G$. Indeed if $w$ is nontrivial these four syllables alternate between the factors without cancellation.

Use two bottom settings $A,B$ with group $\mathbb Z$, and two upper settings $C,D$ with group $H$. Request all four bottom-to-top maps, with no other strict comparisons. Three maps send $1$ to $t$ by the same inclusion $i$. The fourth, $B\to D$, sends $1$ to $tz$ by $j$. Projection to the first factor splits every map. None is onto. The endomorphism $f$ of $H$ dropping the second factor satisfies $fi=fj=i$.

* If $z=1$, identify the bottoms and identify the tops. The switch between them is necessary since the inclusion is not invertible.
* Otherwise neither comparison between $A$ and $B$ is possible. Composition into $C$ and injectivity of $i$ force the added map to be the identity, contradicting composition into $D$. A comparison $C\to D$ is impossible too, since it would have to postcompose $i$ to both $i$ and $j$. A comparison $D\to C$ works using $f$.
* Two dials suffice with tuples $(1,0),(0,1),(1,2),(2,1)$ in the order $A,B,C,D$. Two binary switches would force the incomparable bottom pair to occupy $10,01$ and both tops to be $11$. That implies the forbidden comparison. Three switches suffice with $100,010,111,110$, adding precisely $D\to C$.

Thus an optimizer would decide the word problem. The four requested maps are split injections, although extra maps are unrestricted homomorphisms. The obstruction even survives independent conjugation of the given generator images at the targets. The element $t$ is central and $tz$ cannot be conjugate to it when $z\ne1$. After abelianization the commutator disappears, leaving four identical inclusions, still noninvertible because $u$ survives. This proves the first homology assertion. The same holds after passage to any field.

Only the specified map word needs to grow. The realization may have arbitrarily many stages. This is a question about finding a minimum across possible realizations. The [fixed housing question](../universal/loop_space.md) instead varies a loop in one given device. Neither result makes an ordinary opening challenge undecidable.

## What Lean verifies

[FourSettings.lean](../../proofs/FourSettings.lean) verifies the comparison obstruction, sharp dimensions and the product specialization assuming the power laws. It also proves a more general alternative. For distinct functions with the common one injective, three switches suffice exactly when the return map exists. Otherwise four switches are necessary and sufficient. Indeed, without the return map the two tops must be incomparable. Each bottom has a private coordinate where it exceeds the other, and each top has a private coordinate where it exceeds the other. Neither upper distinction can use either lower coordinate since both tops dominate both bottoms. Four principal upper sets suffice. With the return map even a binary and a ternary control together work, using $(1,0),(0,1),(1,2),(1,1)$. The Lean verification does not include the free product, undecidability theorem, homology computation or physical realization.

## Replay and limits

~~~python
from lab.diagram_cost import diagram, minimum, housing
f = diagram('binary', [2, 1, 1, 0],
            {(0, 1): (1, 0), (0, 2): (0, 1), (1, 3): (0,), (2, 3): (0,)})
p = minimum(f, positions=2)
print(p.count, p.grades)
model, caps, radii, marks = housing(p)
~~~

The [solver](../../lab/diagram_cost.py) accepts finite sets, sets pointed at zero and binary spaces with map columns given as bit masks. For tied tuples it uses the last request as representative. Maps to this representative in the completed record translate local labels. The solver is exhaustive and intended for small inputs. Run **python -B lab/test_diagram_cost.py**. The [tests](../../lab/test_diagram_cost.py) recover the pointed components from actual bills, reduce both source loops against triangle boundaries at the intermediate settings, test position limits and check finite versions of the four-object obstruction. They do not run an undecidable test. No hardware tests or claim of historical priority.

For a proposed batch of comparisons, `extend(record, [(i, j), ...])` includes the original arrows and takes transitive closure. It returns a completed record or `None`. A required inverse is recovered directly by permutation reversal or binary elimination. Other choices are generated lazily. A regression test inverts a triangular 48-dimensional map without materializing the space of its possible columns.
