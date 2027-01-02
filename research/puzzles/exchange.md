# Exchange · one handle, three different solution spaces

Give the player six numbered controls. Start with **1, 2 and 3 high**. Finish with **4, 5 and 6 high**. At least one must stay high. A visible move changes one numbered control. A separate handle is clamped before play. Every pair of controls can be high together in all three settings.

| Clamp | Additional restriction | Visible states | Shortest moves | Shortest visible sequences | Topology of the ideal mechanism |
|---|---|---:|---:|---:|---|
| Bridge, 0 mm | If both groups are represented, at most two controls may be high | 23 | 6 | 36 | Eight circles joined at a point, up to homotopy |
| Shell, 12 mm | The six controls cannot all be high | 62 | 6 | 648 | A four-dimensional sphere, up to homotopy |
| Open, 24 mm | None | 63 | 6 | 684 | Contractible |

**Changing the clamp preserves every shortest distance between states available in both settings.** It changes the number of ways to achieve those distances, which loops can be undone and whether there is a higher-dimensional hole. No player has to imagine four-dimensional parts. The hole belongs to the space of possible configurations of pieces in a three-dimensional machine.

The [compiler](../../lab/exchange.py) specifies translating contacts, a layout and a playable motion program. The design assumes ideal guides. It has no print test, assembled housing or reliability data. The [independent checker](../../lab/test_exchange.py) reads the allowed visible settings back from the solids at each clamp position.

## Try it without a build

Use six counters and the stated rules. Flip every counter exactly once. The following orders meet the final condition.

| Order | Bridge | Shell | Open |
|---|---|---|---|
| 1, 2, 4, 3, 5, 6 | Yes | Yes | Yes |
| 4, 1, 5, 2, 6, 3 | No | Yes | Yes |
| 4, 5, 6, 1, 2, 3 | No | No | Yes |

The orders isolate the three modes even though the minimum six moves, all pairwise permissions and all common-state distances agree. The user of the actual mechanism must also reposition selector plates and unnumbered bars. Hidden operations are free only in this declared score. The three generated demonstrations require 37, 40 and 27 total motions respectively, including the six scored strokes. These totals are upper bounds for these demonstrations.

## Why those numbers are exact

Each bar must flip at least once. In six flips each changes exactly once. There are $6!=720$ orders. Exactly $3!3!=36$ remove all of the first group before adding any of the second. These visit the empty position. Another 36 first activate all of the second group and visit the full position. Thus Open has 684 shortest paths and Shell has 648. Bridge requires removing two, adding one from the other group, removing the remaining original one, and then adding the remaining two. Choose the order within the two groups independently. This gives $3!3!=36$.

To connect any two shared states remove the controls not needed at the finish and then add the new ones if the states intersect. Otherwise retain one old control until one new one is on. The two-control bridge is always legal, and all other intermediate nonempty subsets of either endpoint are legal. Either route takes exactly the number of differing bits. The [general count theorem](../spaces/face_census.md) proves 19 is the maximum possible ratio between any two downward-closed families on six controls with identical pair graphs, nonempty states and common reachable endpoints. These qualifications matter. Nothing here bounds arbitrary six-input devices with history or other move rules.

The open-mode arithmetic has a direct precedent. The [proof of Theorem 3.11 in the hypercube betweenness paper](https://arxiv.org/pdf/1403.4701#page=16) already counts shortest paths between complementary bit patterns and the subset passing through zero. The comparison with the sparse board, the global bound at fixed pair graph, and the mechanism realizing the three modes are the more specific results under investigation.

## Compiling the handle

Let $A=\{1,2,3\}$ and $B=\{4,5,6\}$. Build the [translating plates](../universal/triangle_selector.md). Each plate enforces a list of up to three signed conditions, at least one of which must be true. A minus sign asks for a low bar. The full construction has 17 bar rows, two of which are rigidly coupled as one handle, and 21 plate columns.

| Rows | Role |
|---|---|
| 1–6 | Scored bars |
| 7 and 8 | Two sensing rows on one clamped carriage |
| 9 and 10 | A and B flags |
| 11–13 | Three witnesses for the nonempty test |
| 14–17 | Four witnesses for the upper limit test |

Rows 7 and 8 are joined by a rigid web beyond the field of the plates. The other rows have their own independent end connections. Every appearance of either sensor is positive. Modify only those tip heights. For row 7 end the tip at 11 mm and for row 8 at 17 mm, measured from the same zero as the [plate geometry](../universal/triangle_selector.md). The bottom of the corresponding pad is $1+q$ where $q$ is the clamped displacement. The tips therefore clear at 10 and 16 mm respectively. Both still clear the top carrier whose lower surface is at least 20 mm. The three registered settings give the two logical readings $00,10,11$. At 12 mm the first reading is already high even though an ordinary bar there would be ambiguous. These two rows are read by their own geometry and never undergo a scored flip.

The following prescriptions give all plates. Use the [chain construction](../spaces/face_lift.md) for the two long lists.

1. Require at least one of $1,2,3,4,5,6$. This gives four plates.
2. Require at least one of $8,-1,-2,-3,-4,-5,-6$. This gives five plates. When row 8 is low, some scored bar must be low.
3. For each pair $i,j$ in A, require one of $-i,-j,9$. For each $k$ in B, require one of $-9,7,-k$. This gives six plates.
4. Exchange the roles of A and B and use flag 10 instead of 9. This gives six more plates.

With two A controls on, flag 9 must be high. With any B control on and row 7 low, flag 9 must be low. Both requirements can hold at once precisely when a mixed set does not contain two A controls. The opposite flag gives the symmetric condition. When row 7 is high both flags may always be high.

At 16 mm row and column pitch the center spans are 256 mm and 320 mm. These dimensions exclude the overshoot of plates, webs, guides and operating clearance. They are deliberately easy to audit. Choosing smaller dimensions or joining two control rows internally would require a new clearance check.

## Why the physical machine has the stated topology

The selector proof applies with a clamp held stationary. Substitute the two constant sensor readings first. A cleared sensor tip can always serve as a true corner and a blocked one imposes the same half-space as any low positive input. The convex-fiber proof is unchanged.

For the flags, consider any legal visible cube at a fixed clamp. Adding flag 9 splits its condition between the subcomplex with at most one A bar high and the subcomplex with the first sensor high or every B bar low. The largest active corner of the cube lies in at least one of these subcomplexes. That whole cube belongs to the same one by downward closure of these local predicates. Hence the [split collapse](../departure/face_fibers.md) applies. It applies to flag 10 by the identical argument even while flag 9 is present. The two long lists use the ordinary witnessed splits. This proves the topology claim for the whole guided configuration, rather than just the visible settings.

The registered graph also lifts. If a second bar in one group is about to rise, raise its flag first. If a bar drops that group below two, lower the flag afterward. In Bridge a group cannot gain a second active member while the other group is represented. At the required point in the stroke these flag changes are legal. The two long lists have independent witness bars and every legal single visible flip has a shared surviving witness on both sides. Unscored selector translations complete the lift. The threshold proof excludes a cheaper physical route counted by visible reports.

To compute the topology of the visible space use the [nonempty-face realization](../spaces/face_lift.md). Bridge gives two disjoint filled triangles and the nine edges joining their vertices. Contract each triangle to a point. The resulting graph has nine parallel edges joining two vertices. Shrink one edge of that graph to obtain eight circles joined at a point. Shell is the boundary of a five-simplex, homeomorphic to $S^4$. Open is the entire five-simplex. The handle must remain clamped. If it could rise during play, the player could move into a less restricted mode.

## Verification

~~~console
python -B lab/exchange.py audit
python -B lab/exchange.py layout
python -B lab/exchange.py bridge
python -B lab/exchange.py shell --toggles 4 1 5 2 6 3
python -B lab/exchange.py open
python -B -m unittest lab.test_exchange
~~~

The tests reconstruct the visible state sets by intersecting physical tip and pad profiles on the $2^{15}$ possible uncoupled bar settings at each clamp. Checking actual corners suffices for registered feasibility because a feasible selector must have at least one true input and any such corner is feasible. For each visible state the hidden settings are connected by elementary changes. Adjacent visible states share a hidden setting. The tests compare all distances on overlapping state sets and enumerate all 720 orders in each mode, generating a lift for every successful one. Separately they check the entire swept tip and pad prisms of each move in the three demonstrations.

The [Lean certificate](../../proofs/Exchange.lean) starts from the three visible rules, allows repeated toggles and checks both endpoints. `Exchange.shortest` proves six moves are necessary and sufficient. `Exchange.census` proves a duplicate-free list contains every shortest solution and only shortest solutions, with lengths 36, 648 and 684 for the three lists. `Exchange.recurrence` justifies counting by the number of high controls in each group for every initial board, mode and number of moves. Run `lean -j1 proofs/Exchange.lean` with Lean 4.12. This certificate covers the six visible controls. The general upper bound, the contact geometry and the topology have separate mathematical arguments.

The physical design still leaves assembly, bearing play, friction, accidental tilt and human difficulty unresolved.
