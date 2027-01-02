# What can a player deduce from the pieces?

In [Ferry](../puzzles/ferry.md), 66 packings fit at departure. Only one allows the key to reach its destination under the slide rules. That departure has five shortest move sequences. All three counts can be correct. They count different things.

**Decide what counts as an answer first.** A designer might seek a unique packing, a unique packing from which assembly can be completed, a unique strategy, or just one forced first move. This note gives ways to ask those questions, design clues backward from a target, and check what a player can actually infer. The procedures are research proposals. No general constraint solver, clue generator or human difficulty model is implemented here.

## A worked discovery · two seams reveal a lock

[False Twin](../puzzles/false_twin.md) has four fixed-frame, unlabeled packings of four identical solids. Two are rotations of a packing A that can be separated into pairs. The other two represent the isolated packing B. Suppose the player has the shape of the piece and a covered description of an unknown exact packing. They can ask whether two specified cells belong to the same solid. **How many such questions suffice to determine whether it is A or B?**

This is a deduction problem about possible arrangements. All four arrangements are candidates. Telling the player that the object was assembled from separate, perfectly rigid pieces would already exclude B. A covered model, a diagram of a hypothetical packing or a fabricated-in-place object can present a different information problem.

Use cell number \(x+4y+16z\) with coordinates starting at zero. Use the four strings in [the packing census](../puzzles/false_twin.md#the-two-packings) in their listed order. Read 1 for same piece and 0 for a seam.

| Packing | Cells 0 and 4 | Cells 2 and 3 | Test results differ |
|---|---:|---:|---:|
| A, first orientation | 1 | 0 | Yes |
| A, second orientation | 0 | 1 | Yes |
| B, first orientation | 1 | 1 | No |
| B, second orientation | 0 | 0 | No |

Both tests concern adjacent cells on the same outer face. A player can identify the class by comparing the two answers, even without identifying the individual solids.

**Proof that one question cannot suffice.** Partition the 32 cells into two fixed regions U and V. Each row below is a row of four cells.

    z = 0    z = 1
    UVVV     UUUV
    UVUU     VVUV
    UUVU     VUVV
    VVVU     VUUU

Each region consists of two whole pieces in every packing. This can be checked directly in the four strings. Compare partitions of the cells, ignoring the digits used as piece names. In U, the first A agrees with the first B and the second A agrees with the second B. In V, the first A agrees with the second B and the second A agrees with the first B. The four covers realize all four combinations of these two local choices.

A pair across the regions always belongs to different pieces. A pair inside a region has exactly the same answer on some A and some B, whichever local choice occurs. Even an arbitrary inspection confined to one region's unlabeled partition cannot identify the class. The two questions above therefore attain the minimum. A device that compares both seams at once would change the allowed question.

**A search worth trying.** Given a family of packings, connect cells that can belong to the same piece in at least one packing. Every connected component is a union of whole pieces in every packing. Check which combinations of local partitions occur jointly. Then label each packing by a separately verified mechanical property, such as whether a pair can leave. Search for properties that vary globally but remain ambiguous under every single local inspection. Independence of the regions must be checked. Shared inventory or hand constraints can prevent combining otherwise legal local choices.

## A common logical description

Let \(F_d(x,w)\) mean that design \(d\) admits candidate answer \(x\) with evidence \(w\). The design includes the player rules and givens. For example, \(x\) might specify a starting layout and \(w\) a legal insertion sequence. The answer set is

\[
X_d=\{x\mid \exists w\ F_d(x,w)\}.
\]

If physical answers are equivalent under a symmetry, specify a map \(\pi\) to a representative or to the property being asked for. Count distinct \(\pi(x)\). A symmetry of the empty box may move a marked berth, exchange a visible face with a hidden one or reverse a piece's handedness. Only discard distinctions that preserve the question.

| Question | What settles it |
|---|---|
| Is there a solution? | One checked assignment and its evidence. |
| Is the answer unique? | A witness plus a proof that no different answer has any witness. |
| Is a particular fact forced? | Check consistency first, then rule out every solution violating the fact. An inconsistent puzzle would otherwise imply everything. |
| Can players deduce the answer under the permitted rules? | A replayable inference sequence using only granted facts and permitted operations. |
| How many answers exist? | Count distinct answers after projection and any declared symmetry reduction. |
| How should a random puzzle be drawn? | Specify a population and distribution, then justify the sampler against them. |

For a unique optimum, first prove the optimal cost. Restrict the query to solutions attaining it and test uniqueness there. To count optimal routes, retain the action sequences as answers. Allowing uncharged waits or loops can make the number of routes infinite even when the number of final states is finite.

## Three complementary representations

### Finite domains and constraint propagation

A constraint satisfaction problem assigns a domain of possible values to each variable and gives relations on groups of variables. A tray can use one variable per piece, with its possible placements as values. Two pieces may take a pair of placements only if they do not overlap. Face rules, required contacts and an available tool can each add relations.

[Mackworth's consistency algorithms](https://www.cs.ubc.ca/~mack/Publications/AI77.pdf) remove unsupported choices. For a binary constraint, a value needs at least one compatible value in the other domain. The supporting values chosen for different constraints may be mutually inconsistent.

For instance, three binary switches start with domains \(\{0,1\}\). Require \(x\ne y\), \(y\ne z\), and forbid \(x=z=0\). Every individual value has support across each incident constraint. Pairwise propagation stops. Yet the first two relations force \(x=z\), so the only solution is \(101\). A solver allowed to combine two relations can take a step that a solver restricted to pairwise support cannot.

The choice of representation changes visible deductions. If two pins each fit only sockets 1 or 2 and a third fits 1, 2 or 3, the third must use 3 when all pins require distinct sockets. Pairwise inequalities alone leave all its choices locally supported. [Régin's matching method](https://cdn.aaai.org/AAAI/1994/AAAI94-055.pdf) can enforce support for an entire all-different constraint at once. Equivalent final solutions can come with substantially different inference rules.

### Exact cover and reversible search

Create one row per legal oriented placement. Each row covers its occupied cells and the identity of the piece used. For exact filling with distinct pieces, require each cell and identity exactly once. With spare space, require board cells at most once and each mandatory piece exactly once. For interchangeable copies use multiplicities or remove duplicate labelings explicitly. A flip is legal only when the inventory and rules allow it.

[Knuth's Dancing Links](https://arxiv.org/abs/cs/0011047) supports search by removing incompatible alternatives and restoring them when a branch fails. Choosing the uncovered requirement with fewest remaining rows makes forced placements easy to spot. A choice with two surviving rows is still a branch until there is evidence against one.

There are three different senses of reversal here.

- **Search rollback** restores the solver's previous domains, assumptions and pending deductions.
- **Deductive retraction** withdraws a clue and rechecks conclusions that relied on it. A conclusion with an independent justification may survive. Recomputing from the retained clues is a simple reference check.
- **Mechanical reversal** requires the actual inverse movement to be available. A one-way latch can defeat it even if the search rolls back perfectly.

### Boolean satisfiability and plans

Boolean satisfiability, or SAT, can encode a placement as a true or false choice. Require at least one choice for each mandatory item, forbid competing choices, and encode any additional guards. For a moving puzzle, [Kautz and Selman's planning formulation](https://www.cs.virginia.edu/~rmw7my/papers/satplan.pdf) suggests copying state variables across successive steps. Specify allowed actions, preconditions, changes, what stays fixed and the goal. A move that changes an unrelated latch should fail the check.

An unsatisfiable formula for exactly \(k\) steps excludes that length. To prove a shortest length \(k+1\), exclude **all** shorter lengths. A prefix goal or a correctly defined absorbing goal can represent a horizon of at most \(k\). Adding a wait action can change a timed puzzle. For general impossibility, supply a completeness bound, closed reachable set or invariant. Legal endpoints also need a legal continuous sweep whenever the physical model requires one.

## Counting, sampling and checking uniqueness

Given a solution \(x_*\), ask whether \(F_d(x,w)\) and \(\pi(x)\ne\pi(x_*)\) can hold together. Exclude the whole answer class. Excluding only one plan may rediscover the same packing by a different route. Extra Boolean variables used internally can create the same mistake. [Aziz and colleagues](https://arxiv.org/abs/1507.07648) formalize projected model counting. A practical small-instance check is to enumerate the witness pairs, erase witness fields, normalize answer labels and compare the resulting set with an independent enumeration.

For an independently checkable negative result, keep the exact rules and the translation into constraints available for review. [LRAT](https://arxiv.org/abs/1612.02353) supports verification of clausal unsatisfiability proofs. [Bryant, Tan and Heule's SAT 2025 work](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SAT.2025.8) addresses certified compilation after projection. A certificate for the formula still depends on a faithful translation of the puzzle.

For uniform sampling of finite answers, split them into disjoint branches by the next answer choice. If \(N\) answers remain and branch \(j\) contains \(N_j\), choose it with probability \(N_j/N\). Continue until one answer remains. The successive ratios telescope to \(1/N_{\rm initial}\). If the two branches hold one and nine answers, a fair coin gives the lone answer five times its intended probability. [Jerrum, Valiant and Vazirani](https://www.sciencedirect.com/science/article/pii/030439758690174X) develop the broader relationship between sampling and counting.

Uniform random plans favor packings with more plans. Uniform random labeled packings can favor larger symmetry classes. Uniform random candidate designs followed by rejection is uniform among accepted candidates only when acceptance is an exact deterministic property of each candidate. A search timeout that discards difficult instances changes the sampled population. Keep unresolved cases visible.

## Designing clues backward from a solution

Start with a checked target and a finite menu of physically available observations. For each wrong possibility \(b\), collect the clues \(D_b\) that agree with the target and exclude \(b\). A fixed set of clues \(C\) isolates the target exactly when

\[
C\cap D_b\ne\varnothing\quad\text{for every wrong possibility }b.
\]

This is a hitting set problem. If clues distinguish different witnesses of one competing answer, include each surviving possibility separately. If a wrong possibility has an empty set, no combination in the menu can exclude it. Change what can be observed or accept a coarser answer.

For a large population, begin with no rivals. Find a least-cost clue set hitting the rivals found so far. Ask an independent solver for any surviving wrong possibility. Add its requirement and repeat. Each iteration excludes the current choice. For finite menus and exact checks this terminates. When no rival survives, the proposed cost is optimal because the smaller collection of requirements already gives that lower bound. A set where every clue is necessary is **inclusion-minimal**. A smaller, entirely different set may still exist. [McGuire, Tugemann and Civario](https://arxiv.org/abs/1201.0749) show the power of hitting sets and exhaustive checks in the minimum-clue problem for Sudoku.

When the target itself is unknown and the question is only its class, use one requirement per pair of possibilities with different classes. Select inspections separating every such pair. That is the two-seam problem above. If later inspections depend on earlier outcomes, search a decision tree. If inspection moves the object, update both the physical state and the remaining uncertainty as in [hidden-state puzzles](hidden_state.md). Cutting a new window that changes the allowed motions requires recomputing the world.

## Deduction as a design objective

An answer can be unique without a complete derivation in a chosen rule set. Name the allowed moves of reasoning, including whether hypothetical branches, counting arguments or mechanical tests are available. Record each step's premises, rule and conclusion. Check that premises were already available, with no information borrowed from the intended solution.

For a finite collection of monotone rules that only add facts, applying all enabled rules until no new facts appear tests whether that rule set can finish. A stalled closure certifies its limit. Rules that consume resources, depend on absence of facts or allow trial moves may require searching over deduction histories.

To explain a forced fact, take the known constraints and the negation of that fact. Extract a small inconsistent subset. Show which visible givens and mechanical rules make the alternative impossible. An irreducible subset need not be cheapest, and a locally cheap step need not minimize the whole explanation. See [Espasa and colleagues](https://arxiv.org/abs/2104.15040) and [Gamba, Bogaerts and Guns](https://ijcai.org/proceedings/2021/191).

One can also generate puzzles constrained to admit particular reasoning strategies, as in [Nishikawa and Toda](https://arxiv.org/abs/2005.14098), or search for concise reusable strategies, as in [Butler, Torlak and Popović](https://www.ericbutler.net/assets/papers/fdg2017_puzzle.pdf). For physical puzzles, try pairs of designs with the same number of packings but different first forced deductions. Measure how many facts must be combined and how long a chain depends on one observation. [Pelánek's empirical study](https://arxiv.org/abs/1403.7373) connects deduction difficulty and dependency structure to human performance in Sudoku. Transfer to hands-on puzzles needs playtesting.

## Checks before calling a design solved

| Change one assumption | Expected check |
|---|---|
| Give every solution an unused binary helper | Raw assignment counts double. Projected answer counts stay fixed. |
| Remove a clue and restore it | Recompute the consequences both ways. Withdrawing a pure restriction cannot reduce the candidate set. |
| Change the inference rules | The switch example above has one answer and no initial pairwise support deletion. |
| Forget one of the two False Twin observations | Both assembly classes remain possible for either value of the retained observation. |
| Test Ferry only for static fit | Recover 66 departure packings. Adding the slide requirement leaves one viable departure under the specified rules. |
| Shorten a bounded planning horizon | Failure below that horizon does not exclude a longer plan. |
| Change clearance, handedness or what a player can see | Recheck the affected motion, symmetry or policy claims independently. |

Open work includes identifying which seam tests remain readable on manufactured parts, generating small clue sets that preserve a desired assembly order, and measuring how often a predicted deduction matches a player's actual reasoning. The [model contract](model_contract.md) records where those assumptions belong.
