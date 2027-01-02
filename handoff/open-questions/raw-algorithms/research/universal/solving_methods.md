# Is the list of raw solving methods finite?

## The answer

It depends on what counts as a method. Each reading below has a definite answer.

1. **Any method may be used and only looks at the puzzle are counted: no list is ever complete.** For every list of methods, even an endless one, there are a puzzle of each size and one further method that solves it in very few looks while the listed methods need exponentially many (Lean-accepted).
2. **But one method is always enough for a given list.** Let the methods take turns. For `m` methods this costs at most `m` times as much as the best of them (Lean-accepted). Levin's universal search does the same for all computer programs at once, and its constant factor hides all the special methods (known).
3. **Every method must be fast and the list must cover all puzzles: no finite list exists unless P = PSPACE** (written, a short deduction from known results).
4. **The puzzle consists of pieces with rules from a fixed finite catalogue: yes, the list is finite and short.** For finding a legal position two ideas are enough, local deduction and linear algebra. For moving between legal positions of two-position pieces there are three, and all of them are forms of greedy play. Every catalogue outside these cases is as hard as the hardest puzzles of its kind (known, the part on legal positions quoted from memory).

The idea "a finite number of raw algorithms in different physical forms" is therefore right for a fixed catalogue of rules, and false for puzzles in general.

A second finding concerns the usual list of ten methods. They are not ten different things. Greedy play, independent parts, linear algebra, layers and landmarks are one scheme with different ways of reading progress (section 4). Search from the start and search from the goal are really different, with exact numbers (section 1).

Labels: *Lean-accepted*, *written* (complete proof here, no second reading), *draft*, *known*, *unchecked*. Nothing in this note was computed by a program.

## 1. Looking at a puzzle from the start, from the goal or from both ends

**Model.** A puzzle has positions, moves, a start and a goal. A look at a position shows either all moves out of it (forward) or all moves into it (backward). Thinking is free. The puzzle is solved when the looks made so far show a whole solution. Search from one end looks in one direction only, at its own end or at a position already shown by an answer. Search from both ends may look either way at any position shown so far.

**The two-tree puzzle.** From the start, forced moves lead to a middle position. Behind the middle a tree of two-way choices with `q` levels leads on, and one unknown end of it drops into the goal. Seen from the goal the picture is the same, with a tree of `p` levels, one unknown end of which is the start.

| Search | Looks needed in the worst case, exactly |
|---|---|
| From the start | `2^(q+1) + p + 1` |
| From the goal | `2^(p+1) + q + 1` |
| From both ends | `p + q + 3`, which is the length of the solution |

Lean-accepted: `one_end_cost` and `both_ends_cost` in proofs/SolvingMethods.lean. Search from both ends is always quick here. With `p = 0` search from the goal is quick too and search from the start is not, with `q = 0` it is the other way round, and with `p = q` both one-ended searches are exponential. The lower bounds hold for players that know everything except the hidden ends.

*Example.* A ball falls through `q` forks in a closed block and only one of the outlets leads on. From the top there are `2^q` outlets to try. From the exit one follows a single channel upward.

Three further facts, all Lean-accepted:
- `at_least_length`: no player of any kind needs fewer looks than the shortest solution has moves.
- `plain_solves`: search that remembers where it has been solves every solvable puzzle within as many looks as there are positions to be reached. In the two-tree puzzle no search from that end does better.
- `all_beaten`: if the methods on a list together make fewer than `2^q` looks, some puzzle of depth `q` is solved by none of them, even if they may look anywhere.

**Shortest solutions.** If the player must be sure that the solution is shortest and positions show nothing but their moves, search from both ends is in effect the only method. Haeupler, Hladík, Rozhoň, Tarjan and Tětek prove that breadth-first search from both ends is, on every single puzzle, within a constant times the largest number of moves at a position of every correct method (Theorem 5), and that this factor cannot be removed (Theorem 6). This is known.

## 2. No list is complete, and one method is enough for a list

**Theorem (Lean-accepted, `no_complete_list`).** Let `M_0, M_1, M_2, ...` be any list of methods. There are a puzzle `X_q` of each size `q` and one further method `N`, which searches forward from the start, such that `N` solves `X_q` in `2q + 1` looks, while each `M_i` with `i ≤ q` fails on `X_q` with every number `K` of looks for which `(q + 1) K < 2^q`. No method solves `X_q` in fewer than `2q + 1` looks (`link_length`).

*The puzzle.* A tree of `q` two-way choices opens from the start, a tree of `q` levels closes toward the goal, and one unknown end of the first leads to one unknown end of the second.

*Idea of the proof.* Watch the first `q + 1` methods on the puzzle without a link. Together they look at fewer than `2^q` positions, so some end of each tree was never looked at. Put the link there. The methods cannot notice. `N` is the method "go where none of the others goes".

**Theorem (Lean-accepted, `one_for_a_list`, `one_for_all_listed`).** For `m` methods there is one method that solves every puzzle within `m` times the looks of the best of them. For an endless list there is one method that needs at most `2^(i+1)` times the looks of method `i`, for every `i`.

**The factor `m` cannot be lowered (written).** Let `m` arms of length `L` leave the start, and let only one unknown arm end in the goal. Method `i` walks along arm `i` and needs `L + 1` looks when arm `i` is the right one. Every search from the start needs `1 + mL` looks in the worst case: the last position of each arm must be looked at, since the goal could hang there, and it is shown only after the start and the whole arm have been looked at. Plain search meets this number. The quotient `(1 + mL)/(L + 1)` tends to `m`. *Example.* A ring of `m` long blind tunnels of which one is open.

**Universal search and its limits (known).** Levin's search runs all programs side by side and gives program `p` the share `2^(-l(p))` of the time, where `l(p)` is its length in bits. It finds a solution in time at most `2^(l(p))` times the time of `p`, checking included, for every `p` that finds one. Hutter, section 2, states it this way. In this sense there is exactly one raw solving algorithm. The limits are exact:
- The factor is exponential in the length of the special method. A method that takes a page to describe has an astronomical factor. The special methods are hidden there.
- A solution must be easy to check. The search never proves that there is no solution.
- If the shortest solution has exponentially many moves, as in the Tower of Hanoi, checking it already takes that long.
- Hutter's Theorem 1 replaces the factor by 5 for programs with provable correctness and provable running time, at the price of added terms that can be enormous.

This does not contradict the theorem above. Universal search counts time, and there only looks count. The further method `N` looks seldom and thinks for exponentially long (draft, see Partial work).

## 3. Fast methods only

**Statement (written).** Suppose finitely many methods each run in polynomial time and never call an unsolvable puzzle solvable, and suppose every solvable switch puzzle given by a circuit is recognized by at least one of them. Then P = PSPACE.

*Proof.* Run all of them. Answer "solvable" if one of them does and "unsolvable" otherwise. This is one polynomial-time method that is always right. Deciding whether two legal settings of switches are joined is PSPACE-complete already for rules on three switches (Gopalan and others, Theorem 2.9). So P = PSPACE. The library's `compact_circuit` turns every circuit for `n` switches into `O(n + |C|)` rules on at most three literals and keeps which settings are joined, so nothing is gained by restricting puzzles to rules that small.

The same argument with NP in place of PSPACE applies to puzzles whose solutions are short.

*Example.* Rows of sliding plates in which each rule concerns three plates.

## 4. What a person does when the pieces are visible

**One scheme (written).** A *ladder* gives every position a rung that the player can read. From each position on rung `i` that is not the goal, a search through at most `w` positions finds one on a higher rung, and the goal is alone on the top rung `r`. A ladder solves the puzzle with at most `r w` looks, because each rung is climbed at most once.

| Method | Rung | Search for the next rung |
|---|---|---|
| Greedy | how little is still wrong | one move |
| Independent parts | number of parts at home | inside one part |
| Linear algebra | how few buttons are still to be pressed | one press |
| Layers | number of layers fixed | a sequence that disturbs earlier layers and repairs them |
| Landmarks | last landmark passed | from one landmark to the next |
| Plain search | goal or not | the whole puzzle |
| Search from the goal | distance read from a table | one move, after the table is made |

So these methods differ in one thing, which is how progress is read. Every puzzle with a solution of length `L` has some ladder with `L` rungs. The difficulty is always to read the rung. Two consequences:

- **A fast method for shortest solutions is the same thing as a fast exact score (written).** If a method gives a shortest solution quickly from every position, the length of its answer is a score that some move always lowers by one. Conversely, if such a score is quick to compute, trying each move and taking one that lowers it gives a shortest solution.
- **The ten methods cannot be pairwise incomparable.** Linear algebra and independent parts are special cases of layers.

Recursion adds one thing, which is naming a sequence and using it again. It is needed when solutions are exponentially long. Parity arguments are linear algebra seen from the other side: for buttons that add a fixed vector modulo a prime, either the buttons reach the goal, or some weighted sum modulo that prime is unchanged by every button and differs at the goal (known, duality of linear systems).

**Reading the pieces one by one is weaker than linear algebra (written).** Take an even number `n` of lamps and `n` buttons, where button `i` flips every lamp except lamp `i`. The goal is all lamps off. A *score by pieces* adds one number for each lamp, depending only on that lamp. Suppose the player always moves to a position of lower score within `k` presses, and this leads from every position to the goal. Then `k ≥ n - 1`. Linear algebra needs `n` looks to learn the buttons and then at most `n` presses.
*Proof.* Every lamp must add more when lit than when dark, since otherwise the position with only that lamp lit would score no more than the goal. Let lamp `i` be the one with the least gain. Every position except the goal scores at least as much as "only lamp `i` lit", so the goal itself must be within `k` presses. The button matrix is all ones minus the identity, and for even `n` its square is the identity modulo 2. So exactly one set of buttons turns lamp `i` off, namely all buttons except button `i`, and it has `n - 1` members. ∎

**The same for the Chinese rings (written).** With `n` rings any score by pieces needs a look-ahead of `2^(n-1)` moves. *Proof.* As before every ring adds more when on. Start with only the last ring on. Every position in which it is still on scores at least as much. It can come off only when its neighbor is on and all others are off. That position is `2^(n-1) - 1` moves away in the Gray code, and one more move takes the ring off. ∎ The distance to the goal, read from the Gray code, is a score that works with one move of look-ahead.

**Counting arguments form an endless list (written).** Take a row of dials with `p` settings each, `p` a prime, and buttons that turn one dial a step forward and its right neighbor a step back. The sum of the dials modulo `p` never changes, so a goal with another sum is impossible. No count modulo `m` that adds one number for each dial, and that each button changes by a fixed amount, shows this unless `p` divides `m`.
*Proof.* Let dial `i` contribute `c_i(x_i)`. A button changes the count by `[c_i(y+1) - c_i(y)] + [c_(i+1)(z-1) - c_(i+1)(z)]`, which is the same for all `y` and `z`. So each bracket is constant. Hence `c_i(y+1) - c_i(y) = e_i` for all `y`. Once round the dial gives `p e_i = 0` modulo `m`. If `p` does not divide `m` then `e_i = 0`, and all `c_i` are constant. Such a count distinguishes nothing. ∎
So each prime needs its own counting argument. *Example.* The Rubik's Cube has a count modulo 2 for its edges and one modulo 3 for its corners.

The restriction to sums over pieces is needed. The coloring "reachable or not" always works with two colors, and nobody can see it.

## 5. Pieces with rules from a fixed catalogue

Known results in plain words. The exact limits belong to the original papers.

**Finding a legal position, two-position pieces (Schaefer).** There are six easy catalogues: all pieces in is always legal, all pieces out is always legal, rules that can be met by pushing pieces in only when forced, the same for out, rules on pairs, and parity equations. For every other catalogue the question is NP-complete. From memory, unchecked.

**Finding a legal position, any fixed number of places (Bulatov, Zhuk).** Each catalogue is either solvable in polynomial time or NP-complete. The fast method combines two ideas, local consistency and linear algebra. Both are needed: no amount of local deduction solves all systems of parity equations. From memory, unchecked.

**Moving between legal positions, two-position pieces (Gopalan, Kolaitis, Maneva, Papadimitriou).** If the catalogue is *tight*, joinedness is decided in polynomial time. Otherwise it is PSPACE-complete (Theorem 2.9). There are three tight cases, and each has its own greedy play:
- Each connected part follows pair rules. Flip any piece that differs from the goal. The distance is the number of pieces that differ (Lemma 4.3, Corollary 4.4).
- No rule contains a plain "one of these two is in". Move pieces out as long as possible. Each connected part has one lowest position, and start and goal are joined exactly when they lead to the same one (Lemma 4.5, Corollary 4.6).
- The mirror image, moving pieces in.

In tight catalogues solutions have at most `2n` moves, and in all others they can be exponentially long. Schwerdtfeger corrects a lemma of this paper, see `solution_graphs` in index/known.md. Shortest plays have a separate classification by Mouawad and others, see `shortest_flips` there.

*Example.* Plates whose contacts concern only pairs can be solved by pushing whatever is wrong.

## 6. What people do

The library already holds the evidence in research/background/human.md and index/known.md. In short:
- The same puzzle in different clothes differs by a factor of up to 16 in solving time (Kotovsky, Hayes, Simon). Almost nobody solved the physical Chinese rings unaided within two hours, although the abstract puzzle is a single line of positions (Kotovsky, Simon). The list of methods says little about finding the moves.
- On Sokoban, moves that lead away from the goal and switches between groups of boxes predict difficulty better than the length of the solution. On Rush Hour the length predicts well (Jarušek, Pelánek). This fits section 4: trouble begins where the progress that a person can see stops being a ladder.
- Means-ends analysis of Newell and Simon is the ladder of section 4. Ernst gave conditions under which it succeeds, and Korf described layers with stored sequences. From memory, unchecked.

## 7. Table for designers

The examples are from general knowledge and unchecked.

| To make the player need | The puzzle must have | Known puzzle |
|---|---|---|
| Greedy play | a visible score that some safe move always improves | jigsaw puzzle |
| Search from the goal | many choices forward and one way back | maze with branches only on the side of the start |
| Search from both ends | wrong turns on both sides of a narrow middle | maze with one bridge |
| Parity | a hidden sum that no move changes | fifteen puzzle with two tiles swapped |
| Linear algebra | moves that commute and cancel, each touching many pieces | Lights Out |
| Layers | every short move disturbs finished work | Rubik's Cube |
| Independent parts | parts that never touch | several small locks on one box |
| Recursion | freeing one piece needs the same task for the smaller ones twice | Tower of Hanoi, Chinese rings |
| Local deduction | a piece with one possible place at each moment | Sudoku, many packing puzzles |
| Plain search | nothing visible that tells progress | maze with equal junctions |
| A landmark | one position that every solution passes | the narrow passage in a burr |

To block a method, remove its feature. Greedy play fails as soon as a piece must leave its final place again. Search from the goal fails when many positions lead into the goal. Linear algebra fails when one move can block another.

A combination that seems unused (unchecked): two counts with different primes in one box, for example dials with three settings and switches with two, where a player who finds only the parity argument draws the wrong conclusion.

## Partial work

- **A table in which each of the ten methods beats the nine others.** Not reached, and impossible as stated because some methods contain others. Next step: fix restricted classes of scores (by pieces, by small groups of pieces, by parities, by layers) and separate them with a fixed look-ahead. Only "by pieces" against "by parities" is done above.
- **Reversible puzzles (draft).** If all moves can be undone, search from either end can still be exponentially worse than search from both. Take two full binary trees joined at their roots, with start and goal at an end of each. Give every position as many blind side pockets as its depth, so that the way to the root can be recognized. Each side then climbs to the middle in about `n^2` looks, while search from one end must try the `2^n` ends of the far tree. Next step: write the exact count and carry over `one_end_lower`.
- **Random players (draft).** If the hidden end is chosen at random, the average cost from one end should be at least about `2^q`, half the worst case. Reason: the first `j` ends of the tree have at least `2j - 1` positions above them, ends included. Next step: write it with the averaging principle and add it to the Lean file.
- **Hidden names (draft).** In a puzzle with `n` independent switches whose positions show only opaque names, search from both ends should need about `2^(n/2)` looks up to a factor `n`. Counting: `a` forward and `b` backward looks compare at most `(1 + na)(1 + nb)` pairs, and this must reach `2^n`. Next step: prove that the choice of looks cannot use the answers. Compare with lower bounds for generic group algorithms.
- **Programs as the list (draft).** If the listed methods are programs, the further method `N` is a program too, and it thinks for exponentially long. Next step: state the trade between thinking and looks exactly.
- **No finite check by program.** A planned program `lab/solving_methods.py` was not written. Next step: compute the best strategy by exhaustive game search for `p, q ≤ 3` and compare it with the three formulas, and check the dial theorem for small `p` and `m`.
- **Impossibility proofs and proof length (from memory, unchecked).** Parity puzzles on well-connected graphs need exponentially long proofs by case analysis (Tseitin, Urquhart), and arguments modulo one prime do not replace those modulo another (Buss, Grigoriev, Impagliazzo, Pitassi). Next step: open these papers and compare with the dial theorem.
- **Size of the solid form.** Section 3 speaks of rules, not of solid parts. Next step: check the size bound of `plates_on_rods` and `clause_mechanism` before stating it for boxes.
- **An earlier Lean file** is kept as `handoff/open-questions/raw-algorithms/partial/methods/NeedleSearch.lean`. It states the general form of the one-end bound: the exact cost is the number of positions that lie above some possible hidden end. It is accepted by Lean (`exact_cost`, `needle_lower`) and covers one-way puzzles in which every position but the hidden end is known. Next step: state it in the words of `SolvingMethods.lean` and move it to `proofs/`.
- **Second reading.** All *written* proofs of sections 2 to 4 need one.

## Sources and how they were read

| Source | Read |
|---|---|
| Gopalan, Kolaitis, Maneva, Papadimitriou, https://arxiv.org/pdf/cs/0609072v2 | Full text opened, read through an automatic digest with theorem numbers |
| Hutter, The fastest and shortest algorithm for all well-defined problems, https://arxiv.org/pdf/cs/0206022 | The same. Source for Levin's search here |
| Haeupler, Hladík, Rozhoň, Tarjan, Tětek, Bidirectional Dijkstra's algorithm is instance-optimal, https://arxiv.org/pdf/2410.14638 | The same |
| Zhuk, A proof of the CSP dichotomy conjecture, https://arxiv.org/abs/1704.01914 | Found, not opened. Statement from memory |
| Buss, Grigoriev, Impagliazzo, Pitassi, https://mathweb.ucsd.edu/~sbuss/ResearchWeb/lineargaps/journalfinal.pdf | Found, not opened. From memory |
| Korf, Learning by discovering macros in puzzle solving, https://ijcai.org/proceedings/1985/124 | Found, not opened. From memory |
| Ernst, Sufficient conditions for the success of GPS, https://scilit.com/publications/e2a8e43c51f25c9d06c4d6c44d944dd6 | Found, not opened. From memory |
| Bar-Natan, slides on non-commutative Gaussian elimination, https://www.math.utoronto.ca/drorbn/Talks/CUMC-0807/NCGE.pdf | Found, not opened. Likely the best source for "layers are linear algebra without commuting" |
| Schaefer, Bulatov, Feder and Vardi, Tseitin, Urquhart, Newell and Simon | From memory, no page opened |
| Mouawad and others, Schwerdtfeger, Kotovsky and others, Jarušek and Pelánek | Through the entries of this library |

Before the proofs, the library was searched for each main claim with `lab/find.py --new`, and the web for separations between search directions and for lists of search methods without a largest element. No earlier result was found for the exact table of section 1 or for `no_complete_list`. The web search was short, and both are close to folklore.
