# Clique box and the remarks around it

Files attacked: `research/universal/universal_puzzle_prior.md`, index entry `clique_box` in `index/theorems.md`, row `clique_box` in `research/families.csv`, `lab/clique_box_check.py`. Checker: `lab/test_clique_box_limits.py`. It builds all states from the written rules and shares no code with `lab/clique_box_check.py`. A separate C++ program gave the same results on the cases that both covered.

## 1. Guess: with a balanced split a move needs about log N hidden moves

**Verdict: BROKEN** as it stands in the index entry. The note itself says "for that part", and that weaker sentence is true.

**Example.** Take the complete puzzle on N positions and the hidden state in which all N position pieces are on. The reading is the first position. The last position is shown only when all other N-1 position pieces are off. One of these flips can be the change of the reading, so at least N-2 hidden moves come first. This holds for every split of the long rule, because it only counts position pieces. Already for N = 4 the number is 4.

**Search.** The largest number of hidden moves before one change of the reading, over all hidden states and all moves:

| N | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|
| complete puzzle, chain | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 |
| complete puzzle, balanced | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 |
| one position piece on at the start, chain | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| one position piece on at the start, balanced | 2 | 3 | 3 | 4 | 5 | 5 | 5 | 5 |

So for these N both splits need 2N-4 in the complete puzzle. Over all graphs the worst numbers are 5, 8, 11 for the chain and 5, 8, 10 for the balanced split, for N = 4, 5, 6. The table through N = 9 and the worst numbers for N = 4, 5 come from two separate programs. The rest comes from one.

**True statement 1.** Split the long rule into a root with three branches and halve each branch. This uses the same N-3 extra pieces and N-2 rules as the chain. Let d be the least number with 3 * 2^d >= N. From a state with one position piece on, each change of the reading needs at most 2d+1 hidden moves, and it can end in a state with one position piece on. *Proof.* With one position piece on, exactly the tree pieces above it are on, at most d. Switch on the new position piece and then the pieces above it from the bottom up. Then switch off the old pieces from the top down, and last the old position piece. Clearing an arbitrary first state costs at most 2N-4 more hidden moves, once: at most N-1 position pieces and N-3 tree pieces change.

**True statement 2, log N from every hidden state.** Take two copies a_u and b_u of the position pieces. The rules are: at most one a is on, at most one b is on, at least one of the 2N pieces is on (balanced split), and a_u and b_v with u different from v may be on together only if the switch of the pair u, v is on. The reading is the a that is on, and otherwise the b. For N at least 2 this box has N(N-1)/2 switches, 4N-3 other pieces and 2N(N-1) + 2N-2 rules on at most three pieces. With 3 * 2^d >= 2N, every change of the reading needs at most 4d+2 hidden moves from every hidden state. *Proof.* A state that reads u contains a_u, or a_u and b_w with w = u or uw a move, or only b_u. These states are joined through a_u alone and a_u with b_u. A change of the reading adds or removes an a while a b is on, so the switch of the pair allows it. If only b_u is on, switch on a_v. If a_u is on, remove b_w and its tree pieces, add b_v with its tree pieces, clear the tree pieces of a_u and switch a_u off. The tree costs at most 4d flips, b_w and b_v cost two, and the last flip is the change. *Checked:* all graphs for N = 2 to 5 and four graphs for each N = 6 to 10, from every hidden state.

**Depends on it:** only the sentence in the index entry. No theorem uses it.

Index entry `clique_box`, old text:
> The long rule is split as a chain, so a move can need about N hidden moves. A balanced split should need about log N and is not checked.

New text:
> Some hidden states need at least N-2 hidden moves before one change of the reading, however the long rule is split. An example is the state with all positions on in the complete puzzle. With a balanced split and one position on, each change needs at most 2d+1 hidden moves, where 3 * 2^d is at least N. A box with two copies of the positions, 4N-3 pieces and 2N(N-1)+2N-2 rules needs at most 4d+2 from every hidden state, where 3 * 2^d is at least 2N.

Note, section 1.1, old text:
> A balanced split of the long rule instead of a chain should give O(log N) hidden moves for that part; I did not check this.

New text:
> A balanced split of the long rule has the same number of pieces and rules. It needs at most 2d+1 hidden moves for each change of the reading from a state with one position on, where 3 * 2^d is at least N. From a state with many positions on, N-2 hidden moves can be unavoidable. `lab/test_clique_box_limits.py` has the numbers and a box with two copies of the positions that needs about 4 log2 N from every hidden state.

## 2. Index entry `clique_box`, the exactness sentence

**Verdict: WRONGLY STATED.** The construction is right. Two things are missing in the words.

* *The start is not named.* "From every hidden state a play with k changes of the reading exists exactly when the puzzle has a play with k moves." Take four positions with the single move 0-1 and a hidden state that reads 2. The puzzle has a play with one move. From this state no play changes the reading. The corollary in section 1.1 of the note has the same gap.
* *The switches must stay as they are during play.* If they may be flipped, the box is the complete puzzle for every starting setting. The smallest case is N = 2 without a move: turn the switch on, and the reading can change. Checked for N = 2, 3, 4 with all switches as pieces.

**Searched with the corrected words.** Every labelled graph through N = 7 (2,097,152 graphs for N = 7), for both splits: each reading has a nonempty connected set of hidden states, and the changes of the reading are exactly the moves. For N = 8, three million random graphs for each split. For N = 1 to 5, all graphs, every hidden start and every hidden end, each k from 0 to 6 directly. For N = 6 and 7, 40 and 12 random graphs in the same direct way, with the empty and the complete graph. No failure. The proof in the note was read line by line. It holds for every N, for every graph, connected or not, and for every split in which an extra piece demands that something below it is on. Reason: for a fixed clique the extra pieces can all be raised from the bottom up, so their settings are connected, and a setting stays legal when the clique grows.

The counts 2N-3 and N(N-1)/2 + N-2 are already right for N = 3.

Index entry, old text:
> From every hidden state a play with k changes of the reading exists exactly when the puzzle has a play with k moves. No box uses fewer switches.

New text:
> The switches are set once before play. Between any two hidden states a play with exactly k changes of the reading exists exactly when the puzzle has a play with exactly k moves between the two positions that they show. No box with one reading for each setting uses fewer switches. If each puzzle may bring its own names for the states, log2 N switches, rounded up, are the least number (`free_labels`).

Index entry, old text:
> A program checked all graphs on up to five positions.

New text:
> Programs checked all graphs on up to seven positions.

Note, section 1.1, old text:
> So from every hidden state there is a play with exactly k
> changes of the reading iff G has a walk with exactly k steps.

New text:
> So while the switches stay as they are, there is a play with exactly k changes of the reading between two hidden states iff G has a walk with exactly k steps between their readings.

## 3. "No box uses fewer switches"

**Verdict: WRONGLY STATED.** True when each setting has one fixed reading (`SwitchCount.lean`, `switches_needed`). False when each puzzle may bring its own names, as `FreeLabels.lean` proves. The entry and the catalog row do not name this condition.

**Smallest example.** Three positions, two switches A and B, three pieces x0, x1, x2 and four rules: not x0 or not x1 or A; not x0 or not x2 or B; not x1 or not x2 or B; x0 or x1 or x2. The settings give 0, 1, 2 and 3 moves. With suitable names for the three states these are all 8 puzzles on three positions. The clique box has three switches there. Checked for all settings, all names, every hidden start and end, and k from 0 to 4. For one and two positions nothing can be saved.

Catalog row in `research/families.csv`, old text:
> no box has fewer switches

New text:
> no box with one fixed reading has fewer switches

Note, section 5c, old text:
> Lower bound: 2^(N(N-1)/2) labelled graphs need that many settings, as in Shannon's count.

New text:
> Lower bound: with one reading for each setting, 2^(N(N-1)/2) labelled graphs need that many settings, as in Shannon's count. With a new reading for every puzzle fewer switches are enough (`FreeLabels.lean`).

## 4. Section 2 of the note: "`circuit_machine` is optimal up to a constant for the hardest puzzles"

**Verdict: WRONGLY STATED.** The count is about rules, and there the sentence is right if the circuit theorem of Lupanov is used. It is false for hidden pieces.

**Example.** n = 30. By `some_set_needs_many_rules` some set needs more than 2^30/90, about 11.9 million, rules. So its circuit has more than 497,000 gates, and `circuit_machine` has 16n + 16g + 9 hidden pieces, more than 7.9 million. The theorem `every_set` in `SwitchCount.lean` gives a machine for the same set with 6 * 2^10 - 3 = 6141 hidden pieces. The ratio grows without bound, at least like 2^(2n/3)/n up to a constant. This follows from the Lean statements by arithmetic and was not searched.

Old text:
> so `circuit_machine` is optimal up to a constant for the hardest puzzles [I]. This gives a matching pair of bounds if the circuit theorem is cited.

New text:
> so the number of rules of `circuit_machine` is optimal up to a constant for the hardest puzzles [I]. This gives a matching pair of bounds for rules if the circuit theorem is cited. The number of hidden pieces is not optimal: `every_set` in SwitchCount.lean needs only about 6 * 2^(n/3), with more rules.

## 5. Section 5b: "Hidden work at least log_w n"

**Verdict: WRONGLY STATED.** The bound is too high by up to one.

**Smallest example.** n = 2 and w = 2: two visible pieces that may not both be on, one rule on two pieces, no hidden piece. The hidden work is 0 and log_2 2 = 1. For rules on three pieces take n = 3 and the one rule that not all three are on. By `hidden_work_iff` the least number r of hidden moves is the least r with n <= (w-1)^(r+1) + 1. For w = 3 and n = 5 this is 1, and log_3 5 is about 1.46. The open remark about a balanced split is settled by the same theorem.

Old texts:
> ### 5b. Hidden work at least log_w n

> A balanced split should match it up to a constant; to be checked.

> | 5b. log_w n hidden flips | **No source found**; elementary |

New texts:
> ### 5b. Hidden work about log_w n

> The exact number is the least r with n <= (w-1)^(r+1) + 1, and a tree of rules attains it (`hidden_work_iff` in PuzzleLimits.lean). It is at least log_w n - 1.

> | 5b. about log_w n hidden flips | **No source found**; elementary |

## 6. Hint: rules of any width need about log2 of the number of moves in pieces

Places: item 4 of "Published results to use" in the note, and `hypercube_minors` in `index/known.md`.

**Verdict: WRONGLY STATED.** The number of positions is missing. A puzzle without moves on N positions needs N pairwise unjoined legal states, so N is at most 2^(d-1) for d pieces. Example: three positions without a move need three pieces, while the number of moves is zero. In general d pieces have d * 2^(d-1) flips, so the number of moves is at most d * 2^(d-1), and N is at most 2^d.

**True statement.** With rules of any width, 2b + 4 pieces are enough for every puzzle on N positions whose moves can be undone, where b is log2 N rounded up. *Proof.* Write each position in b bits and one check bit that makes the number of ones even. The pieces are two such words x and y and two lock pieces p and q. At (p,q) = (0,0) x must be a position, y is free and the reading is x. At (1,0) both must be positions, equal or joined by a move, and the reading is x. At (1,1) y must be a position, x is free and the reading is y. (0,1) is illegal. A single flip never leads from one position word to another, because of the check bit. So the reading changes only when q flips, and then the two positions are joined by a move. The states with reading u are joined through x = y = u. *Checked:* all graphs for N = 1 to 5, every hidden start and end, k from 0 to 4. This upper bound and the two lower bounds agree up to a constant factor. No claim is made that the factor is best possible.

Note, old text:
> suggests that rules of unbounded width need only about log2 of the number of moves in pieces. Needs a check because of edge deletion.

New text:
> suggests that rules of unbounded width need few pieces. This is true: 2b + 4 pieces are enough for N positions, where b is log2 N rounded up, and at least log2 N are needed. `lab/test_clique_box_limits.py` has the construction. The number of moves alone is not the right measure, because positions without moves need pieces too.

`index/known.md`, old text:
> A hint that rules of any width need only about log2 of the number of moves in pieces. A minor may also delete edges, which a machine cannot do for free, so this is not yet a theorem about machines.

New text:
> A hint that rules of any width need few pieces. A minor may also delete edges, which a machine cannot do for free. A direct construction with 2b + 4 pieces for N positions, b = log2 N rounded up, is checked in lab/test_clique_box_limits.py.

## 7. No reversible loop on Oskar's cube when all three face mazes are simple paths

**Verdict: SURVIVED.** This is item 6 of "Published results to use". A face maze is a set of open cells whose neighbour graph is a path. Side 3: all 8,000 triples of longest path mazes. Side 4: all 3,796,416 triples. Side 5: 20,000,000 random triples of the 2,240 longest path mazes. The legal cells never contained a ring. Mazes that are not longest need no test, because a ring would survive when a maze grows. The checker repeats side 3.

## 8. The other sentences of the note

* *The switches, pieces and rules of `one_box` in the table.* They agree with the Lean statement.
* *"For N = 1, 2, 3 there are N pieces and N(N-1)/2 + 1 rules."* **SURVIVED**, all graphs.
* *Section 5a, with "trivial A_1" and the exclusion of rings of at least five positions.* `two_piece_iff`, `no_big_ring` and `ring_iff` settle the statements about puzzles. Not attacked. The name A_1 rests on the cited paper, which was not read here.
* *Section 5c, "each switch in exactly one rule".* True by the list of rules.
* *Section 2, exact visible length of `every_puzzle` and the sizes of `circuit_machine`.* Settled in Lean.
* *Statements about what the literature contains, and sections 3 and 4 about mazes and one rigid body.* Not attacked here, except item 7 above.
