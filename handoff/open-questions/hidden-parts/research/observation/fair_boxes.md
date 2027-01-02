# How to design a fair trick box

A trick box hides its parts. Some pushes are traps: a pin drops, a ball rolls into a pit, and the box can't be opened any more. When does careful play still always work?

## The answer in short

* **No trap at all.** Then the box is always fair, and careless play is harmless too. This is the only kind of box that can never be spoiled.
* **Traps with a warning.** If the player can tell before each push whether it is a trap, the box is fair. The warning may come half way through the push, as long as the push can then still be taken back.
* **Traps without a warning in every place.** If all other pushes can be taken back, there is one test: no group of starts may be *stuck*. A group is stuck when careful pushes never tell its members apart and never win.
* **Parts that help to find more parts.** If finds are never lost and never get in the way, there is no trap. To find n parts takes at most 1 + 2 + ... + n tries.
* **Where traps come from.** Every trap is a wrong choice between two pushes that compete. Check those pairs and no others.

A program tests small boxes: `python -B lab/hidden_box.py`. It prints traps, a winning plan or a proof that there is none, and the fewest windows that help.

Status words: **Lean-accepted** means checked in [FairBoxes.lean](../../proofs/FairBoxes.lean). **Written** means a complete proof below that nobody has read a second time. **Computed** means a finite check with its range.

## 1. Words

A box has finitely many states. A state holds the arrangement of the parts and everything hidden that never moves. A push either works or is blocked, and a blocked push changes nothing. After each push the player gets an answer. With *feel* the answer is the look and whether the push was blocked. With *silence* it is the look alone. N is the number of states and M the number of pushes.

A state is *alive* when the goal can still be reached from it. A *trap* is a push from an alive state to one that is not alive. A push is *careful* for a group of states when it is a trap for none of them. The *group* of a player is the set of states that he can't rule out. At the start it is a set of starts that look alike. The goal is *seen* when the look tells whether it is reached.

**Fair.** Some plan ends at the goal from every start, whatever the hidden parts are.
**Never spoiled.** After every play the player can still surely win.

## 2. The test

**Theorem 1 (Lean-accepted: `fair_iff`, `not_sure_iff`).** Call a group good when it lies inside the goal, or when some push leaves only good groups after every answer. Take the least such family. The box is fair exactly when every set of starts that look alike is good. The player can't surely win from a group exactly when the group lies in a family of groups, none inside the goal, such that after every push some answer leads back into the family. That family is a proof of failure that anyone can check.

*Proof.* A plan gives the group its pushes, and the pushes give a plan. Both directions are an induction. The groups that are not good form the family. ∎

**Theorem 2 (Lean-accepted: `test_iff`, `test_right`).** Work in rounds. Round 0 finds the groups inside the goal. Round n+1 adds the groups with a push whose answers all lead to groups found before. Round n finds exactly the groups from which n pushes are surely enough. After 2^N rounds nothing is added. So the program is right, and it also gives the fewest pushes.

*Proof.* A round that adds nothing is the last one. Every earlier round adds one of 2^N groups. ∎

**Time (written).** There are at most 2^N groups, and the answers to one push are found in N steps. With a counter for each pair of a group and a push, all rounds together take about 2^N · N · M steps. Only the groups that can occur need to be looked at. When the player never has more than k states in doubt, N^k takes the place of 2^N.

**Is there a fast test?** In general no fast test is to be expected.

**Theorem 3 (written).** To decide whether a box given as a table is fair is PSPACE-complete. It stays so when blocks are felt, the goal is seen, nothing else is seen, and every push except traps and the final win can be taken back.

*Proof.* Upper bound. A group never grows. Follow pushes that do not split the group until it lies in the goal or a push splits it. The way can be guessed with a counter up to 2^N. After a split the parts are smaller, so the recursion is at most N deep. This is polynomial space. Lower bound. Birget, Margolis, Meakin and Weil proved that the following is PSPACE-complete (Proposition 5.3): given inverse automata, is there a word that all of them accept? In an inverse automaton every letter is a partial one-to-one move and has a letter that undoes it. Put the automata side by side, and let the letters be the pushes. Where a letter is undefined, let it lead to a lost state. Add a push "open" that leads the accepting states to the goal and all others to the lost state. The starts are the initial states, and all states but the goal look alike. We may assume that every state can reach its accepting state. No push is blocked before the end, so the player learns nothing. He surely wins exactly when one word is accepted by all automata. ∎

For boxes in which pushes may also merge states, hardness is the theorem on careful words by Martyugin. So a designer should not hope to test every box. He should build by a rule that makes the box fair. The next sections give such rules.

## 3. Never spoiled means no trap

**Theorem 4 (Lean-accepted: `never_spoiled`).** Let the goal be seen and N be finite. The player can surely win after every play, even a careless one, exactly when no trap can be reached from a start and all starts are alive.

*Proof.* If a play ends in a state that is not alive, no plan helps. If all states that can be reached are alive, take them one after the other and append to one list a way to the goal for each. This list passes through the goal from all of them, and the player stops when he sees it. ∎

So with traps the best one can ask is fairness towards careful players. This matches a scale that is used for text adventures. Andrew Plotkin calls a game *merciful* if one can't get stuck, *tough* if one can get stuck but sees beforehand that a step can't be taken back, and *cruel* if this is not clear even afterwards. Section 4 is about boxes that are tough in this sense.

## 4. The warning rule

**Theorem 5 (Lean-accepted: `warned`, `traps_marked`).** Let the goal be seen, and suppose the look tells for every push whether it is a trap. If the goal is at most D pushes away from every alive state, one list of at most N · D pushes wins from every alive state. The player follows the list, leaves out the pushes that the look warns of, and stops at the goal. Blocks may be silent.

The same holds when the look warns of more than the traps, as long as the allowed pushes still lead from every allowed state to the goal within D pushes.

*Proof.* Leaving out the warned pushes gives a box without traps. Use the list of Theorem 4 in it. The player can follow it, because he sees which pushes to leave out. ∎

One bit for every one-way push is therefore enough as a warning.

## 5. Stuck groups

What if there is no warning at the place of the trap? The player can look for clues elsewhere. He must not fall into a trap on the way.

A group is **stuck** if every list of pushes that is careful for all its states gives the same answers for all of them and leaves some of them outside the goal.

**Theorem 6 (Lean-accepted: `fair_iff_no_stuck`, `careful_never_spoils`).** Let blocks be felt and the goal be seen. Suppose that for every push one fixed push takes it back, whenever it was neither a trap nor the final win. Then these are the same:

1. The box is fair.
2. No group of starts that look alike is stuck.
3. Every start is alive, and careful play in any order keeps the sure win. The player needs no plan beyond "make no push that could be a trap".

*Proof.* From a stuck group there is no sure win: a sure win uses careful pushes only, so the group stays together and never lies inside the goal. Now suppose that no group of starts is stuck. Take a push that is careful for the whole group, and one answer to it. If the states with that answer had led to a stuck group, the group before the push would have been stuck already. Either the push was blocked for all, and nothing changed, or it worked for all, and the same push takes all of them back. So no group that careful play can reach contains a stuck group. From such a group some careful list splits it or wins. Splits make groups smaller, so this ends. ∎

Statement 3 follows from this proof: after a careful push the group is again free of stuck groups, so there is a sure win from it. Conversely a player who always keeps a sure win has one at the start. (The Lean theorem is about one careful push. Repeating it is an easy induction.)

**All conditions matter.** In the example `flap` of the program a mark in the first room tells which drawer of the second room is safe, and a flap between the rooms can't be passed back. Passing the flap is no trap, since the right drawer is still there. But a player who passes it before he has looked at the mark can no longer be sure. The box is fair, and careful play in the plain sense spoils it. **Design rule: put no one-way door between a clue and the place where it is needed.**

**Pairs are not enough (Lean-accepted: `all_or_nothing`).** It is tempting to check pairs of states: which two must look different before which push? That is not the right question. Take n starts that look alike and n pushes, where push i is a trap at start i and wins at all others. If the player can rule out one start, any start, he wins. If he can rule out none, he can't. So every group but the full one is harmless.

## 6. Which windows make a box fair?

A window shows one yes or no fact about the state at all times.

**A window or a knob.** Instead of a window one can use a knob that turns when the fact holds and is felt to be stuck when it doesn't, and that changes nothing. Both make the same boxes fair (**written**). After each push the player can try all such knobs and knows what the windows would show. Conversely the windows tell him what the knobs would do. So the fewest felt stops of this kind are the fewest windows. The knobs cost more pushes.

**Theorem 7 (Lean-accepted: `windows_iff`).** Take a box as in Theorem 6 and a list of windows that could be cut. A choice of them makes the box fair exactly when it contains, for every stuck group C of starts that look alike, a window that shows different things for two states of C after some list of pushes that is careful for all of C. So the fewest windows are a smallest hitting set for these lists of helpful windows.

*Proof.* The box with windows also meets the conditions of Theorem 6. A group is stuck there exactly when it is stuck without windows and no chosen window ever splits it. ∎

**Theorem 8 (written).**

(a) *Choosing from a list is hard.* To find the fewest windows is NP-hard, already for boxes with two pushes in which each push ends the game. With k such doors in one box, no fast program gets within a factor (1 − a) ln k for any a > 0, unless P = NP.

(b) *A simple method.* Always cut the window that helps the most stuck groups that still have no help. This takes at most 1 + ln s times the fewest windows, when s is the number of stuck groups. In a box where each push ends the game, only the smallest stuck groups count. They have at most M states, so with n starts the factor is at most 1 + M ln n.

(c) *At most n − 1.* If all offered windows together make a box with n starts fair, then some n − 1 of them do. Here no condition on the box is needed. In general n minus the number of different first looks is enough. Some boxes need n − 1.

*Proof.* (a) Take sets F_1, ..., F_k of windows. Build k doors, and let the player see at which door he is. At each door the right push is 0 or 1, and the other is a trap. Window u shows the right push at the doors j with u in F_j, and nothing at the others. The player is safe exactly when each F_j contains a chosen window. That is the hitting set problem, or set cover seen from the other side. The factor is Corollary 1.5 of Dinur and Steurer. (b) The bound is the known one for set cover. If each push ends the game, a group is stuck exactly when every push is a trap for one of its states. Choose one such state for each push. They form a stuck group of at most M states, and a window that splits it splits the larger group. (c) Take a plan that wins with all windows. At each push the group falls into parts, by the answer. To tell p parts apart one needs at most p − 1 of the windows: add windows one at a time, each of which splits some part further. All splits together have at most n minus the number of first looks extra parts. With the windows chosen so, the player can follow the plan. For the last claim take n starts that look alike, n pushes, push i right at start i and a trap elsewhere, and window i showing only whether the start is i. Any two starts must be told apart, so at most one window can be left out. ∎

Hitting sets and the choice of sensors are an old subject. Yoo and Lafortune showed that choosing the fewest sensors is NP-complete for machines that are watched. Chatterjee, Chmelik and Topcu showed it for players with a bounded memory who move by chance. Theorem 7 says which sets must be hit here.

## 7. Windows of any kind: how many colours?

Now the designer may paint each state with a colour that is seen through one window. He decides what the colours mean.

**Theorem 9 (Lean-accepted: `paint_enough`, `paint_needed`. The form with N is written).** Let the goal be seen. One colour for each push is enough to make a box fair for all alive starts, with no more pushes than in the open. Some boxes with M pushes need M colours. Let M be at least 2 and N at least 4. Over all boxes with N states and M pushes, played from all alive starts, the most colours ever needed is the smaller of M and N − 2.

*Proof.* Paint each state with the next push on a shortest way. The player obeys. If M is larger than N − 2, give each state its own colour. The goal has its own look. A box without a trap needs no colours by Theorem 4, and a box with a trap has a state that is not alive. So N − 2 states are left. For the lower bound take n starts and n pushes, where push i wins at start i and is a trap elsewhere. Two starts of the same colour get the same first push, and it is wrong for one of them. There N = n + 2. For other N and M make n the smaller of M and N − 2, and repeat some of the pushes or some of the starts. ∎

* **Is one yes or no window enough?** Not always. With c colours needed, one needs the logarithm of c to base 2, rounded up. So two pushes are served by one window, and four pushes by two.
* **One window and a dial (written).** One window is always enough if the box also has a free dial with k stops, where k is the logarithm of M to base 2 rounded up, and the window shows at stop i the i-th digit of the next push. Before each push the player turns the dial through its other k − 1 stops. This costs at most k times as many pushes as in the open. Fewer looks are not always enough: in the box of the proof, after j turns the player has seen j + 1 yes or no facts and can be on at most 2^(j+1) branches, and he needs M of them.
* **When each push ends the game (written).** Then the fewest colours are the fewest pushes such that every start is won by one of them. This is set cover, so it is hard to find in general. The simple method is within 1 + ln n.

## 8. Boxes in which finds are never lost

Makers call them sequential discovery puzzles: a stick reaches a hook, the hook pulls out a key.

**Theorem 10 (Lean-accepted: `growth`, `growth_no_trap`, `tool_no_trap`).** Suppose that no push loses a find, that more finds never spoil the effect of a push, and that more finds never spoil the goal. Then a list that wins now still wins after any other push. So there is no trap, and no push makes the rest longer.

*Proof.* After the extra push at least as much is found. This stays so during the whole list. ∎

For parts that come free one by one this is the theory of **antimatroids**. The sets of parts that can be found form an antimatroid: a part that is once free to be taken stays free until it is taken. Every order of discovery can be completed, and all complete orders end with the same set. This is standard, see Korte, Lovasz and Schrader.

**The price of not knowing.** The player sees which parts are free but not which one comes next.

| What the player has | Pushes that find n parts in the worst case | Status |
| --- | --- | --- |
| Feels blocked pushes | exactly 1 + 2 + ... + n = n(n+1)/2 | Lean-accepted: `tries_enough`, `tries_needed` |
| Follows one fixed list | exactly the length of the shortest list that contains all orders of n things: 1, 3, 7, 12, 19, 28, 39 for n = 1 to 7 | condition Lean-accepted: `order_run`, `list_serves`. Numbers known |
| Feels, and holds only one tool at a time | exactly n(n+1)/2 tries and n − 1 changes of tool | written, computed for n up to 3 |
| Feels, and only wants one known part of the n | exactly n(n−1)/2 + 1 | written |

*Proof of the first row.* Try every part that is not yet found. After each find begin again. With r parts left this needs at most r tries, since one of them must come free. Nobody can do better. Let the parts come free in one hidden order. As long as two or more parts are untried since the last find, the next part may be one of the others, so the try may be blocked. *Second row.* If each part needs all earlier ones, a list finds all parts exactly when it contains their order as a subsequence. A list that contains every order contains one that works in the given box, and its extra pushes do no harm.

*Third row.* Model: a part that is found is a tool from then on, each tool opens certain parts whatever else is found, and the bare hand is tool 0. Changing the tool in the hand costs one push. Plan: keep one tool in the hand and try it on all parts that are left. Then change to a tool that was not used yet. The first hand has at most n parts to try, the next at most n − 1, and so on. So there are at most n(n+1)/2 tries and n − 1 changes. For the lower bound let each part open only with the part found just before it. A try with an older tool is blocked. A try with the newest tool may be blocked as long as another part has not been tried with it. So each of the n stages costs as many tries as parts are left, and each stage after the first needs a new tool in the hand.

*Fourth row.* Try the other parts first, and the wanted part only when all others are found or blocked. If this happens with r other parts left, the last round costs r + 1, and the earlier ones n − 1, n − 2, ..., r + 1. The sum is largest when all others are found first. For the lower bound let the other parts come free in a hidden order and the wanted part last. ∎

For large n a fixed list costs about twice as much. The shortest list has about n² places. Upper and lower bounds are known, and the exact length is open. A known problem from a Soviet olympiad of 1976 asks for a proof that a list with all orders has at least n(n+1)/2 places. The first row explains this number: a list can't beat a player who feels.

## 9. Tools that are used up, and the smallest breach

Two pushes **compete** at a state if both work there but can't be made one after the other in both orders with the same result.

**Theorem 11 (Lean-accepted: `trap_competes`, `no_compete_no_trap`, `no_compete_no_delay`).** Suppose that a win is never lost again. If a push m is a trap at a state, then on every winning way from there is a place where m competes with the next push of that way. So a box without competing pushes has no trap, and no push makes the rest longer.

*Proof.* Make the push m first and then follow the winning way. As long as m does not compete with the next push, both can be exchanged, so the two plays stay one push m apart. If they never compete, the wrong play wins too. ∎

* **Tools that are used up are harmless as long as each has one use.** If no tool or token is taken by two different pushes, and no push undoes what another needs, no two pushes compete. The price of not knowing stays n(n+1)/2 for n such pushes (**written**): once a push works it keeps working until it is made, so the proof of the first row applies.
* **Tools that must be put back are harmless** if every push can be reversed. The hand of section 8 is harmless too: every tool that was found can be taken again, so nothing is lost.
* **The smallest breach.** One tool that is used up and fits two places. The box has three states: tool in hand, treasure, nothing left. This is smallest: a trap needs a state, a goal and a lost state, and by the theorem two pushes.

This is the exchange property of systems in which steps never switch each other off. It is called persistence for Petri nets, and it is behind the theorem that the order of moves in a chip-firing game does not matter.

**Design check.** List the pairs of pushes that can be open at the same time and that use the same pin, pocket or piece. Every trap sits in such a pair. Each pair needs a warning. Nothing else does.

## 10. Drop with a warning

One-way parts make a trick box exciting. They need not make it unfair.

**Theorem 12 (Lean-accepted: `half_way`).** Suppose every main push can first be made half way. There the look or the feel tells whether the full push would be a trap. From half way a push that would be a trap can be taken back, and the box is as before. A push that is safe can be finished. Then the box is fair. If the goal is seen and at most D main pushes away from each of the N alive resting states, one list of at most N · D main pushes serves all of them. Each costs two pushes, and a player who feels nothing but the warning and sees nothing but the goal can follow it.

*Proof.* Half way, the player learns what the look tells him in Theorem 5. ∎

In Lean the warning is part of the look. A warning that is felt is the same thing with the feeling counted as part of the look.

**When must the warning come?** Let a push have a depth from 0 to 1. In state s the part can be drawn back as long as the depth is less than r(s), the point of no return. When the depth is 1 the push is finished. At each depth the player gets a reading, a look or a resistance. It depends only on s and the depth, on the way in and on the way back.

**Theorem 13 (written).** Let K be a finite group of states. A player who knows only K can make the push so that it is finished in all states where it is safe and taken back in all states where it is a trap if and only if for every safe state s and every trap state t of K the readings of s and t differ at some depth less than r(t).

*Proof.* If the readings of s and t agree at all depths less than r(t), the player does the same in both. Either he turns back before r(t), and the push is not finished in s, or he goes on and is lost in t. Now suppose the condition holds. Push on slowly and turn back as soon as all states that still fit the readings are trap states. If t is the real state, each safe state is ruled out at some depth less than r(t). There are finitely many, so he turns back before r(t). If s is the real state, he never turns back and finishes the push. ∎

If a dropped pin can be noticed when one draws back, drawing back is a clue of its own. Then the condition is still enough, but it may not be needed.

So the warning must come before the point of no return of the *bad* case. For the good case it may come later. The pin may already have dropped safely, if the bad pin would have rubbed before that depth.

This fits what solid parts can do. In a box with ideal guides a push that stops or rubs at depth u can be taken back at a cost of 2u, with everything as before ([withdrawal law](../universal/hidden_parts.md)). A rubbing spring ahead of the drop is such a stop.

## 11. What this means for a maker

1. Write down all one-way pushes. For each ask: what does it compete with? If nothing, it is harmless.
2. Give each of the others a half way place that feels different when the push is wrong. Put this place before the drop.
3. Or put a clue elsewhere. Then make everything between the clue and the trap reversible.
4. Let found tools stay found, or give each tool that is used up a single use.
5. Do not make the player try too many things in the dark. Five hidden parts in a hidden order can take 15 tries.
6. Run the program on a table of the box. If it says "no", it names a group of starts that can't be told apart. Put a window there.

Fair is not the same as good. A box whose every trap is marked can be dull. The [guide to good puzzles](../../guides/finding_good_puzzles.md) asks that one can see or feel what stops a move and that wrong turns teach something. A half way place does both.

## 12. Checks

`python -B -m unittest lab.test_hidden_box` runs in about two seconds.

* The solver agrees with plain recursion up to 3 pushes on up to 400 random boxes with 3 states and two ends, with feel and in silence.
* Theorem 4 on up to 400 random boxes with 4 states and two ends.
* Theorems 6 and 7 on up to 500 random boxes with 5 states, two ends, 3 pushes and all choices of 3 windows. Stuck groups were found by a separate search.
* Theorem 8(a) on 60 random boxes with four doors, Theorem 9 for up to 4 pushes.
* The table of section 8: with feel 1, 3, 6, 10 and fixed lists 1, 3, 7, 12 for n up to 4. One tool in the hand: 1, 4, 8 for n up to 3, and the plan on all tables of tools and parts for n up to 3.

Starts in which the goal is out of reach were left out of the random boxes. Boxes without any start left were skipped.

The program comes with five boxes that could be real objects: a coin in a lid, a pin with a half way stop, a marble maze with a pit, a drawer behind a flap, and a box with stick, hook and key. Nobody has built them.

## 13. What was known

* Searching through sets of possible states is standard for games with hidden states. It is described in [hidden state](../background/hidden_state.md). That such groups never grow when pushes have one result is used by Bonet, https://arxiv.org/abs/1205.2659.
* J.-C. Birget, S. Margolis, J. Meakin, P. Weil, PSPACE-complete problems for subgroups of free groups and inverse finite automata, 2000, [text](https://u.cs.biu.ac.il/~margolis/papers/My%20recent%20papers/Pspace%20complete%20problems%20for%20subgroups%20of%20free%20groups%20and%20inverse%20finite%20automata.pdf), Proposition 5.3. Read through a summary of the text that quotes the statement.
* P. Martyugin on careful words, https://doi.org/10.1007/s00224-013-9516-6, as recorded in the index. Not read again.
* T.-S. Yoo, S. Lafortune, NP-completeness of sensor selection problems arising in partially observed discrete-event systems, IEEE Transactions on Automatic Control, 2002. Title and search summary only.
* K. Chatterjee, M. Chmelik, U. Topcu, Sensor synthesis for POMDPs with reachability objectives, https://arxiv.org/abs/1710.00675, Theorem 1. Read through a summary that quotes the statement.
* I. Dinur, D. Steurer, Analytical approach to parallel repetition, https://arxiv.org/abs/1305.1979, Corollary 1.5. The statement was read.
* The bound p − 1 in Theorem 8(c) is close to [Bondy's theorem](https://en.wikipedia.org/wiki/Bondy%27s_theorem) of 1972. Title only.
* B. Korte, L. Lovasz, R. Schrader, Greedoids, Springer, 1991. Definitions checked in the [article on antimatroids](https://en.wikipedia.org/wiki/Antimatroid). The book was not read.
* Lists with all orders: https://oeis.org/A062714, and S. Radomirovic, A construction of short sequences containing all permutations of a set as subsequences, [2012](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i4p31/pdf), Corollary 10 for the upper bound n² − 7n/3 + 19/3. Its introduction cites the lower bound of Kleitman and Kwiatkowski.
* L. H. Landweber, E. L. Robertson, Properties of conflict-free and persistent Petri nets, Journal of the ACM 25, 1978. Citation only. On chip-firing games and antimatroids with repetition see [M. Baker's article](https://mattbaker.blog/2021/12/03/firing-games-and-greedoid-languages), which cites A. Bjorner, L. Lovasz and P. Shor.
* A. Plotkin, [the cruelty scale](https://eblong.com/zarf/essays/cruelty-revisited.html).

No earlier result was found for stuck groups as an exact test, for the hitting set form of Theorem 7, or for Theorem 13. About a dozen web searches were made, and the library was searched. This is not a claim that there is none.

## 14. Limits and open questions

* Boxes are finite tables. Force, friction, chance and parts that move on their own are left out.
* Theorem 6 needs one push that takes a push back in all cases. If the way back differs from case to case, the player may not know which one to use. The pin with a half way stop is such a box. It is fair by Theorem 12.
* **How hard is it to find the fewest windows in general?** It is NP-hard and can be done in polynomial space. Nothing between is proved.
* **How many pushes does a fair box need when everything but the traps is reversible?** Without traps N · D is enough. With traps the careful lists can be long, since the test is PSPACE-complete. A sharp bound would tell which traps make a box tedious.
* **Which colouring is best for a given box when the player has a memory?** The fewest colours can be less than the number of pushes in use.
