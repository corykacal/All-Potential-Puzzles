# A sharp window length for monotone braid puzzles

[Alexei Vernitski's *There are hard braids*, question 4](https://arxiv.org/pdf/2611.27472#page=29) asks whether one finite collection of non-increasing moves can untangle every member of his family $W_k$. We obtain a **negative answer for fixed word replacements**. The shortest sufficient maximum input length is exactly $2k+2$, even when a move can use all the strands at once.

[Proposition 23](https://arxiv.org/pdf/2611.27472#page=15) gives this threshold for two-generator replacements. The new step is a local rigidity lemma for four strands. It rules out progress by any bounded set of generators on a short enough window. The upper bound uses Vernitski's slide.

## Rules and statement

Number adjacent crossings from the left. A positive generator passes the left strand over the right one and a negative generator uses the opposite crossing. A physical interpretation is a panel of cords held at their ends. Select a consecutive strip of at most $M$ crossings and replace it by any braid representing the same braid group element, with at most as many crossings. Allow all generator positions. The goal is an empty diagram. Price a solution by the largest number of crossings in a strip it replaces. This concerns the diagrams before and after each move. A continuous manipulation inside the strip need not maintain that bound.

Write $a,b,c$ for consecutive positive generators in that order. Use $\epsilon=\pm1$, $U=a^\epsilon c^{-\epsilon}$, $Y=U b^q U^{-1}$ and
$$
w_\epsilon(p,q)=b^{-p}Y b^pY^{-1},\qquad m=\min(|p|,|q|)\ge2 .
$$
Each power expands to individual crossings. The family in the question takes the first three generators, positive $\epsilon$ and $p=q=2k$, up to commuting the two distant letters in each separator. Those swaps cost a window of two. See [One Bight](../puzzles/hand_bight.md#exact-cost) for the printed order and the prices when insertions are allowed.

**Theorem.** The smallest sufficient $M$ for this word is $m+2$. The lower bound survives free cyclic shifts and taking the reversed inverse word. The upper bound needs neither. Thus no finite list of fixed pairs of words used as non-increasing substitution rules suffices for all $W_k$. The result does not treat a finite list of algorithms or schemata with variables matching arbitrarily long strings.

## The local rigidity lemma

Read a word from left to right with strands labeled by where they start. For each unordered pair of labels count positive crossings minus negative crossings between those labels. The vector is invariant under braid equality, including for nonpure braids with the same labeled start. Insertion or deletion of an inverse pair adds zero, a distant commutation only exchanges two events, and the defining braid relation crosses the same three pairs once each with the same sign. The endpoint permutation also agrees, so the labels handed to the suffix agree.

Consider any word
$$
D=b^r\,a^\eta c^\xi\, b^s,\qquad r,s\in\mathbb Z,\quad\eta,\xi\in\{-1,1\},
$$
including either order for the middle two letters. **The only equal words of length at most $|D|$ are these two orders.**

Label the outer strands $L,R$ and name the two inner strands $X,Y$ in their order *after* the first power. Its crossings all use the pair $XY$. The middle letters use $LX$ and $YR$ once each. The last power crosses $LR$ only. All four pair types are different and each has just one sign. The sum of absolute signed counts equals $|D|$. Any no-longer representative must attain this lower bound, so it must have precisely these crossings with precisely these signs. In particular extra strands cannot participate.

Before the first side crossing the outer strands cannot meet. After $LX$ occurs first, the order is $X,L,Y,R$. The only possible next event is $YR$, since $XY$ and $LR$ are separated and $LX$ is spent. If $YR$ is first the argument is symmetric. After both side crossings the order is $X,L,R,Y$. The inner strands can never meet again, since the outer two can only swap with each other. Thus every $XY$ event must precede both side crossings, and every $LR$ event must follow them. The inventory specifies the word up to the commuting pair. The reasoning includes zero-length runs.

The same assertion for a factor of $D$ follows by making its replacement in the full word. If the full word changes order, the factor must contain both side letters because both positions change.

## The sharp boundary

Close the starting word under reordering the two letters inside each separator $U$ or $U^{-1}$, cyclic shifts and reversed inversion. This is the family used in [Vernitski's Theorem 6](https://arxiv.org/pdf/2611.27472#page=5). Between consecutive separators are runs of $b$ or its inverse of lengths $|p|$ and $|q|$ alternately. Any cyclic window meeting two separators has at least $m+2$ letters. A shorter window is a factor of a word $D$ above, even when it cuts off one or both ends of a separator. By rigidity its only possible change exchanges the two letters of that separator. We remain in the same family, and the length never drops.

For the converse, [Lemma 5](https://arxiv.org/pdf/2611.27472#page=4) slides a single $b^{\pm1}$ past $U b^h U^{-1}$ with length-preserving replacements on at most $|h|+2$ letters. For example for $\epsilon=1$ rewrite $c^{-1}b^h c$ as $bc^h b^{-1}$. In $bY$ the initial $bab$ flips to $aba$, then commute $a$ across $c^h$, flip $ab^{-1}a^{-1}$ to $b^{-1}a^{-1}b$ and undo the power replacement. This yields $Yb$ when $h=q$. Exchanging $a,c$, reordering the outer pair, inverting the individual signs and reversing the sequence of moves give the other slides.

* If $|q|\le |p|$, slide the $b^p$ letters to the left through $Y$ to cancel $b^{-p}$, then cancel $YY^{-1}$.
* Otherwise write the entire word as $b^{-p}U b^q Z b^{-q} U^{-1}$ with $Z=U^{-1}b^p U$. Slide $b^q$ right across $Z$ and cancel it. The adjacent copies of $U$ and its inverse and then the opposite powers cancel freely.

Both protocols meet the lower bound. At $k=1,2,3$ the least window lengths are $4,6,8$. Any fixed finite list stops working once $2k+2$ exceeds its longest input.

## Checks

[BlockOrder.lean](../../proofs/BlockOrder.lean) proves saturation of the crossing counts, the two allowed orders, and their realizability from the specified row. The identification of signed pair counts as a braid invariant, passage from local factors to all windows and the upper bound using the slide are mathematical arguments outside that file.

[The independent checker](../../lab/test_braid_window.py) exhausts adjacent swaps consistent with each short window's signed pair counts. This gives a superset of all equivalent words of no greater length for these windows. It also replays both monotone protocols under the specified window cap. Run **python -B lab/test_braid_window.py**. The mathematical argument above is for all exponents, and the checks are finite. The result is a proposed solution under the stated rule interpretation. Independent review and historical priority remain open.
