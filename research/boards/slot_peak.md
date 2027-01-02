# The most expensive rule for reversible buttons

Consider one token, $k\ge2$ buttons, and $k$ possible colors. A button always applies its own permutation of the slots. Each slot has one fixed color. A table prescribes what the player sees after **every** sequence of up to $H$ presses, including the start. Reset by returning the token to its starting slot. The cost is the number of slots, with no other memory. A referee enforces the limit. This is the [permutation model](delay_colors.md). The [self-inverse version](flip_colors.md) has a different domain.

**How close can a rule come to requiring one slot for every input?** At five presses on two buttons, there are 63 inputs. The worst rule needs 57 positions, and only 84 of the $2^{63}$ binary tables are that expensive. One way to get there is to show the last button, except that all positive runs of button 0 alone show 1. Start at 0. This takes just **four ordinary states** to specify. Use the start, the all-zero run, and the two possible last letters after a 1.

## Exact peak

Write $B_d=1+k+\cdots+k^{d-1}$ with $B_0=0$. The largest minimum cost over all tables is

$$
B_{H+1}-\begin{cases}
H & H\le 2 \text{ or } (k,H)=(2,3),\\
H+1 & \text{otherwise}.
\end{cases}
$$

The [compiler](../../lab/delay_colors.py) builds a device attaining the minimum for any particular table. Here is a dual way to prove that a smaller device cannot work. It makes the maximizers visible.

## A reverse policy counts slots

A depth-$t$ signature of a prefix gives the colors after every suffix of length at most $t$. It is defined when the prefix has length at most $H-t$. A reverse policy $d_t$ gives a single button or a blank for each such signature at each $0\le t<H$.

Start at any word in the table. For $t=0,1,\ldots,H-1$ read $d_t$ at the current word's depth-$t$ signature. A blank leaves it unchanged. A letter erases the last letter, which must match it. Lose this word on any mismatch, missing signature or failure to finish at the empty word.

**Duality.** The minimum number of slots equals the maximum number of words that survive one policy.

To see this, read the [slot recurrence](delay_colors.md#count-by-remaining-suffixes) forward. Pad inputs to exactly $H$ steps by allowing a blank anywhere, with no effect. Starting at one copy of the empty prefix, count padded paths reaching each successively shallower signature. In a step from depth $t+1$ to $t$, keep exactly those arrivals at signature $S$ whose last action is $d_t(S)$. For each action the arrival count is the sum over the preceding signatures that map there. This works since a depth-$(t+1)$ signature determines the depth-$t$ result of every letter and of doing nothing.

The slot recurrence takes the maximum of these sums separately at each destination. Thus one policy attains all the maxima simultaneously by induction, and no other policy can exceed them. Forget the blanks. From any surviving unpadded word the action at each reverse step is forced. It has a unique surviving padding, and the reverse procedure reconstructs precisely that padding. This proves duality. In particular, a surviving word counts once regardless of how much shorter it was than $H$.

## Why a path of exceptions is necessary

Let $L$ be the number of lost words for the best policy. For $H\ge5$ consider $L\le H+1$ to classify equality too. For $1\le H\le4$ suppose $L$ is **strictly smaller** than the stated loss, seeking a contradiction.

At $t=0$ there are at most $k$ colors. Omitting a letter loses all $B_H$ words ending in it, too many in each case. So the first decision is a bijection. Rename colors so $d_0(c)=c$. Mark the empty word and every nonempty word whose color differs from its final letter. All marked words are lost. This already suffices for $H=1$.

Call a depth-$t$ signature **plain** when all its proper descendants through that depth have their last-letter colors. Its root color $c$ can be anything. Denote this signature by $S_t(c)$. A key inequality throughout our assumed range is

$$
B_t+k^{H-t-1}>L \qquad(1\le t<H).
$$

Indeed $B_t\ge 2t-1$ for $t\ge1$ and $k^j\ge2j$ for $j\ge0$. The sum is at least $2H-3$, sufficient from $H=5$. At $H=2,3,4$ its minima over $t$ are respectively $2,1+k,1+2k$.

**Claim.** Suppose a marked node $u$ has a plain depth-$t$ signature, $0\le t<H$. Then every descendant through distance $t$, including $u$, is lost.

Proceed by increasing $s=1,\ldots,t$. The previous losses comprise all $B_s$ words at distances strictly less than $s$ below $u$. We force $d_s(S_s(c))=c$ for every color when $s<t$, and for the color of $u$ when $s=t$.

Consider the $k^{H-s-1}$ prefixes at level $H-s$ ending in $c$. Their subtrees are disjoint. If the decision were different, each subtree would contribute a loss. Either there is a marked node in it or its root is correct and plain, so every full-length extension there fails. A full-length word needs to erase a letter on **every** step. Even if the signature never occurs, the marked-node case applies in every subtree.

These charges are new. The only marked node among the previous $B_s$ losses is $u$. It lies above the candidate level unless $|u|=H-s$, which requires $s=t$. Then $u$ cannot be a candidate since it does not end in its own color. All previous losses have length less than $H$. Thus a different decision violates the inequality.

Now a word exactly $s$ steps below $u$ must delete its last $s$ letters, one per step, by the earlier forced decisions on plain signatures. At $u$ the decision is to delete its color, which fails. This proves the claim.

Start at the root and repeatedly choose a nearest strictly lower marked descendant while one exists. If the root is the only mark, apply the claim through $H-1$ to lose $B_H$ words, too many. Otherwise for every jump of distance $d$ charge the $B_d$ losses through distance $d-1$ from the earlier mark. At the last mark at level $j>0$ charge $B_{H-j+1}$ through the leaves. The depth ranges are disjoint and the indices of the charges sum to $H+1$. Since $B_d\ge d$ for positive $d$, with equality only at one, $L\ge H+1$. This contradicts the assumed strict improvement in the short cases. For $H\ge5$ equality forces unit jumps and no other losses. Exactly the prefixes of one length-$H$ word are marked.

## Sharp examples at every horizon

Start at color 0. Except where specified, give every positive word its last letter as color. For $H=0$ there is just the start. For $H=1$ change the single letter 0 to color 1, forcing all $k$ colors. For the others set $d_0(c)=c$.

* At $H=2$ change only 00 to color 1. At $t=1$ leave the root alone, delete 0 at prefix 0 and delete the color elsewhere. The root and prefix 0 differ on their first child. Only the empty word and 00 fail.
* At $k=2,H=3$ change only 000 and 100 to color 1. At $t=1$ stay on plain color 0 and delete the color otherwise. At $t=2$ stay at the root and delete the color at both children. The root is plain through depth two and its 0 child is not. The policy loses just the root and the two changes.
* Otherwise change every $0^i$ for $1\le i\le H$ to color 1. At each $t\ge1$ inspect the first children. If the 0 child has color 1, stay on color 0 and delete 0 on color 1. Else delete the current color. This retains every unmarked word. The root and the $H$ changes are the only losses.

## The exact binary maximizers

Suppose $k=2,H\ge5$. Rename colors according to the first decision. Write $r$ for the root bit. Mark one path $p=p_1\cdots p_H$ as above, flipping the color from $p_j$ to $1-p_j$ on each positive prefix of length $j$. **Exactly** the following paths attain the peak.

> Whenever a nonempty proper suffix of $p$ is also a prefix, the bit just before that suffix must be $r$.

In word terminology such a suffix is a border. For instance at $H=5$ with root 0, 00000 works, but 01010 fails because the final 010 follows a 1.

**Necessity.** Every unmarked word must survive. A surviving single letter forces a blank at the root at every positive reverse step. For $1\le j<H$ the marked prefix of length $j$ has the same depth-$(H-j)$ signature as the root precisely when

$$
1-p_j=r,\qquad p_{j+1}\cdots p_H=p_1\cdots p_{H-j}.
$$

Indeed the positions of the flipped descendants record exactly the continuation of the path. In that case take a full extension of the prefix that leaves the marked path immediately. It must survive, yet it reaches this signature with no spare steps and must take a blank. The condition excludes exactly these collisions.

**Sufficiency.** At positive reverse steps stay on the root signature. At any other signature, if both children have their last-letter colors delete the current color. Otherwise delete its complement. Every unmarked word first deletes letters off the marked path. On reaching a positive marked prefix of length $j$ at step $s\ge1$, it can wait until its signature differs from the root. This happens by step $H-j$ by the condition, leaving at least $j$ steps to delete $j$ letters. The same reasoning repeats at every shorter prefix. Once at the root it stays there. Every unmarked word therefore survives.

The first color permutation is unique since reversing it swaps marked with unmarked positive words, and fewer than half are marked. The two root choices give equal counts by exchanging both letters and colors. Multiply the count for normalized root 0 by four to obtain the total.

| Press limit | Worst slots | Paths for root 0 | All maximizing tables |
|---:|---:|---:|---:|
| 5 | 57 | 21 | 84 |
| 6 | 120 | 39 | 156 |
| 7 | 247 | 78 | 312 |
| 8 | 502 | 151 | 604 |

At four presses the same path test finds 11 normalized maximizers but misses 32 others. There can be at most four positive marks since the loss is five, and normalization is still unique. The [finite search](../../lab/test_slot_peak.py) checks every subset of at most four positive marks among 30 nodes at root 0. Sixteen maximizers have two marks and sixteen have four marks off a single path, in addition to the eleven paths. That gives 172 tables before normalization.

## Every maximizer with more colors

The same proof forces a single path whenever $H\ge5$, or $H=4,k\ge3$, or $H=3,k\ge4$. Indeed in the two additional ranges $B_H$ and every split bound strictly exceed $H+1$, so we can again assume $L\le H+1$ throughout.

Let $e_i$ be the incoming letter at marked prefix $i$ and let $e_0$ be a blank. Choose a color $c_0$ for the root and a changed color $c_i\ne e_i$ on each positive marked prefix. All other nodes show their incoming letter. With the first decision normalized, the complete test for maximality is

> For every $0\le i<j<H$, if marked prefixes $i,j$ have identical depth-$(H-j)$ signatures, then $e_i=e_j$.

**Necessity.** For any $1\le s<H-j$, each color occurs at a plain unmarked prefix at depth $H-s\ge j+1\ge2$ outside the path. There is only one marked prefix at that level. All full-length continuations of these plain prefixes must survive. This forces the plain decision at each earlier step to delete the color.

Take two off-path extensions of length $H-j$ starting from the marked prefixes $i,j$, leaving the path immediately. Both must survive. Both erase the extension by the preceding observation and the first decision. At step $H-j$ the second has no spare steps and must erase $e_j$. If the two signatures coincide the first must do so too, impossible when $i=0$ or $e_i\ne e_j$.

**Sufficiency.** At a positive step erase the color on plain signatures. On any other signature use the incoming action if all marked occurrences agree, and a blank if they disagree. A marked prefix $j$ can wait through ambiguity. At step $H-j$ no longer prefix can have a signature of that depth, so the condition forces agreement. This leaves enough time for all the erasures by the same argument as in the binary case. At the root the action is always blank.

**Search without building the tree.** Equality of the two signatures means $c_i=c_j$ and the next $H-j$ pairs of letter and changed color agree. Compute common prefix lengths of these tails by comparing their first pairs and reusing the answer one place to the right. The function `marked_ok` takes $O(H^2)$ comparisons and $O(H)$ memory, even though there are $B_{H+1}$ outputs. Any distinct normalization changes at least two letters, so at least $2B_H-H>H$ positive words become marked. Thus there is just one normalization.

The tests compare all $6^4=1296$ ternary paths of length four with changed colors and normalized root 0 against the exact compiler. There are 1,146 winners, or $1146\cdot 3\cdot 3!=20628$ tables including every root and color permutation. For four colors at length three the corresponding counts are 1,668 of 1,728 and 160,128 tables.

## Evidence and limits

~~~python
from itertools import product
from lab.slot_peak import peak, hardest, border_ok, exceptional
assert peak(2, 5) == len(hardest(2, 5).compile(5).colors) == 57
assert sum(border_ok(w, 0) for w in product(range(2), repeat=5)) == 21
bad = exceptional((0,1,0,1,0))
assert sum(bad.minimum(5).values()) < 57
~~~

Run `python -B lab/test_slot_peak.py`. The [implementation](../../lab/slot_peak.py) recovers a policy from the previous compiler, checks its surviving words by direct deletion in the tests and replays the compiled devices on all inputs for $2\le k\le5$ through horizon five. The path test is compared with exact minima through horizon eight.

[PeakCharge.lean](../../proofs/PeakCharge.lean) checks the arithmetic inequality including the small cases and the equality condition on the distance sum. It also locates the minimizing split at $\lfloor H/2\rfloor$.

[PeakPath.lean](../../proofs/PeakPath.lean) proves necessity and sufficiency of the binary border test for a normalized policy retaining every off-path word. It checks the actual signatures and an explicit policy, the exact lost set and its size, color exchange, and duplicate-free enumeration. The theorem `census` computes 11, 21, 39, 78 and 151 normalized paths at horizons four through eight. Slot-count duality, forcing the single path, uniqueness of the first decision and the more general color criterion remain external to Lean.

[Câmpeanu, Sântean and Yu](https://cs.smu.ca/~nic.santean/art/covertcs.pdf) study finite cover automata with ordinary deterministic transitions. [Lavado and Prigioniero](https://air.unimi.it/retrieve/dfa8b9a3-31c8-748b-e053-3a05fe0a3a96/concise_revdfa.pdf) study reversible automata recognizing languages over all lengths. [Nayak](https://arxiv.org/pdf/quant-ph/9904093#page=6) uses the last-letter language in quantum lower bounds. Our question fixes complete permutation buttons, a finite horizon and as many available colors as buttons. We have no claim of historical priority. No physical trials were made.
