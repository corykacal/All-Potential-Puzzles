# When every reduced instruction needs its own slot

**With $k$ self-inverse buttons and $k$ colors, the worst rule forces the entire reduced-word ball, except at three small radii.** One fixed rule per alphabet attains the full size at every sufficiently large radius. No rule attains the maximum at every radius.

Use the [flip model](flip_colors.md). A button swaps disjoint pairs of slots and leaves unpaired slots fixed. Start one token at a designated slot and report its terminal color. Reset by replaying the presses backwards. The input specifies every answer through $H$ presses, consistent with deleting consecutive equal letters. The cost counts slots with no auxiliary memory or clock. The referee limits the presses. Routes and fabrication are outside this model.

Let $k\ge2$, $H\ge0$. The number of reduced words, including the empty word, is

$$
T(k,H)=1+k\sum_{j=0}^{H-1}(k-1)^j.
$$

The **maximum of the minimum slot count** over the allowed tables is

$$
\begin{cases}
T(k,H)-1 & H=1,\ H=2,\ \text{or }(k,H)=(2,3),\\
T(k,H) & \text{otherwise}.
\end{cases}
$$

For three buttons and three presses this is 22 slots. For two buttons and four presses it is nine. The mechanism alone already cancels more words than [general permutation buttons](slot_peak.md) do. After that cancellation even a tiny color rule can prevent *every* further identification.

## Nine positions and ten histories

Label nine positions 0 to 8, colored in order $0,0,1,1,0,0,1,2,2$. Start at position 0. Follow the indicated pair or stay if there is none.

| Button | Pairs |
|---|---|
| 0 | 0 ↔ 1, 2 ↔ 4, 3 ↔ 5 |
| 1 | 0 ↔ 2, 1 ↔ 6 |
| 2 | 0 ↔ 3, 1 ↔ 7, 2 ↔ 8 |

The rule through two presses reports the last button of the reduced word, except the empty word gives 0 and a lone **2** gives 1. Which two reduced instructions finish in the same position? **2** and **21** both reach position 3. To preserve the rule through three presses these positions must split. Appending **2** gives the empty word on one side and **212** on the other.

## What full size requires

The tree of reduced words joins $u$ by button $a$ to $ua$ after cancellation. Its radius-$H$ ball always works by fixing missing directions at the leaves. Call a table **full** if no two different words of this ball can reach the same slot in any realization. This is equivalent to requiring $T(k,H)$ slots. Every slot used through the horizon comes from some word of the ball. After discarding unvisited slots, fix any newly missing pairs at their surviving ends. Those cuts cannot change the required outputs.

Suppose $H\ge1$ and the table is full. Leaves reached by different final buttons must have disjoint sets of colors. Otherwise one can identify two matching leaves and keep both incident edges since their buttons differ. There are $k$ buttons and $k$ colors, so rename colors uniquely to make each leaf report its final button. Call this the **normal** color. Every parent of leaves must differ from all its children, or one could absorb a child as a fixed point. Hence for $H\ge2$ the penultimate layer is also normal. At $H=1$ there is no color left for the root, and the maximum $k$ is attained simply by using every color.

**Persistence.** Once a full table has a normal outer layer, appending another normal layer keeps it full. Indeed all old slots are distinct. Leaves reaching the same slot have the same last button $a$, and reversing it identifies their parents, so the leaves were identical. If a new leaf reached an old slot with color $a$, pressing $a$ there must take it to the leaf's parent. At the old boundary that button goes inward by normality. Further in, it could reach the old boundary only at a word ending in $a$. Both are impossible since the leaf's parent ends in a different button.

At $H=2$ full size would force both positive layers normal. Let $r$ be the root color. Fix button $r$ at the root and omit its whole child subtree. Deleting an initial $r$ preserves every required output. This saves a slot or more, ruling out full size.

## Every full table through three presses

Normalize the outer two layers as above. Write $f(i)$ for the color of the singleton $i$ and $r$ for the root color. A table with these outer layers is full **if and only if**

1. $f(r)=r$,
2. $f$ differs from the identity, and
3. if $f$ changes only one singleton, its new color differs from $r$.

If $f(r)=j\ne r$, identify $r$ with $rj$ and make $j$ a fixed point there. For each $b\ne j$ merge $rjb$ into the neighbor of $r$ under $b$. These colors agree, including the root for $b=r$. This realizes the table more cheaply. If $f$ is unchanged or has just one change $i\mapsto r$, fix the corresponding button at the root, choosing $i=r$ for no changes. Omit every word beginning with $i$. All their colors match after dropping that initial letter.

Conversely, suppose the three tests pass. From two different words reaching the same slot, erase their common suffix by reversing it. The remaining two words are still different and now either have different final letters or one is empty.

* Two words of length at least two would have different normal colors. Two different singletons $i,j$ would require $i=r$ after pressing $i$, and $j=r$ after pressing $j$.
* For a singleton $i$ and a longer word ending in $j\ne i$, the longer word cannot have length three. Pressing $j$ would compare $ij$ with a two-letter word ending in a different letter. If its length is two, pressing $i$ instead compares the root with a normal word ending in $i$. Thus $i=r$ and $f(r)=j$, a contradiction.
* The root and a longer word ending in $r$ are separated by pressing $r$. This compares singleton $r$ with a word ending in a different letter, already excluded. Finally equality of the root and singleton $i$ would require $f(i)=r$ and $f(b)=b$ for every $b\ne i$ by pressing $b$.

Thus for each fixed root there are $k^{k-1}-k$ normalized full tables. The total over the original color names and all roots is $k!\,k(k^{k-1}-k)$. This gives 108 for $k=3$ and zero for two buttons.

**A fixed rule for $k\ge3$.** Start at 0 and report the last button everywhere except on the one-letter word **2**, which reports 1. This passes all three tests. Persistence gives full size for every $H\ge3$. It also attains the peak for $H=2$. Indeed the same collision analysis still excludes two singletons, the root versus anything else and two distinct leaves after cancelling their common suffix. The sole remaining possibility is a singleton and a leaf with different last buttons. Matching colors forces **2** versus $b1$. Pressing **1** compares **21** with singleton $b$, forcing $b=2$ since $b\ne1$. Thus at most one slot can be saved.

There is a tradeoff for any fixed rule. To be full through three presses and also maximize at one press, $f$ must be a permutation since $f(r)=r$ and all colors must appear. It moves at least two singletons. At radius two each changed $i$ allows its child $i f(i)$ to be absorbed as a fixed point. These independent savings exclude optimality at radius two.

## Two buttons make a line

Read the colors from end to end as a word $w$ of length $2H+1$. The edges alternate buttons. The table is full exactly when

* no nonempty **odd** length proper prefix equals the suffix of that length, and
* no nonempty **even** length prefix or suffix is a palindrome.

To prove this, extend the walk to the whole integer line. Coinciding positions at even separation force the same slots after translating by that separation, since the labeled edges align in both directions. This gives an odd border, meaning a common prefix and suffix. Conversely an odd border gives an even period. Wrap the line onto a cycle of that even size, retaining the alternating edge labels and consistent colors. At period two the two buttons use the same pair.

Coinciding positions at odd separation force reflection about their midpoint, since reflection in the middle of an edge preserves the labels. The overlap of the interval and its reflection is an even palindrome at an end. Conversely fold such a palindrome about its central edge. Identify reflected pairs, fixing the middle button at the fold. Labels and colors agree and the unreflected part attaches at the free end. This proves the test, also for more than two available colors.

For two colors, length seven cannot be full. The end bits must differ and their immediate neighbors must differ from them. Write the word, up to reversal and complementation, as $10x0z10$ with middle bit 0 and left bit 1. To arrange both conditions one may first complement to set the middle bit, then reverse to set the left bit. The suffix of length four forces $z=0$. Now $x=0$ produces a palindromic prefix of length six and $x=1$ produces a palindromic suffix of length six. This proves the extra exception at $(2,3)$.

At radii two and three put 1 just at the two ends and 0 throughout the interior. The only possible collision is between the endpoints. There is no even palindromic end block and the only nonempty proper border has length one. Identifying the ends saves exactly one slot.

At radius four the word **101001110** passes the test. Choose the left ray to start with button 0 and the right with button 1, so the outer two layers are normal. Equivalently the empty word reports 0 and every other word reports its last button except **10**, which reports 1. Persistence proves this single rule attains full size for every $H\ge4$.

No binary rule optimizes every radius either. Applying the line test to all 512 words of length nine gives eight full words. Up to reversal and complementation these are **010001101** and **010110001**. At radius two their middle blocks are **00011** and **01100**. In the first, fold the two equal end pairs independently. In the second, fold the length-four palindrome at the left. Each saves two slots when the peak allows only one.

## Evidence and related results

The [constructor](../../lab/flip_peak.py) returns the formula without expanding the ball. Use the build option only when the actual pairings are wanted.

~~~text
python -B lab/flip_peak.py 3 2 --build
python -B lab/test_flip_peak.py
~~~

The [tests](../../lab/test_flip_peak.py) compare the line criterion with the exact compiler on every binary table through radius five. They also check all $3^9$ ternary tables through radius two with root 0, of which 72 need nine slots, and every normalized first layer with root 0 through five buttons at radius three. The constructor's compiled devices are checked for involutions and replayed against every reduced input for two to five buttons through radius six.

[Gabric and Shallit, Theorem 2](https://arxiv.org/pdf/1906.03689#page=3) give a bijection relating borders of one word to even palindromic prefixes of its transform. Here borders and palindromes of the same word detect two different identifications under the infinite dihedral action. [Câmpeanu, Sântean and Yu](https://cs.smu.ca/~nic.santean/art/covertcs.pdf) minimize deterministic cover automata under a length cutoff. The complete matchings here impose extra constraints, treated by the [flip compiler](flip_colors.md). These results concern symbolic machines. No historical priority, formal verification or physical trial is claimed.
