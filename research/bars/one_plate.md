# One machine for every small puzzle

Can one object be every puzzle with $n$ states? **With posts that you can set, two bars, a latch and a pin are enough, and 28 removable posts serve all puzzles with eight states. With nothing to set, the start position must carry the choice. Then the longest of $N$ bars needs about $2^{n(n-1)/(2N)}$ places, and for every $N$ from 3 to $n(n-1)/2+2$ this is right up to a factor $4n^2$. A third way needs no choice at all. Ten cities joined by 21 roads contain every puzzle with five states.**

## Find the ring of five

The cities are 0 to 9. These pairs are joined by a road.

~~~
01 02 03 04 12 13 14 18 23 24 26 27 29 34 36 46 47 48 69 79 89
~~~

Choose five cities and use only the roads between them. Every puzzle with five states appears in this way, whichever of its states are joined. Just one choice of five cities has no road at all. Just one has all ten roads. And just one is a ring of five with no other road between its cities. Which one?

## Three parts and a box of posts

The [three bars for every puzzle](relay_bars.md) become a plate with a pin. Use a grid with pitch 6 mm. A bar that slides from left to right has a slot from front to back. A bar that slides from front to back has a slot from left to right. A square pin of 4.5 mm hangs in both slots and ends between the posts of the plate. Its place is $(6a,6b)$ mm with $0\le a,b\le3n-2$.

State $i$ owns the places $a=3i$ and $3i+1$ of the first bar and $b=3i$ and $3i+1$ of the second. For $i\ne j$ there is a hole at $(6(3i+1),6(3j+1))$ for a square post of 4.5 mm. The latch slides up and down between three stops 6 mm apart. It carries one peg for each of the two bars, and each peg runs in a window in the side of its bar.

| Latch | First bar | Second bar |
|---|---|---|
| low | at $3i$ or $3i+1$, it holds the state | free |
| middle | at $3i+1$ | at $3j+1$ |
| high | free | at $3j$ or $3j+1$, it holds the state |

| States | Places of a long bar | Travel | Posts to set | Posts that stay |
|---|---:|---:|---:|---:|
| 6 | 17 | 96 mm | 15 | 15 |
| 8 | 23 | 132 mm | 28 | 28 |

Put a post at $(i,j)$ with $i<j$ for every missing move, and keep all posts with $i>j$. Then the legal poses are the puzzle by Theorem 1 of [that note](relay_bars.md). A puzzle with fewer states leaves the others unjoined. If you also pull a post with $i>j$, this move becomes a double one.

Half the sum of the widths of pin and post is 4.5 mm, or three quarters of the pitch. So a pin in a lane misses every post and a post blocks its place, as long as the relative error stays below 1.5 mm. Then [stopping halfway gives nothing new](../universal/crossbar_retract.md), if the pegs and the closed places of the windows have the same width and the pin only follows the bars.

For three houses and three wells take the houses 0, 1, 2 and the wells 3, 4, 5. Six posts are needed, at 01, 02, 12, 34, 35 and 45. No flat maze with one ball can be this puzzle, because its map cannot be drawn without crossings. Visit all six places once each and come home.

## Nothing to set

Each post is one binary answer. If no post can be removed, the bars must remember the answers.

**Lemma.** Mark some contacts of a machine and let each marked contact belong to one of its two bars. Give a bar with $t$ marked contacts $2^t$ copies of its track, one behind the other, with a closed place between two copies. Each copy stands for a subset of these contacts, which are left out there. Repeat all other contacts in all copies. Then the legal poses fall into closed parts, one for each set of marked contacts, and each part is the machine without this set.

*Proof.* A closed place has a contact with every place of some other bar. So no bar ever leaves its copy. Once the copies are fixed, the remaining contacts are those of the machine without the chosen set. ∎

**Theorem 1.** For $n\ge3$ there is a machine with $2n+1$ bars, and at most $6\cdot2^{\lfloor(n+2)/4\rfloor}-1$ places on each, whose legal poses fall into closed parts, exactly one for each puzzle on $n$ named states without loops and parallel moves. Any machine with $2n+1$ bars that does this has a bar at least one twelfth as long.

*Proof.* Take the board of short bars with [one piece for each state](relay_bars.md). It has one contact between two marks for each missing move. Mark all these contacts. We may choose for each pair of states which one is on the left. For $0<d<n/2$ put $i$ on the left and $i+d$ modulo $n$ on top, and for even $n$ put $i<n/2$ on the left of $i+n/2$. The contact belongs to the left bar for odd $d$ and to the top bar for even $d$. For $d=n/2$ it belongs to the side where the bars have fewer. So no bar has more than $\lfloor(n+2)/4\rfloor$ marked contacts. One copy has at most five places, and one more is closed.

Each puzzle needs a pose, so $\ell^{2n+1}\ge2^{n(n-1)/2}$ for the longest bar. Now $(n+2)/4\le 7/8+n(n-1)/(4n+2)$, and $6\cdot2^{7/8}<12$. ∎

For $n=4$ there are 9 bars with at most 11 places. For $n=8$ there are 17 bars with at most 23 places, and they contain all $2^{28}$ puzzles on eight named states.

**Theorem 2.** Let $n\ge2$ and $3\le N\le n(n-1)/2+2$. Let $\ell$ be the least number of places on the longest bar among all machines with $N$ bars whose closed parts are all puzzles on $n$ named states. Then
$$\frac{n(n-1)}{2N}\le\log_2\ell\le\frac{n(n-1)}{2N}+2\log_2n+2 .$$

*Proof.* The lower bound counts poses as before. Put $m=n(n-1)/2$. For the upper bound build the complete puzzle with three bars in a new way. The ruler $u$ has an avenue k, r, l, g for each pair $i<j$. The ruler $v$ has a street r, k, g for each state. The last g is missing on both. At latch 0 the ruler $u$ may not be at a g, and at latch 2 the ruler $v$ may not. At latch 1 the ruler $u$ must be at a k or an l and $v$ at a k. The k of avenue $ij$ excludes the k of every street but $i$, and its l excludes the k of every street but $j$.

Every avenue at latch 0 and every street at latch 2 shrinks to an interval, since r is always open there. At latch 1 no two legal poses are neighbours. A pose with k joins avenue $ij$ to street $i$. So the station of $i$ is its street with the avenues $ij$. The pose with l is a corridor from $i$ to $j$. Two contacts can close it, one between l and the k of street $j$, the other between l and latch 1. We can mark either of them.

Cut $u$ into $N-2$ pieces of whole avenues, as evenly as possible, that [take turns](relay_bars.md). Put $q=\lceil m/N\rceil$. Each piece takes the marked contacts of at most $q$ of its avenues. If a piece has more than $q$ avenues, all pieces have at least $q$, and at most $m-(N-2)q\le2q$ contacts are left. The ruler $v$ takes up to $q$ of them and the latch takes the rest. With its closed place, one copy has at most $4m+3$ places on a piece of $u$, $3n$ on $v$ and 4 on the latch. All are at most $2n^2$. So $\ell\le2n^2\,2^q\le4n^2\,2^{m/N}$. ∎

Compare this with the [law for posts that can be changed](relay_bars.md). There the number of bars times the number of places is about $n$. Here the number of bars times the logarithm of the number of places is about $n^2/2$.

## One map for all

The ten cities give three bars with 29, 29 and 3 places that contain every puzzle with five states. Nothing is set and nothing is remembered. But no wall keeps the player inside the chosen five cities. The player has to promise it.

Ten is the least possible number. Every such map has five cities that are all joined and five without a road. They share at most one. So a map with nine cities would consist of these two groups. It has no ring of four without diagonals. Such a ring would have two joined cities in the first group and two unjoined ones in the second. But if two cities of a ring of four are joined, the other two are joined as well. And a ring of four with a lonely fifth state is a puzzle with five states.

Maps of this kind are known as induced-universal graphs. [Alstrup, Kaplan, Thorup and Zwick](https://arxiv.org/abs/1404.3391) state in Section 10 that one with $O(2^{n/2})$ vertices contains every graph on $n$ vertices. [Alon](https://web.math.princeton.edu/~nalon/PDFS/induniv1.pdf) gives $(1+o(1))2^{(n-1)/2}$ in Theorem 1.1. Moon's count shows that at least $2^{(n-1)/2}$ are needed. So rulers with $O(2^{n/2})$ places are enough for three bars if the player keeps the promise, while walls cost at least $2^{n(n-1)/6}$. [Trimble](https://arxiv.org/abs/2109.00075) found the least sizes 8, 10 and 14 for four, five and six states, and 16 to 18 for seven.

The ring of five is 1, 3, 6, 9, 8.

## Reproduce

~~~sh
python -B lab/test_one_plate.py
~~~

The checker scans the machines of Theorem 1 for two to four states completely. It finds each of the 64 puzzles on four named states exactly once, with the right stations and corridors and no step between two parts. It does the same for Theorem 2 with two to four states and several numbers of bars from three to eight. For five to eight states it fixes random copies and compares the remaining contacts with the board of a single puzzle. It also checks the sizes, the clearances of the plate, the three houses, all choices of five cities and the single ring.

## Scope

Rigid guided bars are assumed, and the pin and the latch must not tilt. The player sees the two long bars, the latch and the posts. States are named. Puzzles that differ only by names are counted separately, and whether renaming saves much for small $n$ is open. Loops and further parallel moves need extra states. The layout is a calculation. Nothing has been printed or played. We did not find Theorem 2 in a targeted search, and we claim no priority.
