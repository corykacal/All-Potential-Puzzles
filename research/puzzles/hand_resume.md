# Eleven Bells

Play all eleven bells twice and put the mute back where it started. You need **four pauses**. Play the same score three times and you can still do it in four. This works for **every ordering** of the bells.

## Try the score

Draw five pairs of keys like petals around a hub H. Each petal has an outer key A and an inner key B. Use paper tabs that spring back or tap the backs of teaspoons. Put one coin on any key to mute it. The coin may move one link at a time.

~~~text
                    A0
                    B0
           A4 B4          B1 A1
                     H
               B3        B2
              A3          A2

Links from A0       A4  A1  B4  B1
Links from B0       A4  A1  H
Links from H        B0  B1  B2  B3  B4
~~~

Rotate those first two rules around the five petals. In particular a key does **not** link directly to its partner on the same petal. Mark the links on a separate card if desired. Intersections give no extra stops.

1. Choose the initial mute freely. Play the line below three times, left to right.
2. When a called key is clear, tap it and leave the mute alone. When blocked, pause to slide the coin one link, then tap the key. Count one pause for each slide.
3. Finish with the coin exactly where it began. No slide after the last tap. Aim for four pauses in all 33 taps.

~~~text
A0 B0 A2 B2 A1 B1 A3 B3 A4 B4 H
~~~

In the **early** variant, allow slides before any tap, including several consecutive slides. Charge each separately. The answer for this score is still four, but the number of shortest programs jumps from **3 to 108**.

**Hint.** Find four linked keys in a circuit. Read their order in the score, then move the mute around that circuit **backwards**.

### One solution

Start at A3. Each row is one pause followed by the indicated tap. Play every other tap normally.

| Tap number | Called key | Slide to |
|---:|---|---|
| 7 | A3 | B2 |
| 15 | B2 | H |
| 22 | H | B4 |
| 32 | B4 | A3 |

The final tap is H. Remove the link B2–H and this score takes five pauses instead. To reset, put the coin on any starting key.

## A priced lift through the fork

Regard the center position with **all** keys released as a fork. Tapping a key and letting go is an excursion along one arm and back. A pressed key freezes the coin. The mute is visible to the player but omitted from this reading. At rest one arm is unavailable until the player spends a pause changing the hidden position. The score prescribes the visible excursions. A solution lifts them to a motion returning the hidden part too.

The [departure theorem](../departure/departure.md) allows arbitrarily short waits when unpriced. Here we count completed changes at rest. Our discrete slots, directed rule for when to slide and finite sequence of excursions are separate assumptions. The tabletop version relies on the player to obey them. It does not model an open manifold of loose poses or enforce the timing mechanically.

### From schedules to walks

Take any finite simple undirected link graph with $N$ keys and at least one link. A score lists every key exactly once. Let $p(v)$ be the zero-based position of key $v$. Rank a step $u\to v$ as a descent if $p(v)<p(u)$. Count every step of a nonempty closed walk, including the return edge. Allow backtracking.

**Clock rule.** For $r$ laps, the minimum number of slides in the ordinary game is the shortest closed walk with **exactly** $r$ descents. For the early game replace exactly by **at least**.

To see why, repeat any successful program periodically, including its choice of initial mute. Number the calls consecutively. In ordinary play a slide $u\to v$ postpones the next slide by

$$
\delta(u,v)=p(v)-p(u)+N\,\mathbf{1}_{p(v)<p(u)}.
$$

The sum telescopes to $N$ times the number of descents, and must equal $rN$. Conversely, follow the walk using these time increments. Anchoring any slide to its source's call gives a periodic program. Cut it just before the first call of a lap to obtain a legal starting position.

For early play write $t_i$ for the call just after slide $x_i\to x_{i+1}$, with ties allowed. Put $D_i$ equal to the first call of $x_i$ at or after $t_i$. The mute stays on $x_{i+1}$ until its next slide. So the first call of $x_{i+1}$ at or after $t_i$ is $D_{i+1}$, and
$$D_{i+1}\le D_i+\delta(x_i,x_{i+1}).$$
Sum around the period. The deadlines advance by $rN$, proving the necessary inequality. Conversely follow the ordinary program of a walk with $d\ge r$ descents. Keep its first $r$ laps and execute all omitted slides in order just before the first call of the next period, before resuming. Equivalently choose the new initial position **before** that accelerated string. The visible calls are correct and the coin returns.

This difference is real. On a plain five-key ring scored in ring order, three laps cost six slides in ordinary play. A closed walk of length at most five is either composed of at most two backtracks or is one lap with one or four descents. In early play the four-descent lap suffices, costing five.

## Every order has an odd number of winning squares

Generalize the board to an odd number $n\ge5$ of columns, $h\ge2$ rows and one hub. Number the rows from zero. The first row is an $n$-cycle. Each key above row zero links to the two keys one column either side in the row immediately below, taking column numbers modulo $n$. Link the top row to H. There are no other links. The eleven-key board uses $n=5,h=2$.

This is a generalized Mycielski graph of an odd cycle. It has no triangles. In fact any odd cycle avoiding H has length at least $n$, because each step changes column by one. An odd cycle through H must use a bottom horizontal edge by row parity, hence has length at least $2h+1$. Both bounds can grow without limit.

Call a square **matched** if its four vertices appear in circuit order in the score, in either direction, ignoring intervening keys. Equivalently its step count of descents is odd, one way giving three descents and the other one.

**Parity rule.** Every score has an odd number $M$ of matched squares. Ordinary play over three laps has exactly $3M$ shortest programs. Count the chosen initial position and all slides at their specific calls. Programs shifted by a whole lap can be different.

**Proof.** The four-cycles are precisely these squares, one of each indicated kind per column $i$.

* The three consecutive bottom keys centered at $i$, completed by column $i$ in row 1.
* Diamonds from column $i$ in row $j$ to column $i$ in row $j+2$, through both intermediate neighbors. Use $0\le j\le h-3$.
* The key in column $i$ of row $h-2$, both its upper neighbors and H.

Indeed a square using H needs a common lower neighbor of its two top keys. A square using horizontal edges needs two such edges, necessarily consecutive along the bottom. Any remaining square uses up and down steps, and cannot alternate between just two rows since two distinct columns have at most one common neighbor in a specified adjacent row. Hence it is a diamond.

Every link belongs to two squares. Swap neighboring entries of the score. Only the comparison between those two keys changes. If linked, both incident squares toggle their match status. Otherwise nothing changes. The parity is therefore independent of score. List the rows in order, each left to right, then H. The first kind gives $n-2$ matches and the other kinds give none.

A three-descent walk needs at least four steps. At length four it cannot consist of two backtracks, so it is exactly a matched square in its three-descent direction. In ordinary play this circuit repeats after three laps. There are three phases relative to the score, by choosing in which lap one specified source is called with the mute on it. These programs are distinct because that source fires just once in the three laps. This proves the count. The early game still needs at least four slides.

### One score is hardest for every number of laps

List the columns in the order
$$0,2,\ldots,n-3,\quad1,3,\ldots,n-2,\quad n-1,$$
each from bottom to top, then H. For $r=3q+s$ with $0\le s<3$, the worst minimum across scores is
$$
\boxed{4q+2s}
$$
in both games. The listed score attains it for every $r\ge1$. For any score, repeat a matched square $q$ times and tack on $s$ out-and-back trips at one of its vertices. This proves the upper bound.

For the lower bound give the two blocks of columns colors 1 and 2, the last column color 3 and H color 4. Adjacent keys have different colors, and a descent is exactly a color decrease. For a circuit of length $l$ with $d$ descents put $E=3l-4d$. Split walks at repeated vertices into simple cycles and backtracks, adding their $E$ values.

* Every circuit has $E\ge0$ since four consecutive decreases are impossible. A backtrack has $E=2$.
* A simple cycle avoiding H has $d\le 2l/3$ since three successive decreases are impossible.
* In a simple cycle through H exactly one of the two hub steps decreases. The other $l-2$ steps use three colors. Thus $d\le1+\lceil2(l-2)/3\rceil\le(2l+1)/3$. In particular $E\ge(l-4)/3$.

Equality $E=0$ therefore requires a matched square through H. There is only one. Its top neighbors have columns $n-3,n-1$, with column $n-2$ in the penultimate row between them on the square. Indeed a match requires a monotone triple of colors 1, 2, 3 on those three nonhub vertices, up to reversal.

**No circuit has $E=1$.** The bounds and $l\equiv3\pmod4$ leave only a seven-cycle through H. It needs four decreases among five nonhub steps, forcing the colors $3,2,1,3,2,1$. This returns to the unique column of color 3 after three unit column steps, impossible modulo $n\ge5$.

For at least $r$ descents we need $l\ge\lceil4r/3\rceil$. Only $s=2$ leaves a possible improvement on the stated upper bound. Then $l=4q+3$ would require $E=1$ at $d=r$, or negative $E$ at $d>r$. Neither can occur.

### Three programs become exponentially many

On the hardest score take $3q$ laps, $q\ge1$. Tightness forces $E=0$, so the walk goes around the one matched square $q$ times. Ordinary play still has exactly three programs.

In early play the deadline inequalities must all be equalities. Thus the deadline list is one of the three ordinary timings. For each step write $g_i=N-\delta(x_i,x_{i+1})$. Over one circuit the four $g_i$ are the four positive score gaps between those keys and sum to $N$. With deadlines fixed the allowed slide times are exactly

$$D_{i+1}-N<t_i\le D_i.$$

There are $g_i$ choices. These intervals are automatically in order because $\delta(x_{i-1},x_i)+\delta(x_i,x_{i+1})>N$. Every choice works, including across the period boundary. Conversely the timed slides recover their deadlines, so different choices count separately. The answer is $3(g_1g_2g_3g_4)^q$. For the example the watched positions are 4, 7, 10, 11. The gaps are 3, 3, 1, 4, giving **$3\cdot36^q$** shortest programs at the very same cost.

### How many solutions does a random score give?

For any score over **three laps**, each matched square contributes exactly three ordinary programs and $3g_1g_2g_3g_4$ early programs by the same deadline proof. Sum over all matched squares. For a uniform random score on $N=nh+1$ keys, a given square is matched in two of its six cyclic orders. Conditional on a match, rotate the score to put one fixed vertex of the square first. The gaps are uniform over positive compositions of $N$ into four parts. Their product summed over these compositions is the coefficient of $x^N$ in $(x/(1-x)^2)^4$, namely $\binom{N+3}7$.

Thus with $F=nh$ squares the mean numbers of shortest programs are $F$ and $F\binom{N+3}7/\binom{N-1}3$ respectively. Eleven Bells averages **10 ordinary and 286 early**. No independence between different squares is required.

## What a long performance measures

On any link graph with an edge, let $\alpha$ be the smallest fraction of descents on a simple cycle or backtrack for the chosen order. Include both directions, so the largest fraction is $1-\alpha$. In either game the minimum slides per lap tend to $1/(1-\alpha)$. Decomposing a walk into circuits gives the lower bound. Repeating a maximizing circuit and then filling the bounded remainder by backtracks gives the limit.

Consequently the hardest long-run score costs $\chi_c/(\chi_c-1)$ slides per lap, where $\chi_c$ is the circular chromatic number of the link graph. This is the [orientation formula of Goddyn, Tarsi and Zhang](https://www.math.wvu.edu/~cqzhang/Publication-files/my-paper/JGT-1998-Frac-Flow.pdf#page=4) applied to the clock rule. In that formula $\max\alpha=1/\chi_c$. An orientation with positive minimum fraction has no directed cycle, so a topological ordering realizes it as a score. The limit alone misses both the extra slide at $r\equiv2\pmod 3$ on our boards and the change in program count.

## Evidence and prior work

The generalized Mycielski graphs and their coloring obstructions are classical. See [Ngọc and Tuza on large odd girth](https://www.sciencedirect.com/science/article/pii/0012365X94002214) and [Kaiser and Stehlík on projective quadrangulations](https://kam.mff.cuni.cz/~dsemweb/nabidka/1-s2.0-S0095895614001427-main.pdf#page=12). Existence of an alternating four-cycle has a broader precedent in the [Zig-zag theorem of Simonyi and Tardos](https://www.renyi.hu/~tardos/simonyi.pdf#page=12). The parity principle for matched faces is already in [Mohar, Simonyi and Tardos, Lemma 6.1](https://real.mtak.hu/9875/1/mst2012.pdf#page=17). See also [Naserasr, Pujol and Wang, Theorem 11 and Figure 4](https://arxiv.org/pdf/2606.25644#page=7) on odd winding, including the eleven-vertex example. Here the contribution proposed for review is the finite return game, with exact pause and program counts. Historical priority of these refinements remains unverified.

~~~text
python -B lab/test_hand_resume.py --example
python -B lab/test_hand_resume.py --census
python -B -m unittest lab.test_hand_resume
~~~

The [independent checker](../../lab/test_hand_resume.py) plays call by call, minimizing cost and counting ties separately for each initial position. It checks ordinary costs against closed-walk searches on every nonempty simple graph with three to five labeled vertices through four laps. It also checks the example, the broken link, sampled orders, larger boards and early timings. Its labels number the keys row by row from zero, with H last.

For the eleven-key census place H last by rotating the score, then rotate the columns to make the first key belong to column zero. Each representative accounts for 55 orders. The census counts matched squares directly.

| Matched squares | Orders | Shortest ordinary programs over three laps |
|---:|---:|---:|
| 1 | 7,750,160 | 3 |
| 3 | 19,410,160 | 9 |
| 5 | 11,138,160 | 15 |
| 7 | 1,590,160 | 21 |
| 9 | 28,160 | 27 |

These are mathematical and computational checks. No physical kit, acoustic behavior or player testing has been validated.
