# Ten hidden sliders trace all short paths

Two sliders in view show a point of the unit square. One more slider, the pin, is set before play and chooses a path. How many hidden sliders does one fixed device need so that every path of total length at most one (horizontal plus vertical) can be chosen and traced, when its parts are only tested in pairs? The [earlier design](escape_gap.md#allowing-arbitrary-coordinate-pauses) used twelve, six for each output. **Ten are enough**, because the two outputs can share a bound slider on each side. [Six are necessary](slider_pause.md#six-hidden-sliders-are-necessary), so the answer lies between six and ten.

Status: the statement that no legal pose shows a wrong reading is Lean-accepted for two outputs ([SharedBounds.lean](../../proofs/SharedBounds.lean), `sound`). Theorem 1 as a whole is written: it joins that statement to the choice of pauses, the compactness and the continuous play of the earlier note. Theorem 2 (six suffice when plateaus stay apart) is written. Theorem 3 (this pattern of parts stops at ten) is written, and its systems were built and tested by program.

## Statements

A **family of curves** is a continuous map $\Gamma(b,r)\in[0,1]^p$ for infinite bit sequences $b$ and times $r\in[0,1]$. Each coordinate of $\Gamma$ may be constant on any intervals. The pin stands at $s(b)=\tfrac13+\sum_j b_j4^{-j}$, in the Cantor set $K=s(\{0,1\}^{\mathbb N})$. All constraints are closed tests on pairs of sliders.

**Theorem 1.** For $p=2$ there is a device with ten hidden sliders such that at the pin $s(b)$ the legal visible points are exactly the image of $\Gamma(b,\cdot)$, and one continuous play traces that curve in order with extra pauses and hidden travel at most eight. For $p$ outputs $5p$ hidden sliders suffice if $p$ is even and $5p+1$ if $p$ is odd, with hidden travel at most $4p$.

The family of all paths with total variation at most one in the sum norm is compact after parametrizing each by its length and waiting at the end, so it is the image of a bit-sequence family, as in the [earlier note](escape_gap.md#one-device-for-all-curves-of-length-at-most-one). One device with ten hidden sliders serves all of them.

**Theorem 2.** Let $p=2$. Suppose there is a continuous clock $q(b,r)$, nondecreasing in $r$ from $0$ onto $1$, such that

* on each time interval where $q(b,\cdot)$ is constant at least one output is constant, and
* for each $b$, each output and each open interval $J\subset(0,1)$ there is an open interval $J'\subset J$ such that every value in $J'$ is taken at a single time and the output is not constant on any open time interval with clock values in $J'$.

Then six hidden sliders suffice.

**Example.** Start at $(0,c)$ with $0\le c\le1/4$ and move both coordinates at equal speed by $1/2$. After progress $\alpha\in[1/12,1/6]$ insert a horizontal piece of length $h\in[0,1/8]$ and after progress $\beta\in[1/4,1/3]$ a vertical piece of length $v\in[0,1/8]$. The five numbers are independent. The clock is the progress of the equal-speed part. The family contains all diagonals with $h=v=0$, so the exact number is six. Independently placed horizontal and vertical plateaus alone therefore do not raise the lower bound. What Theorem 2 does not cover are paths where a horizontal and a vertical piece meet at a corner, or where plateaus leave no common progress between them.

## The ten hidden sliders

For each side $i=1,2$ there are five.

* The **readers** $X_i$ and $Y_i$. Each stores the setting $b$ and the local time of its own output, $x$ or $y$.
* The **own bounds** $A_i$ for $X_i$ and $C_i$ for $Y_i$.
* One **shared bound** $B_i$.

At rest all six bounds stand at $s(b)$, like the pin. The local clocks, the codes of the readers, their blocks for constant outputs and the choice of pause times are those of the [earlier note](escape_gap.md#allowing-arbitrary-coordinate-pauses). That choice gives the following facts.

1. A resting code of a reader determines $b$ and an interval of times on which its output is constant. Both readers of an output use the same local clock.
2. Each pause of a reader is at a single moment of its own local clock. At one setting no two of the four readers pause at the same time.
3. The set of $x$-readings at pauses of $X_1$, over all settings, is disjoint from that for $X_2$. The same holds for $y$ with $Y_1,Y_2$.
4. In its pause a reader crosses the gap between two codes of the same $b$ and the same moment. There is no resting code of $b$ strictly inside that gap. Codes of other settings may lie there.

A pause of index $m$ uses the two open places $s_m\pm g_m$ of the earlier note. They lie outside $K$ on the two sides of $s(b)$ and tend to $s(b)$ as $m$ grows. All other sliders stay at rest.

| Reader in pause | First | Second | Third | Then |
|---|---|---|---|---|
| $X_i$ | raise $A_i$ to its open place | lower $B_i$ to its open place | $X_i$ crosses its gap | return $B_i$, return $A_i$ |
| $Y_i$ | lower $C_i$ to its open place | raise $B_i$ to its open place | $Y_i$ crosses its gap | return $B_i$, return $C_i$ |

The two points that matter are that the own bound leaves first and returns last, and that the shared bound moves in opposite directions for the two outputs.

Take all resting poses and all poses during pauses as reference poses. The test for a pair of sliders is the projection of this set to the pair. The argument below never uses the test between $x$ and $y$.

## No legal pose shows a wrong reading

Take any pose that passes all pair tests. Different pairs may have different reference poses as witnesses. This section is `SharedBounds.sound`, for arbitrary sets of settings, times, codes, readings and an arbitrary order for the places of bounds. The Lean model lets a bound move to any place on the prescribed side, so its tests allow every pose that the device allows.

**Busy readers.** Call $X_i$ busy if $A_i\notin K$, or if the value of $X_i$ is not a resting code, or if it is a code at one of its own pauses. Any witness that involves the offending slider is then taken during a pause of $X_i$. Define busy $Y_i$ in the same way with $C_i$. Comparing two offending sliders gives one reference pose that would belong to two different pauses. By fact 2, **at most one of the four readers is busy**. If $X_i$ is busy, the test of the offending slider with $x$ shows that $x$ is a pause reading of $X_i$.

**An open shared bound has a busy reader.** Suppose $B_i\notin K$ while $A_i,C_i\in K$. In a witness for $A_i,B_i$ the shared bound is away from rest. It is not a pause of $X_i$, since then $A_i$ would be at its open place. So it is a pause of $Y_i$, the bound $A_i$ is at rest and $B_i$ is above it. In the same way $B_i<C_i$. But $A_i$ only ever rises and $C_i$ only ever falls, so their tests with the pin $P$ give $C_i\le P\le A_i$. This contradicts $A_i<B_i<C_i$.

**A side without a busy reader is right.** All its bounds are now in $K$, so in the tests of its readers with its bounds the reader rests. Let $b_X,b_Y$ be the settings stored by $X_i,Y_i$. In the witness for $X_i,A_i$ there is no pause of $X_i$, so $A_i=s(b_X)$. In the witness for $X_i,B_i$ the shared bound can only be moved by $Y_i$, upward, so $s(b_X)\le B_i$. Likewise $B_i\le s(b_Y)$ and $C_i=s(b_Y)$. Together
$$
P\le A_i=s(b_X)\le B_i\le s(b_Y)=C_i\le P .
$$
All are equal, so both readers store the pinned setting $b$. By fact 4 their common witness has both at rest in setting $b$, so their time intervals meet.

**Both outputs are right.** A reader that is not busy and stores $b$ leaves for its output only its own reading or a pause reading of its own.

If no reader is busy, all four store the pinned $b$, both readers of one output rest at a common time, and by fact 3 a pause reading cannot satisfy both of them. So both outputs show the readings of the same side, which has a common time.

If one reader is busy, say $X_1$, then side 2 is right. The reading $x$ is a pause reading of $X_1$, so it is not one of $X_2$, and it equals the reading of $X_2$. For $y$ use both $Y_1$ and $Y_2$. Neither is busy. Comparing each with the offending slider of $X_1$ shows that its stored setting has a pause of $X_1$ inside its time interval. Now look at the witness for $Y_1,Y_2$. Suppose $Y_1$ were crossing a gap there. Then $Y_2$ rests, so the setting is the one stored by $Y_2$, and its interval contains that pause of $Y_1$. A pause is a single moment of the local clock of $y$, so this interval is that moment alone and cannot contain a pause of $X_1$ as well, by fact 2. The same argument excludes a crossing $Y_2$. So both rest, they store the same setting $b$ and the same reading of $y$, and fact 3 leaves only that reading. The other busy readers are symmetric. $\square$

## The rest of the proof of theorem 1

**More outputs.** Group the outputs in pairs and give each pair its ten sliders with the common pin. The pauses of all readers are at different times, as in the earlier note, so still at most one reader is busy in the whole device and each group is right by the argument above. If $p$ is odd, give the last output a group without $Y_i,C_i$, which has six sliders. There $B_i$ is moved only by $X_i$, downward, so it acts as a second own bound and $P\le A_i=s(b_X)=B_i\le P$ on a side that is not busy. For each output take a reader that is not busy and stores the pinned $b$. In the witness of two such readers both rest in setting $b$, so their closed time intervals meet. Intervals of a line that meet in pairs have a common time, and all outputs show that time.

**Closed tests.** For each index there are finitely many pauses, and each depends continuously on the setting. Each contributes a compact set of reference poses. As the index grows, the moves of all bounds and the gaps shrink to zero, so limits of pauses of growing index are resting poses. The blocks for outputs that are constant at some settings are treated as in the earlier note, where the index is the prefix length of the block plus the depth. The reference set is compact, and so is every test.

**Play.** Follow the curve and insert the pauses at their times, with total inserted time at most one. Each reader moves in one direction and travels at most one. A pause of index $m$ moves two bounds, one up and one down, which together travel $2\cdot4^{-m}$. On each side and for each output this adds up to at most one. The hidden travel is at most four per output, and continuity holds by the same estimate as before. The play passes every time of the chosen setting, so every point of the curve is legal. Shrinking all hidden strokes makes the hidden travel as small as wanted. $\square$

## Proof of theorem 2

Use the six sliders of the [single group](escape_gap.md#the-mechanism), with data sliders $D_1,D_2$ and bounds $L_i,H_i$, but let the data sliders store $b$ and an address of the clock value $q$.

**Choice of cuts.** Build two binary subdivisions of the clock interval with cuts $c(b)$ that depend continuously on $b$, each in the open middle third of its parent, as in the [earlier selection](escape_gap.md#a-compact-family-of-curves-with-the-same-six-hidden-sliders). Ask for two kinds of conditions on each new cut.

* For rational times $u<v$, never $c(b)=q(b,u)=q(b,v)$. Each such condition is open and dense, since it forbids at most one value per setting on a compact set of settings.
* For each output and each earlier compact nowhere dense set $N$ of its readings (the readings at an earlier cut, or one rational number), no time with clock value $c(b)$ has its reading in $N$. This is open by compactness. It is dense: near $c(b_0)$ the second hypothesis gives an interval of clock values with single times on which the output is not constant on any open part. Its readings contain an interval, so some value $q_1$ has its single time $\tau$ and a reading outside $N$. For $b$ near $b_0$ all times with clock value $q_1$ are near $\tau$, so the constant cut $q_1$ works nearby. Finitely many such pieces on disjoint cylinders give a continuous cut as close to $c$ as wanted.

By the Baire category theorem a cut meets all conditions. It is taken at a single time, which depends continuously on $b$. Its readings form a compact set without rational numbers, hence nowhere dense, and the induction continues. As a result the $x$-readings at pauses of side 1 and side 2 are disjoint, and so are the $y$-readings.

**Soundness.** The [argument for one group](escape_gap.md#why-false-joins-cannot-change-the-readings) applies to each side. An exceptional side puts both $x$ and $y$ among its own pause readings, so at most one side is exceptional. A side that is not exceptional stores the pinned setting $b$ and an interval $F$ of times with one clock value. It allows for each output the readings on $F$ and its own pause readings. If the other side is exceptional, the pause readings drop out. If neither is, the test of $D_1$ with $D_2$ shows that both store the same clock value, hence the same $F$, and the pause readings drop out again. So $x$ is a reading at some time in $F$ and $y$ is a reading at some time in $F$. One of the outputs is constant on $F$. Therefore $(x,y)$ is a point of the curve. During a plateau the hidden sliders stand still and the visible slider runs freely along it. Compactness, play and travel are as before. $\square$

## Theorem 3: this pattern of parts stops at ten

Keep two readers for each output, but allow any number of bounds and any **pattern**: for each reader a fixed list of bounds that open during its pauses, in any fixed order and with any fixed direction for each. An open bound may go to any place outside $K$ on its side. Facts 1 to 4 are all that is assumed about settings, codes and pauses.

**Theorem 3.** For every pattern with at most five bounds there is a finite system of settings that satisfies facts 1 to 4 and has a legal pose with a wrong reading.

*Counting.* Suppose each reader has a bound that opens in none of the other readers' pauses, and at least two bounds that stay shut in the pauses of the other reader of the same output. The first condition uses four different bounds. Given only one more bound $E$, the second condition for $X_1$ says that $E$ opens for $X_1$ and not for $X_2$, and for $X_2$ it says the opposite. So at least six bounds are needed, and with five or fewer one of the two conditions fails for some reader. By symmetry let that reader belong to output $x$. Call it $D$ and the other reader of $x$ call $D'$.

*No own bound.* Let setting $b$ pause $D$ at its first time and have reading $x=a$ at a later time, where $a$ is a pause reading of $D'$. Stop in the middle of the pause, at a place of $D$ that is also a resting code of some setting $b_1$ with reading $a$. Replace the visible $x$ by $a$. Every pair without $x$ is unchanged. The pair of $D$ and $x$ occurs at $b_1$. The other three readers are at codes of $b$, and each of them may cross that code at some setting in a pause where $x=a$. For $D'$ this is allowed since $a$ is one of its pause readings, and for the readers of $y$ there is no restriction on $x$. Each bound that is open for $D$ is also opened by another reader, and it may pass the same open place at some setting in a pause where $x=a$. The pin and the shut bounds occur with $x=a$ at the later time of $b$. So the pose is legal, and its reading is not on the curve of $b$ if that curve has another $y$ when $x=a$.

*At most one spare bound.* Now at most one bound $E$ opens for $D$ and stays shut for $D'$. Let setting $b$ have a horizontal plateau on which first $D'$ and then $D$ pauses, and let it have reading $x=a$ later at another $y$, where $a$ is a pause reading of $D'$. Let $b'$ be a setting on the side of $b$ to which $E$ moves when $D$ pauses at $b$, with a pause of $D'$ at $x=a$. Stop $b$ in the middle of the pause of $D'$, with its open bounds at places that the pause at $b'$ reaches too, and with $D'$ at a place that it crosses at $b'$ too. Now move $D$ to its code of $b'$, move $E$ to the rest place of $b'$ and show $x=a$. The pairs of $D$, $E$ or $x$ with each other, with $D'$ and with its open bounds occur during the pause of $b'$. The pairs of $D$ or $E$ with the pin, with $y$, with the readers of $y$ and with the other bounds occur at $b$ during its later pause of $D$ on the same plateau, if that pause crosses the code of $b'$ and moves $E$ through the rest place of $b'$. The remaining pairs of $x=a$ are as before. The pose is legal and wrong. If there is no $E$, leave it out. $\square$

So a device with fewer than ten hidden sliders needs parts of another kind, or a relation between the pauses of different settings that is not among facts 1 to 4. A third reader that serves both outputs does not fit facts 1 to 4 either: on a horizontal plateau it would have to pause at a prescribed $y$, and plateaus occur at every $y$, so its $y$-readings at pauses could not avoid those of another reader.

## Checked by program

`python3 -B lab/test_slider_pool.py` runs in about half a minute and uses [slider_pool.py](../../lab/slider_pool.py).

* It joins all pair tests exhaustively for 124 random finite systems with up to 40 settings, with plateaus, corners and random codes. The ten-slider pattern never gives a wrong reading.
* Three altered patterns do give wrong readings in such systems: the shared bound leaves first, the shared bound moves the same way for both outputs, or the two sides use one common shared bound.
* It builds the system of Theorem 3 for all ways to delete one bound or to merge two bounds of the ten-slider pattern, and for 200 random patterns with at most five bounds. In each case it verifies facts 1 to 4 and every pair of the wrong pose.

Lean covers the section on wrong readings for two outputs, and that every setting is legal at every time. It does not cover continuity, compactness, the choice of pauses, more than two outputs, or Theorems 2 and 3.

## Still open

* Whether all short paths need more than six hidden sliders. By Theorem 2 a proof has to use corners or plateaus that leave no common progress between them.
* Whether a device of another kind gets below ten.
* For three or more outputs the count $5p$ was not optimized.

## Sources

The codes, local clocks and the choice of pauses are from the [note on the gap in the slider count](escape_gap.md), and the lower bound is from [What a hidden pause must accomplish](slider_pause.md). [Ghrist and LaValle](https://lavalle.pl/papers/GhrLav06.pdf#page=4) study pairwise coordination constraints on prescribed tracks. No earlier result on the number of hidden coordinates for tracing a family of curves was found.
