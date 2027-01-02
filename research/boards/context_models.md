# The returning reader

**Can a physical controller be replaced without changing any puzzle that uses it?** Imagine a closed dial that may be inserted either way round. A controller must answer questions about the dial, but it has only one contact and must leave the dial exactly where it found it. The surrounding puzzle chooses which question to ask **after** the inspection.

Three small raised dots can tell the controller everything, at the cost of a full revolution. A fourth dot can save a step on odd dials with at least eleven positions. On even dials it never saves a step. Even on a winning layout, a reader following preset instructions still needs the full revolution. This paper gives the complete four-dot classification and an inspection rule.

The first result describes which questions a replacement must be able to answer. The remaining results concern the specific dial model. These are mathematical proposals and finite checks. No hardware performance or historical priority is claimed.

## 1. The replacement contract

Let $X$ be the possible hidden settings of a part at an inspection boundary. Let $\mathcal F$ be a library of deterministic functions $f:X\to Y_f$. Each function is a request that may be issued by the housing. Examples include “which side opens?”, “has the route returned to its starting index?” and “which control instruction comes next?”. The ideal controller sees $x$ and answers $f(x)$.

A replacement gets private access to the part **before** the request. It may inspect and move it according to the declared rules, spending at most $B$ per inspection. It must restore the full setting, retain only private memory and signal readiness. The housing then selects a request. There is no additional probe between request and answer. The part cannot change during that interval. The sensor transcript and any variation in inspection time are private. If the housing can observe them, include them in the interface and repeat the analysis.

A housing can branch on answers, compose parts in series, repeat inspections, apply the same external changes between calls, choose goals and keep a score. Each call must work from a fresh start with every permitted setting. No other connection can reach inside the inspecting part. A failed inspection or a failure to become ready within the allowed cost counts as a failure. External behavior is compared at those boundaries. Consult [the general framework](../background/universal.md) for the broader experiment model.

**Replacement theorem.** One deterministic replacement works for every such housing if and only if a restoring inspection within $B$ can determine the class

$$
x\sim y\quad\Longleftrightarrow\quad
f(x)=f(y)\text{ for every }f\in\mathcal F.
$$

**Proof.** Keep the class, restore the part, signal readiness and then answer the selected function. Every answer and boundary setting then matches the reference. Induction over calls preserves the public interaction for every choice of public interventions. The bound on each inspection prevents a silent nonreturn. Conversely, each terminal inspection transcript must be compatible with only one class. Otherwise choose a first request on which two compatible settings differ. The replacement would give the same answer for both. A first-call housing can also reject a failure to restore. This proves necessity. The number of classes is exactly the minimum number of distinct private memory values **at readiness**, provided inspection is feasible and no further information source is available.

A different program can use a different probing strategy or a different layout. It may forget everything except the class at readiness. The proof covers a family of programs because the housing can delay its request. Revealing the request first changes the quantifiers. The [active comb](../travel/adaptive_reader.md) gives a related example where checking a proposed value costs less than learning the whole value.

### A sharp count for an extra observation

Suppose $X$ is finite and there is one additional private signal at entry. Its label can depend arbitrarily on the initial setting. A subset $S\subseteq X$ is *readable* if a single restoring inspection within $B$ works with the promise $x\in S$. Form a hypergraph on $X$ whose edges are the inclusion-minimal unreadable subsets. A proper coloring gives at least two colors to each such edge.

**The least possible number of signal values is the chromatic number of this hypergraph.** Each label class must be readable. Conversely a proper coloring contains no forbidden subset inside one color, so the reader can run the strategy for that color. This works because a strategy still works when its set of possible starts shrinks. If a singleton fails, no initial label suffices. With unrestricted binary storage an alphabet of size $m$ takes $\lceil\log_2 m\rceil$ bits.

Pairwise tests can miss the entire obstruction. Consider three sealed sliders. The center reads zero on each. The left and right contacts respectively carry $00,01,10$. With two steps including restoration, the reader can check either side but cannot visit both. Any pair of sliders can be distinguished. The triple cannot. One initial bit separating the first slider from the other two is sufficient. If the eventual question is simply “what is the left bit?” or “what is the right bit?”, either can be answered without this extra bit when announced before inspection.

This free choice of initial labeling is a special assumption. A dot attached to a rotating part must report the same value whenever that site passes the contact. The [passive sensor bounds](../observation/sensor_bounds.md) and [fixed row experiment](../observation/sensor_lab.md) with its [paired search](../observation/sensor_synthesis.md) address different restrictions on what a physical site can encode.

## 2. A dial the controller must restore

A dial has $n\ge 6$ equally spaced sites. Its binary mark pattern is $w$. A hidden setting consists of the dial identity, the initial site $x$ and an immutable direction $\epsilon\in\{-1,+1\}$. After a signed displacement $t$ in clicks the reading is

$$
w[(x+\epsilon t)\bmod n].
$$

Read the initial bit for free. Each move advances or retreats one click and reveals the new bit. The controller chooses each move using any earlier replies. It must return to the starting site before answering. A complete turn returns the entire setting. No other quantity stores the winding. A preset reader fixes its moves before seeing any replies.

Take a library separating all settings, for instance binary questions asking whether the hidden setting equals each particular candidate. The answer library requires exact identification even though every individual answer is a bit.

**Unrestricted travel.** A collection of interchangeable dials admits exact inspection if and only if each pattern has no nonidentity rotation or reflection preserving it, and no two patterns agree after some rotation or reflection. Otherwise two settings have identical readings at every signed displacement. If the conditions hold, one forward lap identifies the oriented pattern and restores the dial. A pattern up to rotations and reflections is a *bracelet*. Call it asymmetric when these $2n$ readings as full strings are all distinct.

This is related to the cost of [distinguishing graph symmetries with two labels](https://people.hamilton.edu/documents/29HypercubeCost.pdf), [orientable sequences for location and direction sensing](https://arxiv.org/abs/2108.03069) and [adaptive versus preset distinguishing sequences](https://www.site.uottawa.ca/~ural/publications/C-08-SAC-SE.pdf). The questions below combine sparse markings, adjacent moves and a compulsory return.

**Three marks.** Zero, one or two marks always admit a reflection. With three marks, write their cyclic gaps as positive numbers of clicks summing to $n$. Asymmetry is equivalent to all three gaps being different. Indeed rotations and reversals of three positions realize every permutation of the gaps. Thus the maximum number of dial identities readable with three marks each is precisely the number of triples

$$
1\le a<b<c,\qquad a+b+c=n .
$$

For example at $n=11$ the five triples are $(1,2,8),(1,3,7),(1,4,6),(2,3,6),(2,4,5)$. One binary contact distinguishes all 110 oriented settings in eleven moves. If the design needs just a single dial, three dots suffice at every $n\ge6$ by using gaps $1,2,n-3$.

## 3. Exact time with three or four marks

Measure the worst number of moves, including return. The four-mark result below concerns **one known layout** with unknown starting site and direction. A set of layouts can require additional tests to tell the layouts apart.

| Asymmetric layout | Best preset reader | Best adaptive reader |
|---|---:|---:|
| Any three marks | $n$ | $n$ |
| Any four marks, even $n$ | $n$ | $n$ |
| Four marks, odd $n$, satisfying the gap rule below | $n$ | $n-1$ |
| All other asymmetric four-mark layouts | $n$ | $n$ |

For odd $n=2h+1$ the exact rule for a faster reader is that, up to rotation and reversal, the four consecutive gaps are

$$
\boxed{(a,g,b,c),\qquad g=h+1-a,\quad b+c=h,\quad a<\min(b,c),\quad b\ne c.}
$$

There are $p(p-1)$ such bracelets, where $p=\lfloor(h-1)/2\rfloor$. Consequently the first saving occurs at eleven sites. The two fast layouts there have gaps $(1,5,3,2)$ and $(1,5,2,3)$. The result places no upper bound on the saving from five or more marks.

### A short route must stay inside a short interval

Write $H=\lfloor(n-1)/2\rfloor$. A closed inspection using fewer than $n$ clicks has net signed displacement zero. Its visited displacements form a consecutive interval with span at most $H$, since the route must cross each unit of span at least twice. Span counts edges, so the interval contains one more site than its span. A return may revisit marked sites but cannot reveal new data from those visits.

Pick a gap $d$ between successive marks. Its neighboring gaps have lengths $u\le v$. The following local restrictions hold for any successful inspection with span at most $H$ on every branch.

1. **Always $d+u\le H+1$.** Answer blank on the first $d-1$ distinct sites, then marked at the next new site. These sites form an interval. The blanks fill the gap interior and the first marked site can be either endpoint. Both orientations remain possible. If the reader stops earlier, the blanks alone already fail to distinguish the orientations. To separate the two settings one must extend at least $u$ more sites past the first mark or at least $u+1$ past the other side of the blanks. Thus the necessary span is at least $d-1+u$. The same argument works for $d=1$ by starting at a mark.
2. **If $d+u=H+1$, the gap must strictly exceed both neighbors.** If $d\le u$, start at a mark. Until the first displacement of magnitude $d$, answer blank elsewhere. Place the other end of the gap at whichever of $+d,-d$ is reached first. Exchanging the endpoints gives two settings, both with all earlier readings. Once both marks are present, a third is impossible within span $H=d+u-1$. Stopping before reaching the second mark also leaves the ambiguity.

   The other possibility to exclude is $u<d\le v$. Use the blank interval from part 1. Distinguishing the two orientations now requires spending all remaining span on the first mark's side. In the placement with next gap $v$ the next $u$ readings are blank. The same transcript is possible with preceding gap $v$ and next gap $d$, by reversing at the common vertex of the two gaps. There are enough earlier blanks because $v\ge d$. No remaining site can separate these placements.

For a **preset** route, if $d+u\ge H+1$, there are two settings agreeing throughout any specified interval of span at most $H$. Exchange the ends of the gap. Along the gap and for $u-1$ further sites beyond the far end, both settings agree. This common interval has span $d+u-1\ge H$ and can be shifted to cover the prescribed observations. Thus preset reading requires a full lap whenever such a gap exists.

### Why three marks always cost a lap

Sort the gaps $a<b<c$. If $a+b\ge H+1$, apply the two restrictions to $d=b$ with neighbors $a,c$. The strict maximum condition fails. Otherwise $a+b\le H$ gives $c\ge n-H\ge H+1$ and $c+a\ge H+2$, violating the first restriction.

### Why even dials cannot save a step with four marks

Of the four sums of adjacent gaps, opposite sums add to $n$. For $n=2h$ at least two adjacent sums are at least $h=H+1$, by choosing one from each opposite pair. The gap shared by those two sums must be strictly larger than both neighbors. At least one of these two sums is exactly $h$, or restriction 1 already fails. The sum opposite that equality is also $h$. It forms another adjacent pair of large sums with the other chosen sum. The shared gap in that second pair is next to the first shared gap. Both cannot be strict local maxima.

### Which odd dials can save a step?

Let $n=2h+1$, so $H=h$. Exactly one sum in each opposite pair is at least $h+1$. The two large sums are adjacent. Call their shared gap $g$, and orient the cycle as $(a,g,b,c)$ with $a\le b$. Equality $a=b$ gives a reflection, so $a<b$. The two restrictions force $g>b$, $g+a=h+1$ and $b+c=h$. Thus $c\ge a$. They also force span at least $h$ on some branch. This proves the $n-1$ lower bound for adaptive reading and the full-lap bound for preset reading.

There are two further obstructions, both caused by consecutive equal gaps.

- **If $c=a=r$,** then $g=b+1$ and $h=r+b$ with $r<b$. Start at the middle mark of the consecutive gaps $r,r$. The two centered orientations differ first at distance $r+b=h$ on either side. Thus until distance $2r<h$ is reached, the reader must follow one side without inspecting the other. Now compare the settings starting at either outer mark of this triple and looking inward on that chosen side. Both give the same first mark after $r$ steps and another at $2r$. They agree with the centered case up to the step before $2r$. After reaching $2r$, either setting needs at least $b$ more span to see any difference, beyond the allowed $h$.
- **If $b=c=r$,** then $h=2r$, $g>r>a$. Start at the middle mark between the equal gaps. Call the first side explored to distance $r$ positive. The two centered orientations require reaching $r+a$ on one side to tell them apart. Going to $-(r+a)$ is already impossible within span $2r$. Use the centered orientation giving a blank at $r+a$. The setting at the outer mark with preceding gap $g$, looking inward through $r,r$, agrees so far. These two settings can first differ at $-r$ or $+2r$. The former is now out of range. Reaching $+2r$ forces all inspections to have stayed on the nonnegative side. But both outer marks looking inward give the same complete readings there, with marks at $0,r,2r$. Thus no strategy works.

This proves necessity of the displayed gap rule. Conversely, its strict inequalities make $g$ the unique largest gap and $a$ its smaller neighbor. All four lengths are distinct. They uniquely fix the chosen representative up to rotation and reversal. To count the possibilities, choose $a$ and $\min(b,c)$ as two distinct numbers from $1$ through $p$, in increasing order. The larger of $b,c$ is then fixed by their sum. Either order works, giving $2\binom p2$ layouts.

### A reader attaining the bound

Move right to the first mark at distance $t$, possibly zero. Write $L,R$ for the actual gaps immediately left and right of that mark. The initial blanks tell us $L>t$. Because all four lengths differ, the ordered pair $(L,R)$ determines the mark and direction. Subtract $t$ steps to recover the original setting.

Choose how far to read on either side of this mark. The inspected distances on the left and right will sum to at most $h$, and the left distance will include the initial $t$ steps. Complete all rightward reading first, reverse to the chosen left endpoint and return to the original site. This costs twice the span.

1. If $t>\max(b,c)$, then $L=g$. Read $a$ steps farther right. A mark means $R=a$, otherwise $R=b$. The span is at most $g-1+a=h$.
2. Otherwise, if $b>c$, inspect $b$ to the left and $c$ to the right. On the left only $g$ can be out of range, so $L$ is known. If $L$ is $a$ or $b$, its possible neighbors are $g,c$, distinguished by distance $c$. If $L$ is $g$ or $c$, the alternatives are $a,b$, also distinguished within $c$.
3. Otherwise $b<c$. The two adjacent gaps belong one each to $\{a,b\}$ and $\{c,g\}$. Read $b$ steps right. If a mark has appeared, $R$ is known and $L$ is $c$ or $g$. Inspect $c$ to the left. If no mark appeared, $L$ is $a$ or $b$, so $t<b$. Extend the right inspection to $c$ to determine $R$, then inspect $b$ on the left.

A missing mark within the stated range always means the **nearest** one is beyond that range. Later marks can be ignored. The procedure uses at most $2h$ moves, restoring the dial before the housing chooses a question. The reader can always complete a sweep of exactly $2h$ by extending the first case's rightward distance to $h-t$ if a fixed charge is desired. Direction changes and the timing of contacts still need to remain private.

### What one hidden bit changes

Put a three-mark dial in a second housing. Crossing a fixed seam toggles a hidden bit in either direction. Inspection must restore that bit too. The contact cannot read the bit, and the questions still concern only the original dial setting. The seam itself gives no report. This is a two-sheet version of [remembering route history in a physical cover](../universal/topological_computation.md).

A single lap now fails to restore the mechanism. Returning with nonzero net displacement requires at least $2n$ moves. Reading all $n$ sites by going out and back costs only $2(n-1)$. Thus an optimal inspection returns with zero net displacement. The same argument applies to a tether requiring exactly zero winding.

**With sorted gaps $a<b<c$, the exact minimum costs in the new housing are**

$$
\begin{aligned}
\text{adaptive}&=2(c+a-1),\\
\text{preset}&=2\max\{c+2a-1,\ a+2b-1\}.
\end{aligned}
$$

For gaps $m,m+1,m+2$, the original dial takes $3m+3$ moves either way. In the second housing the adaptive reader takes $4m+2$ moves and the preset reader takes $6m+2$. Their difference grows with the size of the dial.

**Adaptive proof.** The blank-interval argument for the longest gap forces span at least $c-1+a$. Each unit of span costs at least two moves. For an upper bound go right to the first mark at distance $t\le c-1$. As before $L,R$ are the nearest gaps on the two sides, and $L>t$. They are two distinct members of $\{a,b,c\}$.

- If $t\ge b$, then $L=c$. Reading $a$ farther to the right distinguishes $R=a$ from $R=b$.
- If $t<b$, first read $a$ farther to the right. If $R=a$ or $t\ge a$, inspect $b$ to the left of the mark. In either case $L$ is $b$ or $c$, and knowing it plus whether $R=a$ determines $R$.
- Otherwise $t<a$ and $R\ne a$. Extend the right inspection to $b$ and inspect $a$ on the left. This distinguishes $R=b,c$ and then $L=a$ from the other remaining gap.

The first case needs span at most $c-1+a$. The other two need $a+b\le c-1+a$. Sweep right, then left, then back to the start. That meets the lower bound.

**Preset proof.** A fixed inspection reveals a specified consecutive interval. Find the largest span on which two distinct oriented settings can agree. With two marks in common the intervening gap $d$ is uniquely identified. The two settings exchange its ends. If $u$ is the smaller neighboring gap, the common interval can extend at most $u-1$ sites past each end, and both extensions are attainable together. Thus the largest such span is

$$
\max\{c+2a-2,\ a+2b-2\}.
$$

An interval with all three marks resolves the setting. With one mark, the blanks on the two sides are bounded by the smaller corresponding gaps in the two settings, minus one per side. If both smaller gaps are at most $b$, the span is at most $2b-2$. If one is $c$, both settings use $c$ on that side, so they must use different other gaps and the span is at most $c+a-2$. A blank interval has span at most $c-2$. None exceeds the displayed maximum. Shifting the common interval defeats any shorter test. Reading one site farther distinguishes all settings, and the out-and-back route costs twice its span.

The same binary contact and the same questions now require different inspection algorithms. The hidden bit changes the **restoration condition**, even though it conveys no additional information to the reader.

## 4. Independent checks

An in-memory minimax search tested every asymmetric four-mark bracelet from 6 through 35 sites. Generate each binary word of the required weight, retain its lexicographically least representative under rotations and reversal and reject those with fewer than $2n$ distinct transforms. Use all transforms as possible hidden starts. Divide them by the initial bit.

For each remaining set of candidates, visited interval $[\ell,r]$, current position $p$ and remaining budget $B<n$, test the two possible next previously unseen displacements $u=\ell-1,r+1$. Moving there costs $|u-p|$. Partition the candidates by the new bit. One chosen move must work for **both** nonempty answer branches. A singleton requires the remaining distance $|p|$ to return, and an empty branch succeeds vacuously. Repeated known readings give no information, so any motion to the next unseen site can be shortened to the direct path. This search uses no gap classification.

| Sites | Asymmetric four-mark layouts | Finish in fewer than $n$ clicks |
|---:|---:|---:|
| 9 | 4 | 0 |
| 10 | 6 | 0 |
| 11 | 10 | 2 |
| 12 | 14 | 0 |
| 15 | 35 | 6 |
| 16 | 44 | 0 |
| 19 | 84 | 12 |
| 35 | 680 | 56 |
| All sizes from 6 through 35 | 5,748 | 280 |

Every faster layout agreed with the gap formula. A separate replay of the explicit reader distinguished all **16,016** oriented starts across the 280 faster layouts, comparing settings within each layout. A second search branching on every unit move independently confirmed the four-mark counts from 7 through 18.

For the hidden-bit version, search the same interval states with a zero net return and initial budget up to $2n-2$. Check the preset answer separately by comparing prefixes of all oriented rotations until every prefix differs. Both formulas matched all 406 asymmetric three-mark bracelets on 6 through 27 sites. The general results rest on the proofs.

## 5. How a surrounding mechanism can break the result

- **A moving inspection port.** A sleeve moving behind a contact can realize this ideal reading only if its orientation is fixed, clicks are reliable and the original setting can be restored. If a turn also winds a spring or advances another hidden counter, a full lap may no longer restore the state.
- **Public clues.** A player who hears the reversal point, observes intermediate signals or interrupts an inspection may distinguish two controllers with the same final answer. A timed housing can also distinguish controllers with different response times. The [strategy limits](../background/universal_limits.md) discuss why successful records alone are insufficient.
- **Scored movement.** If probing adds to an existing movement budget, include those charges in the transfer. A fixed charge per inspection can still change the ranking of routes making different numbers of inspections. In the [directed pricing model](../universal/prices.md), an exact potential difference telescopes over complete traversals. If a board uses [multiple copies of a station](spine_bounds.md), returning to its label can still land in the wrong copy. Recheck [the first reverse crossing](../travel/price_limits.md) after changing a price. A partial retreat can already reveal information outside a complete-row score. See [physical stroke measurement](../universal/stroke_cost.md).
- **Different questions.** [Ring Census](../observation/ring_observer.md) asks about an unknown partition using return counts or named probes. Here the layout library is known, the start and direction are hidden, and queries must leave the dial as found. Transferring the numerical bounds between those protocols would require a separate argument.

For a tabletop falsification, write the gaps $1,5,3,2$ around eleven stops. Have a keeper secretly choose a starting site and direction. Show only a dot or blank at the current stop. The reader has ten clicks to identify the setting and restore the stop. A skeptic can choose the question after those ten clicks. Changing one gap pattern or letting the keeper move during the read creates a different experiment.
