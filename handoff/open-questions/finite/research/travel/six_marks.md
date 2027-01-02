# How many clicks does a sixth mark save?

**With six marks a reader needs half a lap and a little more: on a wheel of n sites, n at least 12, the least number of clicks is exactly twice the ceiling of n/4, plus two.** The extra above half a lap is 2, 7/2, 3 or 5/2 clicks when n leaves remainder 0, 1, 2 or 3 on division by four. It never grows.

Take a wheel with **20 sites** and put marks at sites **0, 1, 4, 8, 9, 14**. The gaps between successive marks are 1, 3, 4, 1, 5, 6. Somebody sets the wheel to an unknown site and may have put it in back to front. You feel one site at a time, turn the wheel click by click, and must leave it where you found it. **Twelve clicks always suffice** to find both the starting site and the direction. No layout of six marks allows eleven. The best layout of five marks on this wheel needs fourteen, and three marks need the full twenty.

The rule for that wheel is short. Turn right to the first mark and feel one site beyond it. If you have moved at all before the mark, or that next site is marked, turn left until you are five sites left of the first mark, and go home. Otherwise go on right until you are five sites beyond the mark, go back left to one site before it, and go home.

This settles the additive term for six marks that the [five-mark note](reader_bound.md) left open. It uses the model of that note: one known binary wheel, a free first bit, one click per move and bit, moves chosen from earlier bits, a compulsory return, and the worst case over all starting sites and both directions. Write $A_6(n)$ for the least worst-case cost over all layouts of six marks on $n$ sites.

## Result

| Statement | Status |
|---|---|
| $A_6(n)\le 2\lceil n/4\rceil+2$ for every $n\ge12$ | written |
| $A_6(n)\ge 2\lceil n/4\rceil+2$ for every $n\ge41$ | written |
| The exact value for every $n$ from 9 through 100 | computed |
| For $n$ a multiple of four, $16\le n\le100$, exactly six layouts attain the minimum | computed |

Together these give

$$
A_6(n)=2\lceil n/4\rceil+2\qquad(n\ge12).
$$

Put differently, a budget of $2h<n$ clicks suffices for some layout only when $n\le 4h-4$. Below nine sites every layout of six marks has a symmetry, so no reader succeeds.

| Sites | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 24 | 28 | 32 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Six marks | 9 | 10 | 10 | 8 | 10 | 10 | 10 | 10 | 12 | 12 | 12 | 12 | 14 | 14 | 16 | 18 |
| Five marks | 9 | 10 | 10 | 10 | 10 | 12 | 10 | 12 | 12 | 12 | 14 | 14 | 14 | 16 | 20 | 22 |

The number of layouts that attain the minimum, up to rotation and reversal, also settles into a pattern.

| Remainder of n modulo 4 | Excess above n/2 | Optimal layouts | Seen for |
|---:|---:|---:|---|
| 0 | 2 | 6 | $16\le n\le100$ |
| 1 | 7/2 | 62 | $41\le n\le97$ |
| 2 | 3 | 34 | $34\le n\le98$ |
| 3 | 5/2 | 10 | $27\le n\le99$ |

On $4h-4$ sites the six are the layouts $(1,a,b,1,c,d)$ where $a,b,c,d$ are $h-3,h-2,h-1,h$ in any order. Up to rotation and reversal this is a choice of which two of the four share a side, and of one of the two ways to face the pairs.

## The sweep

**Lemma.** Let $a,b,c,d$ be four different whole numbers from 2 through $h$. On the layout $(1,a,b,1,c,d)$ a reader needs at most $2h$ clicks.

Turn right to the first mark $M$, at distance $t\ge0$. Let $L,R$ be the gaps just left and right of $M$ as the reader sees them. Then $L>t$. Call 1 the short gap and $a,b,c,d$ the long ones. Each short gap lies between two long ones, and each long gap has one short and one long neighbor. Feel the site just right of $M$.

* **That site is marked, or $t\ge1$.** In both cases $L$ is long: if $R=1$ because neighbors of a short gap are long, and if $t\ge1$ because $L>t$. Go left to $h-1$ sites left of $M$, which passes the start because $t\le h-1$. At most one long gap exceeds $h-1$, so the reading determines $L$. We know whether $R$ is the short neighbor of $L$ or the long one. So the mark and the direction are known.
* **That site is blank and $t=0$.** Then $R$ is long. Go right to $h-1$ sites beyond $M$. This determines $R$. Then go to the site just left of $M$. It shows whether $L$ is the short neighbor of $R$ or the long one.

The two extents, measured from $M$, add to $h$, and the sweep right, left and home costs $2h$ clicks. Subtracting $t$ recovers the start. ∎

**Upper bound.** For $n\ge16$ put $h=\lceil n/4\rceil+1\ge5$. The sums of four different numbers from $2,\dots,h$ are all the integers from 14 through $4h-6$, and $14\le n-2\le4h-6$. So some layout $(1,a,b,1,c,d)$ has $n$ sites. Starting from $h-3,h-2,h-1,h$ it is enough to lower the smallest entries. For $n=12,13,14,15$ the layouts $(1,1,2,1,3,4)$, $(1,1,2,1,3,5)$, $(1,1,2,1,4,5)$ and $(1,1,3,1,4,5)$ cost 8, 10, 10 and 10 by the finite search.

## Why no layout does better

Let $h\ge11$ and suppose a layout with $n\ge4h-3$ sites is read in at most $2h+1$ clicks. Since this is less than $n$, every route has net displacement zero. So its length is even, and the sites it visits span at most $h$. We derive a contradiction. Every $n\ge41$ is at least $4h-3$ for $h=\lceil n/4\rceil\ge11$, which gives the bound.

### Rules for neighboring gaps

The [five-mark note](reader_bound.md#a-local-constraint-and-a-five-gap-bound) proves that a gap $d$ with neighbors $u\le v$ satisfies

$$
d+u\le h+1,\qquad d+u=h+1\ \Longrightarrow\ d>v.
$$

Three more rules follow from one remark. **If two different settings agree at all displacements strictly between $-P$ and $Q$, then $P\le h$ or $Q\le h$**, because the common route must reach $-P$ or $Q$ to tell them apart.

* **Twins.** Let two adjacent gaps both equal $x$, with outer neighbors $y$ and $z$. Start at their common mark, in both directions. Then $x+\min(y,z)\le h$. If $y=z$, and the next gaps outward are $w,w'$, then $x+y+\min(w,w')\le h$.
* **Equal neighbors.** Let a gap have neighbors $x,x$, with next gaps $w,w'$ outward. Start at one end of the gap and exchange its ends. Then $x+\min(w,w')\le h$.
* **Half turn.** Let the layout be $(x,y,p,x,y,q)$ with $p\ne q$. Start near the middle of the stretch $x,y$, in both places where it occurs. Then $\lfloor(x+y)/2\rfloor+\min(p,q)\le h$.

### Two small gaps

Join every gap to a smaller of its two neighbors and thin these links to a minimal set that still touches all six gaps. Its pieces are single links or pairs of links with a common middle. Three single links would give $n\le3(h+1)<4h-3$. So there are two pairs, and the layout is $(y,a,b,z,c,d)$ where the sums $y+a$, $y+d$, $z+b$, $z+c$ are all at most $h+1$. Adding them gives $n\le4(h+1)-y-z$, hence $y+z\le7$. The total shortfall of the four sums is at most $7-y-z$, so $a,b,c,d$ are all at least $h-5$, and the sum of any two of them exceeds $h$.

If $y+a=h+1$, then $a>b$. Indeed the link was chosen by a gap that exceeds its other neighbor, and $y\le6$ is not the larger end. The same holds for the other three sums. By the rule of equal neighbors, $a\ne d$ and $b\ne c$. Let $y\le z$. Then $a+d\le2(h+1-y)-1$ and $b+c\le2(h+1-z)-1$, so $n\le4h+2-y-z$ and $y+z\le5$.

* **$y=z=1$.** Here $a+b+c+d\ge4h-5$ and all four are at most $h$. No two are equal. For $a=b$ or $c=d$ use the second rule of twins. For $a=c$ use the half turn with the stretch $1,a$. If $a=c=h$, then $b,d\le h-1$ and the smaller is at least $h-4$. If $a=c=h-1$ the smaller is at least $h-3$, and if $a=c=h-2$ it is at least $h-1$. In each case the half turn rule fails for $h\ge9$. The case $b=d$ is the same. Four different numbers up to $h$ add to at most $4h-6$, a contradiction.
* **$y=1$, $z=2$.** Here $a+b+c+d\ge4h-6$, $a,d\le h$ and $b,c\le h-1$. If $b=h-1$ then $a\le h-2$, and the sum is at most $4h-8$ when $d<a$ and at most $4h-6$ in general. Up to reversal, which exchanges $a$ with $d$ and $b$ with $c$, we may take $a>d$. Then $b\le h-2$. If also $c\le h-2$, equality holds throughout and $\{a,d\}=\{h,h-1\}$, $\{b,c\}=\{h-2,h-3\}$. If $c=h-1$ then $d\le h-2$. This leaves six layouts $(1,a,b,2,c,d)$, treated below.

| $a$ | $b$ | $c$ | $d$ |
|---|---|---|---|
| $h$ | $h-2$ | $h-3$ | $h-1$ |
| $h$ | $h-3$ | $h-2$ | $h-1$ |
| $h$ | $h-2$ | $h-1$ | $h-2$ |
| $h-1$ | $h-2$ | $h-1$ | $h-2$ |
| $h$ | $h-3$ | $h-1$ | $h-2$ |
| $h$ | $h-2$ | $h-1$ | $h-3$ |

* **$y=1$, $z=3$.** The sum must be at least $4h-7$. If $b=h-2$ then $a\le h-3$ and the sum is at most $4h-8$. The same holds for $c=h-2$. If $b,c\le h-3$ the sum is at most $(2h-1)+(2h-7)$.
* **$y=1$, $z=4$.** The sum must be at least $4h-8$. With $b=h-3$ it is at most $4h-11$, and with $b,c\le h-4$ at most $4h-10$.
* **$y=z=2$.** The sum must be at least $4h-7$, and both $a+d$ and $b+c$ are at most $2h-3$. If both are equal to $2h-3$, the rule that $h-1$ exceeds its neighbor makes the layout repeat after a half turn. Otherwise, up to symmetry, it is $(2,h-1,h-3,2,h-1,h-2)$. The half turn rule with the stretch $2,h-1$ gives $\lfloor(h+1)/2\rfloor+h-3\le h$, which is false.
* **$y=2$, $z=3$.** The sum must be at least $4h-8$. With $b=h-2$ or $c=h-2$ it is at most $4h-9$, otherwise at most $4h-10$.

### The six layouts that are left

These pass every rule about pairs of settings. They fail because of travel: the reader would have to turn back once too often.

The layout is $(1,a,b,2,c,d)$ with long gaps of at least $h-3$. Answer blank until the reader first stands at displacement $2$ or $-2$, and answer marked there. By symmetry let it be $2$ and call this mark $M$. So far the reader has seen only sites from $-1$ to $2$. Answer blank at every later site.

**Step 1. The reader must feel displacement 4, and before that it sees no site left of $6-h$.**

*When $c=h-1$.* Compare two settings. In both, $M$ has the gap $c$ on its left. On its right it has 2 in one and $d$ in the other. They differ only at 4 and beyond, or at $-c=1-h$ and beyond. The second is $h+1$ away from $M$. So 4 is visited. Coming to 4 after $2-c$ costs at least $2+c+(c+2)+4>2h+1$ clicks. So up to the visit of 4 all readings fit both settings. If a site $s<-1$ is visited before 4, the route costs at least $2+(2-s)+(4-s)+4$ clicks, which gives $s\ge6-h$.

*In the first two rows of the table.* Here $a=h$. Compare the settings where $M$ has $a$ on its left and 1 or $b$ on its right. They differ only at 3 and beyond, or at $1-h$ and beyond, which is too far from $M$. So 3 is visited, and not after $2-h$, since that costs $2+h+(h+1)+3$. As before any site $s<-1$ seen earlier satisfies $2+(2-s)+(3-s)+3\le2h+1$, so $s\ge5-h$. Now let $e$ be the one of $b,c$ equal to $h-2$. Compare the settings where $M$ has $e$ on its left, and on its right 2 or the other neighbor of $e$. They differ only at 4 and beyond, or at $2-h$ and beyond, which is $h+1$ away from 3. So 4 is visited. It is not visited after $2-e=4-h$, since the route through 3, $4-h$, 4 and home costs $3+(h-1)+h+4$. The bound $s\ge6-h$ follows as in the first case.

**Step 2. Four settings remain and cannot be told apart.** The reader has seen $M$ and blanks between $6-h$ and 4. So $M$ may lie between $a$ and $b$, or between $c$ and $d$, in both directions. All four settings are blank apart from $M$ strictly between $5-h$ and $h-1$, so the reader leaves that interval.

Suppose it does so at $h-1$. In every row of the table two of the long gaps are at least $h-1$. Take the two settings with such a gap on the right of $M$. They agree strictly between $5-h$ and $h+1$. Reaching $5-h$ makes a span of $2h-6>h$, and reaching $h+1$ makes a span of $h+1$ from the start. Suppose instead it leaves at $5-h$. Take the two settings with a gap of at least $h-1$ on the left of $M$. They agree strictly between $3-h$ and $h-1$. Reaching $3-h$ makes a span of $h+1$ with the site 4, and reaching $h-1$ makes a span of $2h-6$. Every continuation fails. ∎

## Computation

For each layout without symmetry the search takes all $2n$ settings and finds the least worst-case cost. A state is the set of settings still possible, the visited interval and the end at which the reader stands. Two programs were used.

* [`six_marks.cpp`](../../lab/six_marks.cpp) indexes states by the lowest possible setting and the interval. With the option `gaps` it first drops layouts that break the two published rules for neighboring gaps, and it covers 9 through 100 sites in a few seconds. With the option `all` it plays every layout at every budget, with no rule. That run covers 9 through 34 sites and gives the same minima and the same numbers of optimal layouts.
* [`six_marks.py`](../../lab/six_marks.py) is a separate minimax over single clicks and a rising budget. It agrees from 9 through 18 sites. It also repeats the known five-mark values through 16 sites and plays the sweep from every setting for 16 through 160 sites.

The argument above needs $h\ge11$. For smaller wheels the lower bound rests on the search.

## How to check

```
python3 -B lab/test_six_marks.py
g++ -O2 -o six_marks lab/six_marks.cpp
./six_marks 6 9 100 gaps
./six_marks 6 9 34 all
```

Each output line gives the sites, the least cost, the number of layouts played and the number that attain it. Add the word `show` to list them.

## Scope and limits

The reader knows the layout. The marks are equal, the wheel clicks reliably and the return is charged. With a preset route the cost is larger and is not treated here. The proof of the lower bound has not had a second reading. That there are exactly six optimal layouts at every multiple of four is checked through 100 sites and not proved. A web search for adaptive localization on a marked cycle, distinguishing sequences with return, and orientable sequences found no earlier result on this cost.
