# What should the mechanism have to preserve?

[Directed maze pricing](realization.md) asks whether every affordable finish follows the arrows. [Counterweight](overlays.md) asks whether a reader can score a route from the marks it sees. These tests give different prices on the same board. The example below separates them by an arbitrarily large factor.

## The fork with one marked row

Use six stations on three levels. Start at S. Stop on the first visit to G or F. Either finish submits a route for scoring. The scorer must announce **which** exit was reached, with no view of the exit itself. All rows can be crossed both ways. Every completed crossing reports one bit, set only on S–Y, in either direction.

| From level | To level | Rows | Price in either direction |
|---|---|---|---|
| 0 | 1 | S–X, S–Y | K |
| 1 | 2 | X–G, Y–F | K |
| 1 | 2 | X–T, Y–T | K+p |

T is a turning point at level 2. Choose integers $0\le p\le W$ and $K\ge1$. An independent judge submits exactly the finishes costing at most $2(K+W)$, the horizon-two cap of the [layered construction](realization.md#7-directed-puzzles-using-a-symmetric-price). W is a declared upper bound. The observer need only score submissions.

**The least base price for correct scoring is $W-p+1$. The least base price for forward-only finishes is $W+1$.** Varying p realizes every integer threshold between 1 and $W+1$ on the same graph with the same fixed sensor.

* If $K\le W-p$, the two routes S–X–T–X–G and S–X–T–Y–F both fit. Each costs $4K+2p$. Their bit strings are 0000, their motion down or up the layers is identical, and their per-step prices match. Even giving the reader these two extra channels cannot resolve the verdict.
* If $K>W-p$, any finish visiting T would require at least four crossings including two surcharged ones. That costs too much. Deleting T leaves S–Y as a bridge. The number of set bits is odd exactly at F. A two-state parity reader suffices. The two direct finishes still fit.
* S–X–S–X–G costs $4K$ and fits whenever $K\le W$. Above that threshold every finish involving a backward step costs too much, since it uses at least four crossings.

With $p=W$ even the smallest positive K works for the reader. The forward-only test still costs a factor of $W+1$ in base price. This separates two verification requirements. It gives no mechanical one-way action. Moving the sensor, observing the final station directly or demanding a full reconstruction of the walk would change the question.

## Two budgets for one observation

For a finite layered board, start at level 0 and finish on level H. Each row changes the level by one and costs $K+w$ with $0\le w\le W$. Allow a finite mission register and any fixed report per crossing, including a bit that is zero on most rows. Keep the stopping rule explicit. Consider **pairs of finished walks with identical reports and opposite verdicts**. A scorer exists exactly when no such pair fits the cap on both walks. Necessity follows because its input is identical. For sufficiency assign the common verdict to each submitted word.

Each pair has equal length, hence the same number b of backward steps, and length $H+2b$. Let u and v be the respective sums of w. The pair obstructs scoring precisely when

$$
2bK+\max(u,v)\le HW.
$$

Any obstructing pair with $b=0$ defeats every K. Otherwise, among opposite-verdict pairs with $b>0$, the least successful positive integer base is one plus the largest nonnegative value of $\lfloor(HW-\max(u,v))/(2b)\rfloor$, using zero if none exists. It suffices to inspect $2b\le HW$. For this threshold formula the report relation and verdicts must stay fixed as K changes. Reporting each actual price works when K is common and known, since one may subtract it.

Search two copies in step, following equally reported rows and debiting **each copy's own budget**. Do not add the two expenses. A pair with totals 1 and 9 violates a per-walk cap of 5 even though its combined cost is 10. A state bound for this search must include the unfinished mission and the remaining budget in each copy. Simultaneous advancement assumes exactly one report symbol per crossing. Silent events need a separate treatment.

### Reproduce the check

The following Python 3 program checks every $0\le W\le12$, all $0\le p\le W$ and all $1\le K\le W+1$ twice. The extra observations in the second pass are price surcharge and travel direction. It explores the two walks directly, without using the bridge criterion. Pairing any walk with itself also detects backward travel. All 1,638 comparisons passed.

```python
def check(W, p, K, rich):
    # Track both stations and budgets, plus a reversal flag on the first path.
    graph = {v: [] for v in "SXYGFT"}
    for a, b, w in (("S","X",0), ("S","Y",0), ("X","G",0),
                    ("Y","F",0), ("X","T",p), ("Y","T",p)):
        bit = (a, b) == ("S", "Y")
        for u, v, back in ((a, b, False), (b, a, True)):
            if u not in "GF":
                label = (bit, w, back) if rich else bit
                graph[u].append((v, K+w, label, back))
    cap = 2*(K+W)
    todo = [("S", cap, "S", cap, False)]
    seen = set(todo)
    conflict = reversal = False
    for x, i, y, j, old in todo:
        if x in "GF" and y in "GF":
            conflict |= x != y
            reversal |= old
        for u, a, r, back in graph[x]:
            for v, b, s, _ in graph[y]:
                pair = (u, i-a, v, j-b, old or back)
                if r == s and a <= i and b <= j and pair not in seen:
                    todo.append(pair)
                    seen.add(pair)
    return conflict, reversal

tests = 0
for W in range(13):
    for p in range(W+1):
        for K in range(1, W+2):
            for rich in (False, True):
                assert check(W, p, K, rich) == (K <= W-p, K <= W)
                tests += 1
print(tests)
```

## Other ways the same distinction appears

| Question to settle first | What to read |
|---|---|
| Does the scorer have enough information to enforce the mission? | In [Counterweight](overlays.md#a-fixed-binary-reader) the three-exception reader verifies the intended plays. Two exceptions preserve both shortest costs on the small boards yet admit seven extra shortest walks on one. |
| Is a return light an oracle for counts or a diagnostic tool on a single machine? | [Ring observation](ring_observer.md) requires horizons of n/2 for exact counts versus n−3 adaptive or n−1 preset probes on a fixed hidden permutation. These are different units of work. |
| Can a successful record be chosen blindly? | The [hidden selector](interfaces_lean.md#which-information-must-survive-the-join) has both successful button choices across possible settings, but no button succeeds in every setting. The [policy transfer theorem](interfaces_lean.md#from-complete-records-to-adaptive-play) specifies which decision histories and verdicts must transfer. |
| What must the physical model preserve? | A [single lifted route and a lower bound](lifting.md) suffice for an optimum. Proving a reader sound requires examining every submitted record, including detours. [Slot separation](dial_transfer.md) illustrates how to account for partial traversals. |
| Does a large distance buy strategic choices? | The [six-population search](track_census.md) includes a unique 187-step optimum without forward choices after excluding immediate undo. [Successful-word comparison](behavior.md) detects hidden restrictions that optimum distance alone misses. |
