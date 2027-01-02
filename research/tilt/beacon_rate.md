# Exactly how many tilts can the keeper ignore?

[Blind Beacon](tilt_beacon.md) has a sharp answer at every error budget. If
the keeper may silently skip up to $k$ commands, write $K=k+1$. The minimum
number of scheduled commands is

$$
L_k=9K+\left\lceil K/2\right\rceil
=\left\lceil 19K/2\right\rceil .
$$

Repeating each letter of the shortest ordinary script $K$ times costs
$10K$. We save exactly $\lfloor K/2\rfloor$ commands. The script is fixed
before play. A skipped command leaves the bead still. Every initial
chamber must end at the beacon, with no restriction on intervening stops.

## A script for any budget

Let $h=\lceil K/2\rceil$ and $s=\lfloor K/2\rfloor$. On the
[original two-level board](tilt_beacon.md#the-challenge), use

$$
z^K\,y^h\,x^h\,Z^h\,(yxZ)^s\,y^h\,X^K\,z^K\,Y^K\,X^K\,Z^K.
$$

Powers mean repetition. Uppercase means a positive tilt and lowercase
a negative tilt. Deleting a command costs the keeper one even when the bead
would have stayed still.

| Skips allowed | Least length | Shortest scripts |
|---:|---:|---:|
| 0 | 10 | 1 |
| 1 | 19 | 16 |
| 2 | 29 | 30,050 |
| 3 | 38 | 1,103,088 |

The length formula is proved below. The counts are from the
[finite search](../../lab/test_beacon_rate.py), counting different command
strings separately.

## Work backwards from failure

For a suffix, let $d_i$ be the fewest omissions making it fail from chamber
$i$, capped at $K$. If failure is impossible, use $K$. For the empty suffix
only the beacon has value $K$ and all others have value zero. Prepending
a command $c$ changes all values simultaneously by

$$
d'_i=\min(d_i+1,d_{f_c(i)}).
$$

The keeper can skip this command or execute it. Thus the script works
exactly when every entry reaches $K$. Entries can fall. Each can rise by
at most one per command.

Here are the chamber numbers and the command tables, in increasing
lexicographic order of $(x,y,z)$. The beacon is 10.

| Chamber | Coordinates | X | x | Y | y | Z | z |
|---:|:---:|---:|---:|---:|---:|---:|---:|
| 0 | 000 | 8 | 0 | 0 | 0 | 1 | 0 |
| 1 | 001 | 6 | 1 | 4 | 1 | 1 | 0 |
| 2 | 011 | 2 | 2 | 4 | 1 | 2 | 2 |
| 3 | 020 | 3 | 3 | 3 | 3 | 4 | 3 |
| 4 | 021 | 4 | 4 | 4 | 1 | 4 | 3 |
| 5 | 100 | 8 | 0 | 7 | 5 | 6 | 5 |
| 6 | 101 | 6 | 1 | 6 | 6 | 6 | 5 |
| 7 | 110 | 9 | 7 | 7 | 5 | 7 | 7 |
| 8 | 200 | 8 | 0 | 11 | 8 | 8 | 8 |
| 9 | 210 | 9 | 7 | 11 | 8 | 10 | 9 |
| 10 | 211 | 10 | 10 | 10 | 10 | 10 | 9 |
| 11 | 220 | 11 | 11 | 11 | 8 | 11 | 11 |

Two observations simplify the proof. If a command maps a set of chambers
into itself, the maximum entry on that set cannot rise. For other commands
it rises by at most one. In particular the maximum over all chambers never
rises. Every intermediate vector of a successful backward computation
therefore has at least one entry equal to $K$.

## Checking the construction

Read the proposed script backwards, keeping the case of each command.
After $Z^K X^K Y^K z^K X^K$, only entries 1 and 6 are positive and both
equal $K$. Apply $y^h$ and then $s$ rounds of $Zxy$. After $i$ rounds,
including $i=0$, the entries in order from 0 to 11 are

$$
(i,K,h+i,i,h+i,i,K,i,i,\min(i,2),0,i).
$$

Indeed $Z$ advances entries 0, 3 and 5 while clearing 9. Then $x$
advances 8, and $y$ advances 2, 4, 7 and 11. Entry 9 can recover only
twice after each $Z$. After
$Z^h$ the vector is

$$
(K,K,K,K,K,K,K,s,s,0,0,s).
$$

Now $x^h$ takes entry 8 to $K$ and 9 to $s$, using $s\le h$.
Then $y^h$ finishes entries 7, 9 and 11. Finally $z^K$ fills entry 10
while preserving the others. The length is $6K+4h+3s=9K+h$.

## Two forced cuts give the lower bound

All intervals here refer to the **backward** sequence of updates. Write
$A(c)$ for the number of copies of command $c$ in interval $A$.

### First cut, the first positive entry at chamber 1

Let $A$ end immediately before the first update that makes entry 1
positive. Throughout $A$ all entries on

$$
D=\{0,1,2,3,4,8,11\}
$$

stay zero. Only $X$ at 1 can leave this set in the table. Thus the next
command must be $X$ with $d_6>0$.

While $D$ stays zero, two implications hold.

* If $d_5>0$ then $d_9=0$.
* If $d_6>0$ then $d_9=d_{10}=0$.

They hold initially. For the first, $X,x$ set 5 to zero and $Y,y$
set 9 to zero. Under $Z$, keeping 5 positive requires a positive old 6,
so old 10 is zero by the second implication. The command $z$ leaves 5
and 9 unchanged. For the second, $x$ sets 6 to zero. The command $z$
requires a positive old 5 to give a positive new 6, so old 9 is zero,
forcing both new 9 and 10 to zero. On the remaining commands 6 stays
unchanged, and a zero at both 9 and 10 persists while $D$ is zero.

Consequently the next $X$ makes 1 equal to one, clears 5 and 7, and
leaves **only 1 and 6 positive**. Entry 6 must already equal $K$, since
the maximum cannot fall below $K$. This includes $K=1$.

Apply the maximum observation to four sets during $A$. The last column
gives the only command that can raise the indicated maximum, since exits
to $D$ see zeros.

| Set | Required maximum at end of $A$ | Command |
|:---|---:|:---:|
| 5, 6, 7, 9 | $K$ | Z |
| 5, 6, 7 | $K$ | X |
| 5, 6 | $K$ | Y |
| 6 | $K$ | z |

Each maximum started at zero. This charges **$4K$ commands in $A$**.
Over the remaining sequence, including the activating $X$, the maximum
on $D$ has to rise from zero to $K$ using $X$. Entry 10 has to rise
from zero to $K$ using $z$. Charge **another $2K$** to these two letters.

### Second cut, the first full entry outside four chambers

Let $B$ start with the activating $X$ and end at the first subsequent
update with an entry equal to $K$ in

$$
E=\{0,3,5,7,8,9,10,11\}.
$$

Let $C$ be the rest. Immediately after activation every entry in $E$
is zero. Only $Z$ can increase its maximum. Thus $B(Z)\ge K$ and the
last update of $B$ is $Z$.

There is no $z$ in $B$. Indeed $z$ sends every chamber except 2 into
$E$. No other chamber can ever be sent to 2. If $z$ were applied
before this maximum reached $K$, the maximum outside 2 would henceforth
stay below $K$. In particular 10 stays zero through $B$, so the final
$Z$ in $B$ makes **both 9 and 10 zero**.

The maximum on $\{3,4\}$ starts at zero and can rise only on $y$.
After $B$, entry 3 can rise only on $Z$. Hence

$$
B(y)+C(Z)\ge K.
$$

Write $p=B(x)$ and $q=C(x)+C(y)+C(Y)$. At the end of $B$ the maximum
on $\{8,11\}$ is at most $p$, since only $x$ can raise it. In $C$,
the maximum on $\{9,10\}$ must rise from zero to $K$ and can rise only
on $x,y,Y$, so $q\ge K$. Also, entry 8 can rise only on $x,Y$ and 11
only on $y$. Their sum must reach $2K$ and each of these commands can
increase it by at most one. Therefore

$$
q\ge 2K-2p,\qquad 2(p+q)\ge 3K.
$$

The charges use disjoint positions. They give

$$
4K+2K+B(Z)+B(y)+C(Z)+p+q \ \ge\ 9K+\lceil K/2\rceil .
$$

This proves the claimed optimum for every omission budget.

## Checks and limits

Run `python -B -m unittest lab.test_beacon_rate`. The checker reconstructs the
six maps from the [plate geometry](tilt_solid.md), checks the command
restrictions and the two implications on every relevant support, and
verifies the script by both forward and backward tests. It counts the
shortest scripts for the first four budgets by breadth-first search on
capped vectors, merging only identical vectors reached at the same
minimum length.

The general [Lean lemmas](../../proofs/BlindTilt.lean) prove deletion
recurrences and bounds for arbitrary command maps. The [board proof](../../proofs/BeaconRate.lean) verifies both cuts, a shortest script and the exact budget equivalence for all omission counts. Its final two theorems check the chamber indices, the beacon and all six commands against voxel adjacency. The counts of shortest programs above
are independent finite calculations in Python. The [physical
assumptions](tilt_beacon.md#four-plates-with-vertical-support) remain
unchanged. The model omits a whole command and allows no partial
movement, command substitution or feedback.
