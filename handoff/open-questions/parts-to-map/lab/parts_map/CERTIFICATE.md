# Certificates for the box engine

`boxes.cpp` decides whether loose parts made of axis-parallel boxes can slide from the start to the goal. With
`--certificate FILE` it also writes a proof of its answer as plain text. This page defines the format and the rules
for checking it. The checker never needs to know how the answer was found. It reads only the certificate and the boxes.

All numbers are integers. Tokens are separated by spaces or line ends. Line ends have no meaning. A word that starts
with `#` opens a comment that runs to the end of the line.

## The puzzle inside the certificate

```
boxes-certificate 1
free 3  0 1 2              number of axes along which parts may slide, then these axes (0 = x, 1 = y, 2 = z)
parts N                    part 0 is held still, parts 1 to N-1 are loose
part Tray 2                name without spaces and number of boxes, once for every part
  0 0 0 10 10 1            x0 y0 z0 x1 y1 z1 with x0 < x1, y0 < y1, z0 < z1
  0 0 1 1 10 5
...
start                      one line for every loose part, in order: its shift
  0 0 0
...
goal out 1  3              number of parts that must come out, then their numbers
goal in 1                  or: number of windows, then for every window the part, the axis, and the smallest and
  2 0 40 60                largest allowed shift. The words -inf and inf mean no limit
answer impossible          or: answer possible
```

A position gives every part a shift `t`. Part 0 always has shift 0. Along an axis that is not free all shifts are 0.
A position is **legal** when no two boxes of different parts share an interior point. Faces may touch. For boxes `a` of
part `i` and `b` of part `j` this says that at least one of six sides holds:

| Side | Along axis k | As one inequality |
|---|---|---|
| `2k` | `b` lies after `a` | `t_i[k] - t_j[k] <= b.lo[k] - a.hi[k]` |
| `2k+1` | `b` lies before `a` | `t_j[k] - t_i[k] <= a.lo[k] - b.hi[k]` |

Every inequality in a certificate has the form `k i j c`, which means `t_j[k] - t_i[k] <= c`. So side `2k` is
`k j i (b.lo[k] - a.hi[k])` and side `2k+1` is `k i j (a.lo[k] - b.hi[k])`.

The parts may be a selection of the parts of the real puzzle. Leaving loose parts out only makes moving easier, so an
impossible selection proves that the whole puzzle is impossible. An answer `possible` always lists all parts.

The boxes may be scaled and shrunk copies of the real ones. Then a comment near the top says so, and
[the last section](#gaps-and-scales) explains what to compare.

## Answer possible

```
path M                     number of positions after the start
  x y z  x y z  ...        shifts of parts 1 to N-1, M times
end in                     the last position lies in all goal windows
end out                    or: one direction for every loose part follows, each with three numbers
  0 0 1  0 0 0 ...
```

Between two listed positions all parts move along straight lines at constant speed. **Rules.**

1. The start is legal.
2. For every step and every two boxes of different parts there is one side that holds at both ends of the step. A side
   that holds at both ends holds all the way, because it is one linear inequality.
3. `end in`: the last position satisfies every window.
4. `end out`: from the last position `p` the parts go on forever along the directions `v`. For every two boxes of different
   parts there is one side that holds at `p` and that never gets worse along `v`. For side `2k` this is
   `v_i[k] <= v_j[k]` and for side `2k+1` it is `v_j[k] <= v_i[k]`. And for every goal part `g` and every other part
   `j`, part 0 included, `v_g` differs from `v_j`. So `g` gets as far from each other part as you like.

## Answer impossible

The proof is a finite list of **rooms**. A room is given by a list of inequalities and means the set of all positions
that satisfy them. Rooms may contain illegal positions, this does no harm. For every room there is a **tree** that shows
that a legal motion inside the room can only leave it into another room of the list.

```
rooms R
room C                     number of inequalities of this room, then the inequalities, each as k i j c
  0 0 1 5
  ...
bounded g j  ...           only for goal out, see rule 3
tree                       then the tree in the order node, first child, second child, ...
  ...
room C
...
```

Inequalities are numbered inside a tree. Numbers 0 to C-1 are the inequalities of the room. Going down from the root
of the tree adds inequalities, which get the next free numbers in the order of their appearance on the way from the root.
The added ones are called **path inequalities**.

| Node | Children | Meaning |
|---|---|---|
| `B i a j b` | one for every side on a free axis, in the order of the side numbers | Box `a` of part `i` and box `b` of part `j` are apart. Each child adds the inequality of its side. Allowed only if `i` and `j` differ and the two boxes overlap along every axis that is not free |
| `C k i j v` | two | Either `t_j[k] - t_i[k] <= v` or `t_j[k] - t_i[k] >= v`. The first child adds `k i j v`, the second adds `k j i -v` |
| `D m n1 ... nm` | one | Consequence. The inequalities with these numbers are **path** inequalities of one axis `k` and form a chain. The second part of each is the first part of the next. The child adds `k i j c`, where `i` is the first part of the first, `j` the second part of the last, and `c` the sum of the bounds |
| `N m n1 ... nm` | none | Contradiction. The inequalities with these numbers belong to one axis, close up to a cycle, and their bounds add up to less than zero. Room and path inequalities may both be used. The cycle means that the second part of each is the first part of the next, and the second part of the last is the first part of the first |
| `R r` | none | Covered by room `r`. Every inequality `k i j c` of room `r` must appear among the **path** inequalities with the same `k i j` and a bound of at most `c`. The inequalities of the present room do not count here |

**Rules.**

1. The start satisfies all inequalities of room 0.
2. Every room has a tree that follows the table.
3. No room contains a goal. For `goal in` the word `goal` and a node `N m n1 ... nm` stand before `tree`. There
   numbers from C upwards are the inequalities of the windows in the order of the windows, for each window first
   `k 0 p hi` and then `k p 0 -lo`. A missing limit still takes its number but may not be used. For `goal out` the room has one
   line `bounded g j` where `g` is a goal part and `j` another part. Then there follow two lists for each free axis, each as
   `m n1 ... nm`. The first is a chain of room inequalities of this axis from `g` to `j`, the second a chain from
   `j` to `g`. So in this room `g` never gets farther from `j` than a fixed distance.

**Why this proves it.** Take a legal motion that starts in room 0. Suppose that it leaves the union of the rooms. The union is
a closed set, so there is a last time `s` up to which the motion stays in it. The position at time `s` still lies in the union, say
in room `q`, and there are times after `s`, as close to `s` as you like, with positions outside the union. Each of these
positions is legal. So it passes the tree of room `q` from the root down to some leaf and satisfies all inequalities on
the way. There are finitely many leaves, so one leaf serves for a sequence of times that tends to `s`. By continuity
the position at time `s` satisfies the path inequalities of this leaf too, and it satisfies those of room `q`. So
the leaf is not a contradiction. Then it is `R r`, and the positions in the sequence satisfy the inequalities of room `r`.
So they lie in the union, against the choice of the sequence. Hence the motion stays in the rooms forever, and by rule 3
none of them contains a goal.

Nothing here needs the rooms to be legal, maximal, different or all reachable. A checker needs integer addition and comparison.

## Gaps and scales

To ask the same question for parts whose faces all lie `e` further inside, every box `[lo, hi]` becomes
`[lo + e, hi - e]` in every direction. A negative `e` lets the parts grow. If `e` is a fraction, everything is multiplied by a number `S` first. Such a certificate
begins with the comment `# scale S shrink E`, and every box is `[S lo + E, S hi - E]` for a box `[lo, hi]` inside the real part.

* For `impossible` and `E >= 0` it is enough that every listed box comes from a box inside the real part. Then the listed solids are
  contained in the shrunk parts, and fewer solids only make moving easier.
* For `impossible` and `E < 0` the same holds, because the grown part contains the grown box.
* For `possible` the listed boxes must come from all maximal boxes of the real part if `E > 0`, and from any boxes
  that fill the real part if `E <= 0`.
