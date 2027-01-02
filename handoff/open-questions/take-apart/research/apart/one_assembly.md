# When do the parts fit together in only one way?

Parts are finite sets of unit cubes, connected through faces. They come apart by sliding. Before a
part is put in place it may be given any of the 24 turns of the cube. An assembly of a target shape
puts every part somewhere so that no two share a cube and together they fill the target exactly.
Equal copies may trade places without making another assembly.

Status words: *written* means a complete proof on this page, *Lean* means that the named theorem in
`proofs/OneAssembly.lean` is checked, *computed* means checked by `lab/apart/one_assembly.py` on
small cases, *idea* means no proof.

## 0. The tool: what may be changed without changing any motion

Cut every cube of the puzzle into m by m by m small cubes, where m = 3L+2. Call the values
L+1, ..., 2L the middle values. There are L of them, and turning a cube over maps them to
themselves. A small cube is *middle* if at least one of its three places inside its big cube is a
middle value.

**Solid lemma (written).** Let two big cubes lie anywhere on the small grid, turned or not. If they
overlap, they share a small cube that is middle in neither of them.

Proof. The three axes are independent. On one axis the cubes are [0,m) and [t,t+m) with 0 <= t < m,
after exchanging them if needed. We need y in [t,m) such that neither y nor y-t is a middle value.
Let o = m-t be the length of the overlap. If y = m-1 fails then o-1 is a middle value, so
L+2 <= o <= 2L+1. Then t = m-o lies between L+1 and 2L. Take y = 2L+1. It is not a middle value, it
is in [t,m), and y-t lies between 1 and L, so it is not a middle value either. End of proof.

So middle small cubes can be removed from a part at will. Two carved parts collide in exactly the
same placements as the two full parts.

## 1. Every take-apart puzzle has a twin with one assembly

**Theorem 1 (written).** Take parts P_1, ..., P_n with no cube in common. Let 2^b >= n, L = 2b+5
and m = 3L+2, so m is about 6 log2 n. Choose for every part one of its cubes and one face of that
cube. Carve into this face a groove of depth one that lies in the middle of the face. Call the
carved parts Q_i and their union T'. Then:

1. Any placement of Q_i and any placement of Q_j, with any turns, collide exactly when the same
   placements of the two full parts collide. So every step, every play, every order of taking
   off and every number of moves is the same as before.
2. T' has exactly one assembly. If placements g_1, ..., g_n of the parts fill T' without overlap,
   every g_i leaves every small cube where it was. Not even a turn of the whole is left.
3. Every Q_i is connected if P_i is.

If every part shows on the outside, the grooves can be put on the outside. Then T' is the old shape
with n engraved marks that can be seen, and nothing is hidden. If a part is hidden, its groove is a
small hollow inside T'. A solver who only looks at the outside does not see that it is in the wrong
place. Section 2 treats this case.

*The groove.* In the plane of the face, with the corner of the middle square as origin, it consists
of the spine (0,2), ..., (w,2) with w = 2b+2, the two squares (0,3), (0,4) at one end, and one tooth
for each of the b binary digits of the number of the part: at (2j+2, 3) if digit j is one, at
(2j+2, 1) if it is zero.

*Proof of 1.* The removed small cubes are middle, so the solid lemma applies to every pair of big
cubes.

*Proof of 2.* Write P_i also for the refined full part, and T for the refined full shape. Let g_i be
placements that fill T'.

(a) g_i P_i lies inside T. Otherwise a big cube of g_i P_i overlaps a big cube E outside T. By the
solid lemma they share a small cube that was not carved away from Q_i. So g_i Q_i leaves T, but T'
is inside T.

(b) The full parts g_i P_i do not overlap, by 1.

(c) So the groove of part i, after its placement, lies in T, and no placed part covers it. It lies in
T minus T', which is the union of the grooves at home.

(d) The spine has at least three cubes in a row. A straight run of at least three cubes in the union
of the grooves stays inside one groove. Indeed the run can only leave its big cube through the face
that carries the groove, and in that direction a groove is one cube deep, so the run would have
length two at most. So the spine of i lands in one groove, say of part k.

(e) Inside a groove two small cubes at distance w on a line are the two ends of the spine. From an
end, two more cubes at a right angle exist only at the origin end. So the origin goes to the
origin, the spine direction to the spine direction and the side direction to the side direction. A
turn that keeps two axes with their signs keeps the third. Seen from the marked faces the placement
is the identity. Every tooth of i now lands on a tooth of k at the same place and on the same side.
So all binary digits agree, i = k, and g_i is the identity. End of proof.

*Proof of 3.* A carved cube stays connected, and so does the pair of big cubes across a face, because
the carved cubes form one layer and touch no edge of the face.

**The right size of m.** Take n loose unit cubes as the puzzle. Two carved parts that are equal up to
a shift can trade places. So if equal copies are to be avoided, all n carved parts are different sets
inside an m-cube, and n <= 2^(m^3). So m >= (log2 n)^(1/3) is needed by every design that only carves.
The same growth is enough (written). Keep the spine groove without its teeth on a face. In place of the
teeth make single small holes inside the cube, at places with three even coordinates in a middle block of
side about m/3. No two holes touch, so the rest stays connected. There are at least (m/7)^3 places
when m is large. Give every part its own choice of half of these places. Then no choice contains
another one, and steps (a) to (e) work as before. The solid lemma holds because the holes are middle. Sealed holes cannot be seen.
With grooves of bounded depth on the faces the growth is the square root of log n, by the same count.

## 2. Hidden parts, bumps, and exactly what is lost

Now hollows do not count as an answer: the parts only have to fit inside the outline without overlap.
Carving alone cannot destroy an assembly in this sense, because every assembly of the full parts is
one of the carved parts. Bumps are needed, and a bump can block a slide.

Fix a finite set K of legal arrangements that must stay possible, the home arrangement among them.
For example K holds all stages of the plays one wants to keep, step by step on the small grid, where
a step shifts some parts along one axis. So the shift between two parts is a multiple of m on at
least two axes. Say that a pair (i,j) is *seen* in the relation r if in some arrangement of K part i
lies relative to part j as r says.

**Theorem 2 (written).** Let N be the number of faces of cubes of the parts at which the part ends.
With L = 4N and m = 12N+2 there are new parts Q_i, made from the full refined parts by bumps of one
small cube and grooves of depth one, such that:

1. Every arrangement in K stays legal.
2. Nothing new becomes legal: if placements of the Q_i do not overlap, the same placements of the
   full parts do not overlap.
3. Let O be the outline of the home arrangement: the full shape T and the bumps that stand out on its
   outside. The placements of all Q_i inside O without overlap are exactly the assemblies of T by the
   old parts for which
   * every part with a bump on the outside, now or at home, is at home, and
   * every two parts that touch in a face are in a relation that is seen in K.

Part 3 is sharp. Whatever small changes are made to the parts, an assembly in which every pair is in
a seen relation stays free of overlap as long as K stays legal. Overlap is a matter of pairs, and
each pair is in a position that K asks to be legal. So:

**What is lost, exactly.** A wrong assembly with all outside parts at home can be ruled out if two of its
parts touch in a face in a relation that never occurs in K. It cannot be ruled out, by parts of any
form, if all its pairs are in relations that occur in K. For marks that reach less than half a big cube
beyond the old parts, only pairs that touch matter, also along an edge or at a corner. The one
case left open is a wrong assembly in which the only unseen pairs touch along an edge or at a corner.

*The bumps.* Number the N faces. Face number l gets one bump, on the small cube in front of the face
at the two places L+1+l and L+1+N+l along the two axes of the face, in cyclic order of the axes. The
four ranges of numbers formed by the first places, the second places and their mirror images are
disjoint. They are all middle values. A part Q_j is the full part with its own bumps, minus every
small cube that a bump of another part hits in some arrangement of K.

*Proof of 1.* Full parts do not overlap in K, and a bump never hits a foreign full part because it was
carved away there. Could two bumps b of i and b' of j meet? On two axes the shift is a multiple of m.
On those axes b and b' have the same places inside their big cubes. Each bump has one end value, 0 or
m-1, on the axis across its face and a first and a second place on the other two axes. If both faces
have the same axis, one of the two good axes lies along the face, so b and b' share a first place or a
second place. Then the numbers of their faces agree and i = j. If the faces have different axes, then
neither of these can be a good axis, because an end value is not a middle value. Only one good axis
would be left, but there are two.

*Proof of 2.* The carved small cubes of j are middle. Indeed the bump moves with a shift that is a
multiple of m on two axes, and at least one of these lies along the face. The solid lemma applies.

*Proof of 3.* First, placements inside O are assemblies of T. As in step (a) above, full parts stay
inside T. They do not overlap by 2, and by volume they fill T. So their big cubes tile T. Each of them
sits on the big grid: among the big cubes that do not, take one whose lowest corner u has the least
sum of coordinates. Let e <= u be the lowest corner of the grid cube around u. The placed cube around e
has its lowest corner u' <= e. If u' is on the grid, then u' = e and the two placed cubes share u, so
they are one cube and u is on the grid. If not, the choice of u gives u' = e = u, again on the grid.

Now take an assembly w of T with parts on the big grid, and a bump b of part i, with number l. If b
lies outside T after the placement, it must be one of the outside bumps of O. The places of two
bumps determine their number, so this is the home place of b itself. The turn keeps the direction
across the face and the first axis with its sign, so it is the identity, and i is at home.
If b lies in the big cube of another part j, then it is not in Q_j, or there is an overlap. Suppose
b fell on a carved small cube. So there is a bump b' of a part k other than j and a relation r' in
K with r'(b') at the same place. Here r' shifts by a multiple of m on two axes. On these axes the
places inside the big cube agree. As in the proof of 1, the faces have the same axis, one good axis
lies along the face, and a first or a second place agrees. Mirror images and the other range are
excluded, so b' = b, k = i, and this axis keeps its sign and its role. The other good axis also keeps
its sign and its role, because its value agrees too: it is either the end value across the face or the
other middle value. So the turn of i against j keeps two axes with sign, hence all three. Both
relations are shifts that send b to the same place, so they are equal. The relation is seen.
Conversely, if the relation is seen then b falls on a carved cube. Two bumps never meet in an
assembly on the big grid by the argument for 1. End of proof.

**Consequences (written).**

* If every part shows on the outside, then K can be anything and the outline has exactly one assembly,
  because every part with an outside face is at home.
* If only the home arrangement has to stay, then every wrong assembly of a connected target is
  ruled out. So any way to cut a shape into parts can be made the only one if nobody asks how the
  parts get in.
* If a hidden part can be told by its place against the frame, it is fixed. This is the case when
  every moving part stays in its own layer and the frame has marks in every layer.
* Loss is real. Suppose a second assembly can be reached from home by sliding, with the outside parts
  at home, for example two different hidden blocks that pass each other in a hidden hollow. If all plays
  are kept, the second assembly is kept too.

**Growth of m with bumps.** Suppose a hidden unit cube slides along each of its six neighbours both
ways in both directions. A bump at place (u,v) then needs the whole lines u and v free on the
neighbour. So for the fit only the set of lines u and the set of lines v matter, for the bumps and
for the grooves, on each of the six faces. That is 24 sets of numbers below m. If n such cubes are
hidden in one shape and n > 2^(24m), two of them can trade places. So m >= (log2 n)/24 is needed:
with such slides the growth is at least log n, not a root of it. The numbering above uses m linear in
the number of faces. If on every face of a cube only a bounded number of other faces slide past, then
half-size sets of places in place of single places bring m down to a constant times log n (idea).

## 3. Exactly s assemblies, and r of them can be put together

**Theorem 3 (written).** For all whole numbers 0 <= r <= s with s >= 1 there is a set of parts whose
target is a full rectangular box, with exactly s assemblies up to turning the whole box, of which
exactly r can be put together by sliding the parts in from far away.

The parts are one big block B, one domino and s-1 single cubes. B is the box without a bent tunnel. The
tunnel goes straight down from the top through r+1 cubes, turns, and goes level through s-r more cubes,
and ends. A wall of one cube surrounds it on the other sides, and the level part has a roof. For r = 0
the tunnel is straight and level, closed on all sides, and nearer to one end of the box than to the other.

*Exactly s.* B reaches every face of the box, so it can lie in the box only by a turn that maps the
box to itself. Turn the whole back. Now the domino and the cubes fill the tunnel, which has s+1 cubes
in a chain. The domino covers two neighbours in the chain. There are s places for it and the cubes
fill the rest. Any turn of the box that maps B to itself maps the tunnel to itself and its open end
to its open end, or for r = 0 its near end to its near end. So it fixes each cube of the tunnel, and
the s assemblies are different.

*Exactly r.* If the domino stands upright in the shaft, first slide the cubes below it down and along
the tunnel, then the domino, then the cubes above it. This gives r assemblies. If the domino lies
level in the tunnel, then it can never leave. Parts only slide, so it stays level. At most one end of
it can be under the open shaft, and the other end has a roof above it. So against B it can only move
to and fro in the level part of the tunnel and its corner. For r = 0 the tunnel is closed. End of proof.

This is for single cubes that are equal copies. With the marks of Theorem 2 the single cubes can be
made different while the same s assemblies stay (idea).

## 4. Two simple tests for a generator

**Enough (written).** Carve a mark into every part that only removes middle small cubes. If no
placement other than staying at home sends a mark into the union of all marks, there is exactly one
assembly, and all motions are kept. The proof is steps (a) to (c) above. The program checks this in
a short time because only n marks and 24 turns have to be compared. Marks inside an L by L square need at
least 2^(L^2) >= n.

**Needed (written).** Suppose there is one assembly, where equal copies may trade places and turns of
the whole do not count. Take any group of parts and any motion that maps the region it fills to itself.
Move this group and leave the rest. The new picture must be the old one, perhaps after a turn of the
whole. The same holds if two separate groups fill regions of the same form and are exchanged. So a
generator can reject a cut as soon as some small group of unequal parts fills a symmetric region, such
as two different blocks that form a longer block in the middle of other parts.

## 5. Equal copies

**Theorem 4 (written).** All parts can be equal copies. For every k > max(a,c) the box a by c by k is
filled by ac straight bars of length k in exactly one way.

Proof. A bar does not fit across the two short directions. So it stands upright and, as it is as long
as the box is high, it fills one column. All columns are needed.

If copies are told apart by labels, no two parts may be equal, because they can trade places.
