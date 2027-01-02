# When turning parts need endless cuts

**Two equal caps of a ball turn by 1/n about axes that meet at the angle α. There is one critical size. Caps of angular radius at most ρ\*, where tan ρ\* = tan(α/2)/cos(π/n), need only 2n+2 pieces on the surface (when they overlap at all). Any larger caps need endless cuts, unless one explicit angle γ is a rational part of a half circle. For two threefold caps about perpendicular axes the critical cut lies at depth 1/√5 of the radius.**

**The edge turns of the Helicopter Cube need endless cuts as soon as the partial turns count as stops. This holds at every depth at which neighboring grips overlap. If the cuts pass closer to the center than about 0.686 of the radius, it holds even when every partial turn must be undone right after the neighbor has turned.**

**When the stops are finitely many, turning between them adds nothing. Every continuous play that ends at a stop can be replaced by turns from stop to stop, with no more turns and no more total angle.**

## Try it by hand

Take the point (4, −1, 0). The edge grip along (1, −1, 0) holds a point x when x₁ − x₂ is large. The edge grip along (0, −1, −1) holds it when −x₂ − x₃ is large. Call the grips A and B. Give A a half turn, turn B by the angle with cosine −1/3, give B a half turn, and turn A by the angle with cosine 1/3, each in the sense that the path below shows. The point travels

(4, −1, 0) → (1, −4, 0) → (−3, −2, −2) → (3, −2, −2) → (4, −1, 0).

It is back, and its surroundings have turned about it by an angle with cosine −8/9. That is no rational part of a circle. So a cut that touches the neighborhood of this point comes back at a new angle every time, without end.

## Words

* **Body.** The unit ball, or its surface, the sphere S. The center never moves.
* **Grip.** An axis a and a region D around it that is unchanged by every rotation about a. A *cap* is D = {x : x·a ≥ h} on S. Its *depth* is h and its angular radius is ρ with cos ρ = h. A flat cut at depth h through the ball gives a cap of depth h/t on the concentric sphere of radius t.
* **Turn.** The listed turn r of a grip, of finite order n ≥ 2, moves the points of D by r and leaves the others. A *partial turn* uses another angle.
* **Crossed, free.** A piece is crossed by a grip when the boundary ∂D passes through its inside. The grip is *free* when it crosses no piece.
* **Cut system.** A list W of turn sequences is demanded. A closed set K inside finitely many algebraic curves (surfaces in the ball) *opens* W if no region of the rest is ever crossed while a sequence of W is carried out. The turns are *finitely unbandaged* when such a K exists. They **jumble** when none exists.
* **Full demand.** W is all sequences of the listed turns. Then every K that contains the boundaries ∂D and satisfies r(K ∩ D) = K ∩ D for each grip opens W. This is what builders call a puzzle that looks the same after every turn.
* **Stop.** A position of a grip at which the grip itself or another grip that overlaps it can be used. The exact definition is in the section on continuous play.

The smallest cut set is forced. Follow a sequence of W up to the moment before grip i turns. Pull the circle ∂Dᵢ back along the motion. Every arc obtained in this way must lie in K, and the closure of all these arcs opens W. So the turns jumble exactly when the pulled-back arcs lie on infinitely many circles. Two consequences are used below.

**(1)** If all points outside a set of measure zero use only finitely many rotations h in all sequences, the circles h⁻¹∂Dᵢ are a finite cut system. The arrangements of the pieces are then finite in number too.

**(2)** If the arcs lie on infinitely many circles, no finite set of curves of any kind suffices, because a finite set of algebraic curves contains arcs of only finitely many circles.

## The spin criterion for endless cuts

**Theorem 1.** Let the grips be caps, and let w be a sequence of turns, partial or not, all of whose powers are demanded. Let c be a point that w brings back to itself. Suppose that before each step c is neither on the boundary nor on the axis of the grip that turns, and that the product g of the rotations c used turns about c by an irrational part of a circle. Then the turns jumble.

*Proof.* Let Δ be the largest open disc about c that no boundary enters, where the disc is moved along with c and at step t only the boundary of the turning grip counts. Such a disc exists because c misses these boundaries. Its edge touches at least one of them. At step t the moved disc is not concentric with the turning cap, so they touch in at most one point. Let q_t be the point of the edge of the original Δ that touches at step t. There are finitely many points q_t.

Carry out w again and again. A point x of the edge touches at step t of round k exactly when gᵏx = q_t. Choose q = q_t so that no q_{t'} = gᵉq has (e, t') before (0, t) in dictionary order. This is possible since the list is finite and g has infinite order on the edge. Put x_k = g⁻ᵏq for k ≥ 0. Until step t of round k, the point x_k has touched nothing, so a small neighborhood of it moved rigidly with Δ. At that step it is crossed. So K contains an arc through x_k of the circle g⁻ᵏC, where C is a fixed circle that touches Δ only at q. The points x_k are all different, and g⁻ᵏC touches Δ only at x_k. So these are infinitely many circles. ∎

## Two caps

Let the axes a₁, a₂ meet at α with 0 < α < 180°. The caps D₁, D₂ have radii at most 90°, and their turns r₁, r₂ have orders n₁, n₂ ≥ 2. Let the lens L = D₁ ∩ D₂ have an inside. The great circle through both axes cuts S into an upper and a lower half. For a point x let φᵢ(x) be its angle at aᵢ, measured from the direction of the other axis, positive in the upper half. Let ωᵢ be the largest φᵢ on L. The *spin center* c is the upper point with φ₁(c) = π/n₁ and φ₂(c) = π/n₂. Let γ be the third angle of the triangle a₁a₂c:

cos γ = −cos(π/n₁) cos(π/n₂) + sin(π/n₁) sin(π/n₂) cos α.

**Theorem 2.**

1. If c lies inside L and γ/π is irrational, the turns jumble.
2. If ω₁ ≤ π/n₁ or ω₂ ≤ π/n₂, they are finitely unbandaged.
3. Suppose neither axis point lies in the other cap, and ω₁ ≤ 2π/n₁ and ω₂ ≤ 2π/n₂. Then they jumble exactly when c lies inside L and γ/π is irrational. The two bounds on ωᵢ hold by themselves when both orders are at most 4.

*Proof of 1.* Choose signs so that r₁ and r₂ increase φ₁ and φ₂ by 2π/nᵢ. The turn r₁⁻¹ carries c to its mirror image c' in the lower half, and r₂ carries c' back to c. Both points lie inside L, and neither lies on an axis. The product r₂r₁⁻¹ is a product of the reflections in the sides a₁c and a₂c, so it turns by 2γ about c. Theorem 1 applies.

*Rotations return through the lens.* Follow a point under any sequence. Drop the steps that do not move it and join consecutive turns of the same grip. Each time the grip changes, the point lies in L. So every rotation used has the form r_iᵏ w r_jˡ, where w belongs to the set W of rotations made of pieces that start and end in L. By (1) it is enough that W is finite.

*Proof of 2.* Say ω₁ ≤ π/n₁. Then L and r₁ᵏL have no common inside for k ≢ 0. So the first grip brings no point of the inside of L back to L except by the identity. Outside a set of measure zero, W consists of the powers of r₂.

*Proof of 3.* First, ωᵢ ≤ 90°. Take x in L at distance s ≤ 90° from a₁ and suppose φ₁(x) > 90°. Then x·a₂ = cos α cos s + sin α sin s cos φ₁(x) < cos α cos s ≤ max(0, cos α). But x·a₂ ≥ h₂ ≥ 0 and h₂ > cos α since a₁ is outside D₂, a contradiction. In particular 2π/nᵢ ≥ 90° ≥ ωᵢ when nᵢ ≤ 4.

Leave out the measure zero set of points that ever meet a boundary, the great circle of the axes or an extreme angle. Suppose x and r₁ᵏx both lie in L with k ≢ 0. Both angles φ₁ lie strictly between −ω₁ and ω₁. Their difference is a multiple of 2π/n₁. It is less than 180° and less than 4π/n₁ in size, so it is ±2π/n₁. Since ω₁ ≤ 2π/n₁, one of the two points is in the lower half and the other in the upper half. The same holds for the second grip. So every step from L to L that does something is one of four: down by r₁⁻¹, up by r₁, down by r₂⁻¹, up by r₂.

Remove the steps that do nothing and join equal grips again. What is left uses the two grips in turn and goes down and up in turn. So the upper points it visits are y, gy, g²y, … for g = r₂r₁⁻¹ or its inverse, and g turns by 2γ about c. If γ/π is rational, g has finite order and W is finite.

Let c be not inside L. Then −c is not inside L either, because φ₁(−c) = π/n₁ − π has size at least 90°. The caps have h ≥ 0, so the cone over L is convex, and the line through c and −c misses its inside. So some plane through this line has L on one side. Every circle about c meets that side in a half circle. Let δ be the size of the turn g with 0 < δ ≤ π. If δ = π then g² = 1. If δ < π, the points y, gy, g²y, … move along a circle about c by steps of δ in one direction. They cannot jump over the open half circle on the other side. So at most 1 + π/δ of them lie in L. Hence W is finite. ∎

**Theorem 3, the count for shallow caps.** If ω₁ < π/n₁ and ω₂ < π/n₂, the smallest cut system has exactly n₁ + n₂ + 2 regions on the sphere: n₁ + n₂ − 1 lenses, two cores and the outside. If the turning of each piece is recorded, there are exactly n₁n₂(n₁+n₂−1)!/2 arrangements.

*Proof.* The copies r₁ᵏL are separate, and so are the copies r₂ᵏL. A copy other than L does not meet the other cap in an inside point. So the two boundaries and the edges of all copies are unchanged by both turns. They are all forced, being pulled-back boundaries. The gaps between the copies join each core into one region. Put N = n₁+n₂−1. The turns act on the N lenses as an n₁-cycle and an n₂-cycle with one common place. Their commutator is a cycle of three lenses. Its conjugates connect all N places, so they generate all even permutations. The rotation that takes a lens from one place to another depends only on the two places, because no r_iᵏ with k ≢ 0 brings L back to L. So an arrangement is given by the turns of the two cores and a permutation. The commutator subgroup leaves the cores unturned and maps onto the commutators of the group of permutations. These are all even permutations when that group is the full symmetric group. They are also all even permutations when it is the alternating group, because then both orders are odd and N ≥ 5. So every even permutation occurs with both cores unturned. The parity of a permutation is fixed by the core turns, because an n-cycle used n times is the identity. Hence each of the n₁n₂ pairs of core turns occurs with exactly N!/2 permutations. ∎

For two fivefold grips this is 25 · 9!/2, which agrees with the group C₅ × C₅ × A₉ that Hearn and others found for two flat discs with small overlap.

### Equal caps: the critical size

**Corollary 4.** Let both caps have radius ρ ≤ 90° and both turns order n ≥ 3. Put tan ρ\* = tan(α/2)/cos(π/n) and cos(γ/2) = sin(π/n) cos(α/2).

* If ρ ≤ ρ\*, they are finitely unbandaged. For α/2 < ρ < ρ\*, and with n ≥ 4 or α ≥ 70.53°, Theorem 3 gives 2n+2 regions and n²(2n−1)!/2 arrangements.
* If ρ > ρ\* and γ/π is irrational, they jumble.

*Proof.* By symmetry c is at the same distance ρ\* from both axes, as the right triangle from a₁ to the middle of a₁a₂ to c shows. So c is inside L exactly when ρ > ρ\*, and Theorem 2.1 gives the second part. Let ρ ≤ ρ\*. The distance along a great circle from a₁ to the point where it touches ∂D₂ has cosine cos α / cos ρ when α < 90°. It is at least ρ exactly when cos²ρ ≥ cos α. Then the widest point of L seen from a₁ is its corner, whose angle has cosine tan(α/2)/tan ρ. So ω ≤ π/n, and Theorem 2.2 applies. With t = tan²(α/2) the condition at ρ\* reads t ≥ −cos(2π/n). It holds for every α if n ≥ 4, and for n = 3 if t ≥ 1/2, which is α ≥ 70.53°. Smaller ρ only help. For n = 3 and smaller α note that tan ρ\* = 2 tan(α/2) < tan α. So neither axis point lies in the other cap, and Theorem 2.3 applies. ∎

At ρ = ρ\* neighboring lenses touch only at corners, so for those n and α the two counts hold there too.

The same numbers hold for a solid ball with flat cuts at depth h = cos ρ, because the inner spheres see shallower caps.

**Corollary 5, perpendicular axes.** If n₁ = 2 or n₂ = 2 or n₁ = n₂ = 4, the turns are finitely unbandaged at every depth. For every other pair they jumble as soon as both

h₁ < cot(π/n₂)/R and h₂ < cot(π/n₁)/R, where R² = 1 + cot²(π/n₁) + cot²(π/n₂).

For orders 3 and 4 and h₁, h₂ > 0 this condition is exact.

*Proof.* In the first cases the group of the turns is a dihedral group or the 24 rotations of a cube, and `discrete_turns` applies. In the others c is proportional to (cot(π/n₁), 1, cot(π/n₂)) when a₁ is the third and a₂ the first coordinate axis. So the condition says that c is inside L. It remains to see that γ/π is irrational, where cos γ = −cos(π/n₁) cos(π/n₂).

Let v be the 2-adic valuation with v(2) = 1, extended to all algebraic numbers. Up to a root of unity 2cos(π/n) is 1 + e^{2πi/n} = 1 − η, where η is a root of unity. Its order is 2n for odd n, n/2 for n ≡ 2 mod 4, and n when 4 divides n. The norm of 1 − η is a prime p if the order of η is a power of p, and 1 if the order is not a prime power. So for n ≥ 3 we get v(2cos(π/n)) = 2/n if n is a power of two, and 0 otherwise. If γ/π were rational, 2cos γ would be an algebraic integer, so v(2cos(π/n₁)) + v(2cos(π/n₂)) − 1 ≥ 0. Each term is at most 1/2, with equality only for n = 4. So n₁ = n₂ = 4. ∎

| Equal turns, perpendicular axes | Critical depth h\* = cos(π/n)/√(1+cos²(π/n)) | Regions for h\* ≤ h < 1/√2 |
| --- | --- | --- |
| 3 | 1/√5 ≈ 0.4472 | 8 |
| 4 | none | 10 while h ≥ 1/√3 |
| 5 | 0.6290 | 12 |
| 6 | 0.6547 | 14 |

This answers the test case in the list of open questions. The comparison with flat discs is instructive. In the plane the angles of the triangle add up to π, so γ is always rational and the spin at c never gives endless cuts. The critical radius there comes from longer words. On the sphere the surplus of the angle sum makes the very first meeting of neighboring lenses critical.

If some c_{ij} with angles iπ/n₁ and jπ/n₂ lies inside L and its third angle is irrational, the turns jumble by the same proof. For orders 3 and 6 the point with i = 1, j = 2 already does this at depth 1/√5.

An irrational listed turn is worse. If r₁ has infinite order and ∂D₂ enters the inside of D₁, the arcs r₁ᵏ(∂D₂ ∩ D₁) lie on infinitely many circles. So full demand always jumbles.

## Many shallow grips

**Theorem 6.** Take finitely many caps with listed turns of finite order. Suppose that for each grip i, all j, j' and all k, the turned lens r_iᵏ(Dᵢ ∩ Dⱼ) and the lens Dᵢ ∩ Dⱼ' are equal or have no common inside point. Then the boundaries of the caps and the edges of all turned lenses are a finite cut system.

*Proof.* Two closed sets that are closures of their insides and have no common inside point meet only in their edges. So a turned lens of grip j meets Dᵢ either in the lens Dᵢ ∩ Dⱼ or inside its edge. Hence the cuts in Dᵢ are ∂Dᵢ and the edges of the turned lenses of i, and the turn of i permutes them. ∎

No group is needed. The axes may be in general position, and the turns then generate an infinite group.

## The usual puzzles

**Theorem 7.** Let a finite group G of rotations contain all listed turns and permute the grips of a family of equal caps with h > 0. Then the boundaries of the caps alone are a cut system. Turning grip a by β makes the boundary of an overlapping grip b fall on a cut inside D_a exactly when the rotation by β about a carries b to an axis of the family.

*Proof.* The turn of a permutes the boundary circles, which gives the first claim. For the second, an arc on finitely many circles lies on one of them, and a circle determines its axis and depth when h > 0. ∎

| Puzzle | Axes of the grips | Listed turn | Order of the group |
| --- | --- | --- | --- |
| Rubik's Cube | 6 faces of the cube | 1/4 | 24 |
| Dino Cube, Skewb | 8 corners of the cube | 1/3 | 12 |
| Pyraminx | 4 corners of the tetrahedron | 1/3 | 12 |
| Megaminx | 12 faces of the dodecahedron | 1/5 | 60 |
| Helicopter Cube | 12 edges of the cube | 1/2 | 24 |

For further layers use one circle family for each depth. The Skewb has h = 0, where a and −a have the same circle, and the same count holds. In the first four rows the axes at a given angle from a are 1/n apart around it. So no angle except the listed ones frees another grip, and the listed turns are all the stops. The last row is different.

## The partial turns of the Helicopter Cube

The edge axis (1, 1, 0) has four neighbors at 60°: (1, 0, 1), (1, 0, −1), (0, 1, 1), (0, 1, −1). Remove from each its part along (1, 1, 0). The rests are (½, −½, ±1) and (−½, ½, ±1), of squared length 3/2, with products ±1/2 and −3/2. So their angles around the axis differ by turns with cosine 1/3, −1/3 or −1. The four axes at 120° give the same angles, and the two at 90° give only the half turn. By Theorem 7 the partial stops are exactly ±70.53°, ±109.47°, besides 0° and 180°.

**Theorem 8.**

1. The turn by the angle with cosine 1/3 about (1, 1, 0) has infinite order. So the group is infinite.
2. Under full demand with these partial turns, the twelve edge grips jumble at every depth h < √3/2, which is whenever neighbors overlap.
3. Demand only all sequences of triples "turn grip j by a partial stop, half-turn the neighbor that this frees, turn j back". With flat cuts at depth 0 < h < 4/√34 ≈ 0.686 the puzzle still jumbles.

*Proof.* (1) The turn is M/3 with the whole matrix M with rows (2, 1, 2), (1, 2, −2), (−2, 2, 1). Modulo 3 it is the product of the column (2, 1, 1) and the row (1, 2, 1), and the row times the column is 5 ≡ 2. So Mᵏ ≡ 2ᵏ⁻¹M, which is not zero modulo 3. The powers of M/3 therefore have denominators exactly 3ᵏ and are all different. Niven's theorem gives the same result.

(2) The neighbor's boundary enters the grip when its radius exceeds 30°. The turn has infinite order, so the last remark of the section on two caps applies.

(3) Take the loop at the top of this note, as two triples. The first is B partway, A by a half turn, B back. The second is A partway, B by a half turn, A back. For the point (4, −1, 0) the six values x·a before the six steps are 1, 5, 4, −1, 4, 5. All axes have length √2, and all points of the path have length √17. So the point is inside exactly the grips with values 5 and 4 when 1/√34 < h < 4/√34 on the unit sphere. Then it makes the four moves shown and returns. It is never on an axis or a boundary. The product of the rotations has trace −7/9, so its cosine is −8/9. This is not 0, ±1/2 or ±1, so the angle is irrational by Niven's theorem. Theorem 1 gives endless cuts on the unit sphere. For a smaller h use a concentric sphere of radius t ≤ 1 on which h/t lies in the range. ∎

So the half turns alone need only twelve cuts (Theorem 7), and it is the partial turns that force the endless ones. An infinite group does not settle the matter by itself, as Theorem 6 shows. The repetition or the returning point does.

## Continuous play between stops

Here the pieces are fixed and finitely many, glued or not. The grips are bounded by planes or by cones around their axes. We assume two things. Grips on the same axis have no common inside point, so each layer is its own grip. If two grips with different axes have a common inside point, the boundary of each enters the inside of the other, and we say that they *cross*. Each grip crosses at least one other. In the starting arrangement every grip is free.

A *continuous play* is a finite sequence of phases. In each phase some free grips, no two of which cross, turn continuously. For an arrangement in which grip j is free, the angle β is a **stop** of j if, after turning j by β, some grip i that crosses j has no piece of Dⱼ crossed by ∂Dᵢ. A *stop play* turns one free grip at a time from a stop to a stop. A *stop arrangement* is one reached from the start by a stop play.

**Theorem 9.**

1. Each free grip has finitely many stops, and 0 is one of them in a stop arrangement.
2. Every arrangement reached by continuous play is a stop arrangement in which some free grips, no two crossing, are turned to angles that are not stops.
3. A continuous play between two stop arrangements can be replaced by a stop play with no more turns and no more total angle.
4. If there are finitely many stop arrangements, the space of all reached arrangements is a finite cell complex. Its cells are products of intervals, one interval between neighboring stops for each grip that is underway. So the puzzle is the finite puzzle of its stops.

*Proof.* (1) Infinitely many stops of j would put rotated copies of an open part of some ∂Dᵢ into the finite union of the piece surfaces. The copies lie on different planes or cones, because aᵢ is not on the axis of j. A finite union of algebraic surface pieces has open parts on only finitely many of them. For the second claim call an arrangement *aligned* if 0 is a stop of each free grip. The start is aligned, since every grip is free and crosses another. Let j turn to a stop. Then j is aligned. A grip k that crosses j is aligned through j, because j has just turned and ∂Dⱼ crosses nothing. A grip that does not cross j has the same content as before.

(2) Keep the description "stop arrangement s, with the grips of a set J turned by angles that are not stops". It is right at the start with J empty. Let grip i turn next. If i is not in J and crosses some j in J, then ∂Dᵢ crosses no piece, in particular none in Dⱼ, so the angle of j is a stop, which is excluded. So i crosses no grip of J, its region shares no inside point with theirs, and the turns commute. The same pieces lie in Dᵢ as in s, and i is free in s as well. Add up the turns of i since s. If the sum is a stop, replace s by s with i turned by it, and take i out of J. If not, put i into J with this angle. A phase with several grips is handled one grip after another.

(3) At the end J is empty, because a grip of J is free and not aligned, and a stop arrangement is aligned. Each step of the stop play replaces one or more turns of the same grip by their sum. So neither the number of turns nor the total angle grows.

(4) From a reached arrangement we recover J as the set of free grips that are not aligned, and s by turning each of them back to its last stop. So the cells do not overlap. The finite complex maps onto the space one to one and continuously. It is compact, so this is a homeomorphism. ∎

This is the version with turns of `grid_motion`. To give any finite rule turning parts without side effects, check that the angles at which a neighbor comes free are the wanted ones and that the stop arrangements are finite in number. Theorems 2, 6 and 7 give such cases. For the families of Theorem 7, no partial stop exists when the neighbors at each angle from a grip sit around it at whole steps of its listed turn.

## Reproduce

```
python3 -B lab/turning_stops.py
python3 -B lab/test_turning_stops.py
```

The exact part works with rational numbers and √3. It counts the arrangements of Theorem 3 (540 for two threefold caps at depth 1/2) and follows orbits at depth 1/√5 and a little deeper. It also computes the partial stops and follows the loop of Theorem 8. The closure of the cuts is computed in floating point with tolerance 10⁻⁸ and is only a check. One test draws at least 200 pairs of caps with random axes, depths and orders 2 to 7 in the range of Theorem 2.3, and the closure ends exactly when the theorem says so. A limit on the number of circles stands for "endless" there. The proofs do not use these runs.

## What stays open

* Two caps with some order at least 5 that are wider than Theorem 2.3 allows, while no point c_{ij} with an irrational angle lies inside. The closure sometimes ends there and sometimes did not within 300 circles, for instance for orders 6 and 7 at α = 2.069 with depths 0.083 and 0.361.
* Three or more caps that overlap in common, outside Theorems 6 and 7.
* Whether endless cuts always come from a returning point as in Theorem 1.
* The Helicopter Cube with cuts between 0.686 and 0.866 of the radius when each partial turn must be undone. A random search through sequences of up to six triples at depth 0.7 found no loop.
* Theorem 8 is about a ball. The real Helicopter Cube has a different outline, and its depth has to be measured from its cuts.
* Nothing here concerns friction, play between parts or how pieces are held.

## Earlier work

[Hearn, Kretschmer, Rokicki, Streeter and Vergo](https://arxiv.org/abs/2302.12950) treat two discs in the plane. They define jumbling as here, show that orbits only grow with the radius, and find when some radius is infinite. They do not treat the sphere. [Radin and Sadun](https://arxiv.org/abs/math/9706203) describe the group of two axes, without cuts. An article on [puzzles that jumble](https://mail.twistypuzzles.com/articles/other-twistypuzzlesthatjumble) credits Okamoto and Cowan with the Helicopter Cube and Cowan with the word. It explains the turn by 70.5° and the endless cutting, without proofs. The argument for finite groups is `discrete_turns` in [Rotating, shifting and blocking puzzles](../background/rotations.md). The reflections behind the spin center, Niven's theorem and the norm of 1 − η are standard. In a short search we found no published theorem for caps on a ball.
