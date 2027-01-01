# Crescent · A checkpoint on three moving tracks

**Result.** In the ideal track model, release alone takes 57 level changes. Requiring a pin-facing crescent before release raises the minimum to **91**. The sighting is a rule the player checks. The light does not latch the mechanism.

## Which motion is counted

Each track starts at level 0, visits the six turning levels shown, then ends at 5. Expand each leg into unit steps. At a turn the pin can move along the entire constant-level arc between the two neighboring spoke headings. No level change is charged for that motion. A heading increases clockwise around the marked face. One tooth is 15°. Start the spoke numbering at zero.

| Track | Turning levels | Seven spoke headings in teeth | Aperture teeth on the marked face |
|---|---|---|---|
| A | 4 1 4 1 4 3 | 0 3 6 9 13 15 19 | 1 4 9 14 17 21 |
| B | 3 2 3 2 3 2 | 0 4 6 9 11 13 16 | 0 2 4 6 8 11 21 |
| C | 3 1 4 1 3 1 | 0 3 6 9 12 15 18 | 2 7 10 12 14 16 18 21 |

A state records the three zero-based indices in the expanded level lists. All three heights agree. An edge independently advances or retreats each index by one, with a common change in height. The vertex at a turn represents the full interval of local headings, including its endpoints. Every heading choice at a vertex can be reached from every other by turning those discs independently at the same level.

| Level | Individual index counts A/B/C | Equal-height triples | Reachable from start |
|---|---|---:|---:|
| 0 | 1 / 1 / 1 | 1 | 1 |
| 1 | 3 / 1 / 4 | 12 | 12 |
| 2 | 5 / 4 / 7 | 140 | 140 |
| 3 | 6 / 4 / 5 | 120 | 103 |
| 4 | 4 / 1 / 2 | 8 | 8 |
| 5 | 1 / 1 / 1 | 1 | 1 |
| Total | | 282 | 265 |

All 17 omitted triples are isolated. The undirected graph has 303 edges. Breadth-first distances from (0,0,0) and (19,11,19) give six shortest release walks. Splitting a walk at the required sighting gives 49 + 42 = 91 changes. There are 16 shortest prefixes and 32 shortest suffixes, hence 512 shortest walks via the sighting. Counts distinguish sequences of index triples and ignore continuous adjustments.

## The optical code

Read clockwise from the ray joining the axle center to the pin. The target set of illuminated rays is **D = {5,8,12,16,19}**, or 75°, 120°, 180°, 240° and 285°. The wide dark sector faces the pin. Use opaque material, backlighting and a square-on view. Check the sighting while all tracks still engage the pin.

Let M be the raw aperture set of a disc and h its local heading at the pin. Its displayed set is M − h modulo 24. The three masks shifted by (9,16,2) become D plus, respectively, {0}, {10,14} and {0,10,14}. Their intersection is D. Those extra holes are deliberate decoys. No two apertures on a single mask are adjacent.

There are two checks with different meanings.

- **Indexed.** All five specified rays must shine. The only possible integer headings are (9,16,2). The three strings below give the number of D rays each individual disc passes when shifted by h = 0 through 23. A wrong heading on any one disc passes at most two required rays.
- **Relative.** Count through-lights and ignore the pin direction. Set b = hB − hA and c = hC − hA modulo 24. The count is the size of the intersection of A, B − b and C − c. It depends only on (b,c). Unique relative phase does not imply a unique absolute pose.

```text
h    000000000011111111112222
     012345678901234567890123
A    022012200500221022012121
B    111202111211222050222112
C    205022221221121211221222
```

### All 576 relative phases

Each digit gives a count. Rows are b, columns are c. The single 5 occurs at (7,17). The histogram for counts 0 through 5 is 304, 211, 60, 0, 0, 1.

```text
b / c 000000000011111111112222
      012345678901234567890123
00    100101101020111102010110
01    010000100101010101001000
02    010201111110201002000020
03    110001100111020202011100
04    010110101110102002010111
05    110001100111020202011100
06    000000000000000000000000
07    221121211221222205022221
08    000000000000000000000000
09    110011000110011102020201
10    111010110101110102002010
11    110011000110011102020201
12    111111020100200002001020
13    010010000100001001010101
14    201011010010110102011110
15    020111010200101002010111
16    101010010000100001001010
17    010201111110201002000020
18    111020010100101002011111
19    010101010100100001000010
20    010100201111111102001010
21    111111020100200002001020
22    000100101010101001000010
23    020101110201110102001010
```

For each state, intersect its three heading intervals after subtracting 9, 16 and 2 respectively, allowing multiples of 24. A relative match needs some common shift. Endpoints are integers, so any nonempty intersection contains an integer. There are exactly two such triples.

| State | Allowed headings | Matching headings | Reachability |
|---|---|---|---|
| (11,9,3) | {9} × {16} × [0,3] | (9,16,2) | Level 3, reachable |
| (17,3,13) | [15,19] × [0,4] × [12,15] | (19,2,12) | Level 3, isolated |

An exact matching phase inside a radial leg would appear at both endpoint states. Neither of these two states is adjacent to the other. For the indexed target the second triple fails independently of reachability.

## Why the crescent replaced a regular pattern

Trial masks below use the same local numbering and checkpoint headings. Each row gives counts of relative phases with 0 through 5 lights. These are finite trials, with no global optimality claim.

| Target | A | B | C | Histogram |
|---|---|---|---|---|
| Five of six, D = {4,8,12,16,20} | 1 3 5 10 13 17 21 23 | 0 4 7 8 12 15 17 20 | 1 6 10 12 14 16 18 22 | 248 204 81 27 15 1 |
| Five of six, more decoys | 1 5 6 8 13 17 20 21 | 0 4 6 8 10 12 13 17 20 | 1 4 6 10 12 14 17 18 20 22 | 144 241 111 64 15 1 |
| Crescent | 1 4 9 14 17 21 | 0 2 4 6 8 11 21 | 2 7 10 12 14 16 18 21 | 304 211 60 0 0 1 |

Five of six regular lights leave at least four common rays if any one mask shifts by a nonzero multiple of four. There are 3 × 5 such relative phases. With a full six-light hexagon there are 6 × 6 relative phases containing those six lights, even before considering extra holes. Moving the two ends inward by a tooth removes that repeated pattern.

The search used a cyclic correlation screen. Keep masks containing a shifted copy of D, reject any with more than two expected rays in a wrong shift, and test the triple intersection at all relative phases. The objective follows the low off-peak correlation idea in [Chung, Salehi and Wei, *Optical Orthogonal Codes*](https://fanchung.ucsd.edu/mypaps/fanpap/97_opticalorthocodes.pdf). The present objective uses unequal mask weights and a three-way intersection with a deliberate common peak.

## Angular margins and fault tests

These calculations use ideal circular holes, discs parallel to the viewing plane, a rigid upright pin, straight normal rays and no stray light. The dimensions below specify the study. Recheck the inequalities if the realized dimensions change.

### Relative phase between teeth

For hole radius a = 1.05 mm on a circle of radius R = 13.6 mm, a normal ray through a hole can depart from its nominal direction by at most δ = asin(a/R) ≈ 4.428°. If the whole disc center can deviate from the axle by e, use asin((a+e)/R). When 2δ < 15°, each relative coordinate of a contributing hole triple has at most two consecutive possible integer values. All contributing triples therefore come from a single wraparound 2 × 2 block of the table. A triple of circular holes projects to a convex intersection and contributes at most one patch of light.

The 576 such blocks have sums 0 through 5 with frequencies 26, 88, 204, 188, 66, 4. All four sums of 5 contain the correct phase. Thus five normal patches require the correct phase to contribute, even between teeth. A partial crescent or a few slivers are insufficient evidence.

### Relating the observation to the track

For one idealized geometry use first radius 20 mm, radial pitch 7.2 mm, slot half-width w = 2.2 mm, and pin radius p = 1.8 mm. Consider only interior slabs before the release boundary. A slab extends half a pitch on either side of its nominal radius. Assume the discs' rim encloses each such circular slice, the viewing windows are separate, and only incident slot segments enter a slice. For round sweeps the clearance condition w + e < 3.6 mm excludes adjacent-level arcs. Separate same-level heading intervals are at least two teeth apart in these three tracks.

At local pin radius r ≥ 17.8 mm, the slot occupies at most its nominal heading interval extended by asin(w/r) on both sides. The pin itself occupies a continuous arc of half-angle 2 asin(p/(2r)) on that very circle. The intervals for distinct stations are disjoint. Consequently the center can depart from its assigned interval by at most the difference of those two angles. The difference is largest at r = 17.8 mm here, by differentiating with respect to 1/r. Allowing axle offset adds at most asin(e/(17.8−e)). Call the total β.

| Maximum e in mm | Optical δ | Mechanical β | δ + β | 2(δ + β) |
|---:|---:|---:|---:|---:|
| 0 | 4.428° | 1.304° | 5.732° | 11.464° |
| 0.20 | 5.274° | 1.955° | 7.229° | 14.458° |
| 0.35 | 5.909° | 2.453° | 8.362° | 16.724° |

Values are rounded upward. For **indexed** rays, δ < 7.5° makes each disc's matching integer unambiguous. If δ + β < 15°, the matching integer must be inside its station interval, since all endpoints are integers in teeth. For **relative** matching, possible shifted intervals must overlap pairwise within 2(δ + β). With a consistent lift of the circular phases, disjoint integer-ended intervals have a gap of at least 15°. The stronger 2(δ + β) < 15° test therefore suffices here. At e = 0.35 mm only the indexed test is certified by these bounds. No printer accuracy or resistance to prying is inferred.

### Adversarial checks

- **One hole added or blocked.** Across all 72 single-bit toggles and 576 relative phases at integer registration, the correct phase had 4, 5 or 6 lights in respectively 15, 54 or 3 trials. Every other phase had at most three. On the five specified rays, a threshold of four correct rays tolerates a single toggle under exact registration. This is a diagnostic. The intended undamaged goal remains five.
- **One disc reversed.** With only B flipped, a reachable state (15,7,7) with local headings (13,12,6) admits a rotated five-light pattern {1,4,8,12,15}. A count-only game then takes just 75 changes via that state. Flipping A and C together gives the mirrored failure. The indexed cue rejects both. Keep all marked faces aligned.
- **Physical limits.** A tilted sightline, flexible parts, a lifted pin, holes merged by printing, or a pin escaping past the outer rim can defeat the hypotheses. Test the fit and visibility on a prototype. The angular study bounds one observation. It does not certify every other physical motion.
