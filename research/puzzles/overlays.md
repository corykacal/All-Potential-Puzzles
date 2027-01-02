# Counterweight · one clip changes the Ring Census puzzle

Two boards have the same count of every anonymous walk, the same two-move escape and the same **28-crossing** minimum for covering every row. Move three holes on the port sheet. The same clip game goes from **16 to 64 crossings**, with a unique shortest route on each board. A one-notch reduction in the clip's range makes only the 64-crossing game impossible.

The design uses [Ring Census](rings.md) and the [Channel construction](../universal/realization.md). The mathematics concerns completed row crossings. The game uses a player-enforced rule, with no change to the ball, covers or decks. The proposed overlay has not been playtested or physically measured.

## Play with the six-station sheets

Use a paper clip along the edge of the row legend. Write 0 through 5 in a line and place the clip at 0. Each core station has a letter A through F. The Hub is separate.

1. Take the gate from Start to Hub. Choose an excursion.
2. **Earn.** Take the spoke to A, go first to B, continue around that ring in the same direction until first returning to A, then take the spoke back to Hub. Advance the clip once per ring crossing.
3. **Spend.** Instead take the spoke to F, go first to E, continue in that direction until first returning to F, then go back to Hub. Move the clip back once per ring crossing.
4. Stay on the scale throughout. Between excursions you may choose either one again. After at least one excursion, finish by crossing from Hub to Goal with the clip at zero.

Count every completed row crossing, including both spokes of each excursion. Quiet motions in a station and same-port retreats score zero. An illegal excursion fails the attempt. Use a separate reset.

With two triangles, earn once and spend once for **12 crossings**. With one six-cycle neither excursion can go first. Add a sixth credit and the single ring takes **18**. Here a lap must return to its own starting letter, even if it passes the other marked station first.

## A pair with equal coverage cost

Use the same rules with n numbered core stations. A and the last core station are the anchors. Begin each lap toward the immediately adjacent letter inside the alphabet. Use a scale 0 through n−1.

The ten-core pair uses [the existing ordered ring constructor](../../maker/rings.js) with lengths [5,5] and [3,7]. These are inputs to the constructor. They need not appear as menu presets. Both have 13 upper stations and 22 rows. Number the rows from one, counting gate and exit first, then the ten spokes.

| Row | Two fives | Three and seven | Port moved |
|---:|---|---|---|
| 15 | C–D | A–C | D to A |
| 17 | A–E | E–F | A to F |
| 22 | F–J | D–J | F to D |

Every other row keeps both ports. Orient the reader notches left as in Ring Census. The scoring direction below is independent of those notches.

| Sheet | Credit after each excursion on the shortest route | Paid crossings |
|---|---|---:|
| 5 + 5 | 0 → 5 → 0 | 16 |
| 3 + 7 | 0 → 3 → 6 → 9 → 2 → 5 → 8 → 1 → 4 → 7 → 0 | 64 |

The second itinerary uses seven earning laps and three spending laps. It crosses 42 ring rows, 20 spokes, the gate and the exit. Set the maximum to 8 to prevent every solution on this sheet.

## Why the overlay works at any scale

Suppose the anchors lie in distinct rings of lengths p and q, in that order. Write n = p+q and g = gcd(p,q). A legal excursion changes the balance by +p or −q. Its sign is constant during the lap, so checking the balances at its endpoints suffices. The two changes agree modulo n.

**Minimum capacity.** After j excursions the balance must be jp modulo n. The first positive return takes at least n/g excursions. Before that return the balances represent every multiple of g from 0 to n−g. Any nonnegative scale that permits success must reach at least n−g.

**Uniqueness.** At any capacity from n−g through n−1, each of these residues has just one legal representative. Use that representative after every excursion. Its difference from its predecessor is +p or −q, so this is a legal route. The first return is forced. Every longer success repeats this block.

**Cost.** A balanced nonempty sequence has q/g earning laps and p/g spending laps, or the same positive multiple of both. Thus at every feasible capacity the minimum number of crossings is

    2 + 2(pq + n)/g.

The uniqueness claim counts directed row sequences. The player can still take arbitrarily many quiet motions. The forced order is a reason to test the game for tedium as well as challenge. Long play alone says little about [human difficulty](../background/human.md).

The forced sequence is a classical [lower Christoffel word](https://www.numdam.org/item/ITA_2006__40_1_15_0.pdf#page=2). Draw earn as a horizontal step and spend as a vertical step. After x earns the forced path always spends up to y = floor(px/q) before advancing again. It follows the lower lattice boundary of the segment ending at (q/g,p/g). The puzzle construction uses this arithmetic to compare two interchangeable mechanisms.

### The gap grows quadratically

For odd m ≥ 5 take n = 2m. Compare [m,m] with [m−2,m+2]. The second pair is coprime because both lengths are odd and their difference is four. Both sheets have two odd cycles, so the [coverage theorem](rings.md) gives 5m+3 crossings on each. The anonymous record counts agree at every length. Yet the clip costs are

    equal rings        2m + 6
    unequal rings      2m² + 4m − 6.

There are still only three changes to the ordered ring rows, at ring ordinals m−2, m and 2m. Each moves one hole. **Three changed rows are minimal** if the number of cycles stays fixed and their lengths change. One changed row cannot preserve degrees. With two changed rows, the four removed incidences must be paired anew. Shared endpoints give no new simple graph. Cutting two different cycles and reconnecting across them merges them. Cutting one cycle either splits it or leaves one cycle of the same size. Neither operation gives the desired change. This argument keeps the spokes fixed.

The [current constructor](../../maker/rings.js) limits the number of core stations to 11. The ten-core comparison fits that bound. Larger examples here describe the mathematical family.

### A controlled number of alternatives

Use the direct lap rules. Normalize balances by g, put P = p/g, Q = q/g and N = P+Q. Extend the normalized scale from N−1 to N−1+k for 1 ≤ k ≤ min(P,Q). Then the number of shortest schedules is **2^(k−1)**.

Each residue occurs exactly once in a shortest period, with the start and end identified. Residues 0 through k−1 have two possible levels. Zero is fixed at the endpoints. For any other doubled residue r, the preceding and following residues are r+Q and r+P. Both are single levels because k ≤ min(P,Q). Either r or N+r can join them, using opposite orders of the two lap types. The choices are independent because doubled residues are never consecutive. For [3,7], scales ending at 9, 10, 11 and 12 give 1, 1, 2 and 4 shortest schedules, all still costing 64.

## How little must the scorer see?

A player reading the legend can enforce the direct rules. Consider a stricter experiment. A scorer sees the anonymous labels gate, spoke, ring and exit, plus the output of a fixed reader on each completed crossing. It sees no station names. The scorer knows m and the scale, but has the **same program on both sheets**. Can it accept exactly the intended successful directed walks?

For the matched odd-m pair, at capacity n−1, **one extra bit per crossing suffices and zero does not**. With zero bits any filter and score based solely on the anonymous word has the same successful counts and minimum on both sheets by [Ring Census](rings.md). This remains true with unlimited memory of those labels. The upper bound below uses a static binary function of a directed crossing. This measures report width. It does not bound the reader's physical complexity or the scorer's memory.

### A fixed binary reader

Number core columns 1 through n. On a spoke report 1 exactly for the two anchor spokes. On a ring crossing from column u to v do the following.

1. Set the bit to 1 if v = u+1 or v < u−1, otherwise 0. This distinguishes the increasing cyclic direction from its reverse, including the closing edge.
2. Complement the bit when the departure column is one of the last three core columns.

Gate and exit require no bit. Each ring station has one outgoing ring move of each bit value. The rule uses the endpoint coordinates in the common frame, so it survives the sheet exchange. A referee can evaluate it from the row legend. The ordinary reader notches alone do not implement it.

Require a gate, at least one excursion and then exit. Every excursion must begin and end with a spoke reporting 1. Only ring crossings may occur between them. Accept the following bit strings and apply the same running balance rule. The exponent denotes repetition.

| Excursion | Ring bits | Allowed ring lengths d | Balance change |
|---|---|---|---:|
| Earn | 1^d | m−2 or m | +d |
| Spend | 111 followed by d−3 zeros | m or m+2 | −d |

The two anchors are on separate rings. Each return via a reporting spoke therefore comes back to the same anchor. Reversals inside a candidate string are allowed by the graph. The verifier must rule out misleading reversals by its own tests.

**Left ring.** No bit is complemented. Earn advances by d in the increasing direction and returns only at the true length. A spend attempt advances three times then retreats d−3 times, giving net displacement 6−d. Its absolute value is positive and strictly less than m−2 for the allowed odd d. It cannot return.

**Right ring.** Every proposed length is odd. An odd closed walk on an odd cycle of length q takes at least q edges, since its signed displacement is an odd multiple of q. At equality it goes entirely around in one direction. Increasing from the last column starts with bit 0. Decreasing gives exactly three ones followed by zeros. Thus only the intended spend is possible at length q. The sole longer candidate is a spend of m+2 on the equal sheet. It can never be paid. At capacity 2m−1, the first earn reaches m, the next earn would overflow, and spending m is the only affordable return. This repeats from zero.

Consequently the binary reader accepts precisely the legal completed plays on both sheets. The proof uses the capacity bound. It does not extend to the wider scale without another check.

### Why use three exceptions?

Try complementing just the last j columns and changing the spend string to j ones followed by zeros. The following failures show minimality **within this particular family of readers**.

| j | Shortest cost / count on 5+5 | Shortest cost / count on 3+7 | Failure |
|---:|---:|---:|---|
| 0 | 16 / 4 | 64 / 1 | Either anchor may play either role on the equal sheet. |
| 1 | 16 / 1 | 38 / 3 | A false five-step spend on the triangle has displacement −3. |
| 2 | 16 / 1 | 64 / 8 | A false seven-step spend on the triangle has displacement −3. Each of the three spends now has two physical witnesses. |
| 3 | 16 / 1 | 64 / 1 | Both intended route sets survive. |

This illustrates a useful test of an observer. The j = 2 verifier passes both shortest-price tests while admitting seven extra shortest cheats. For general m the same false returns have displacement −(m−2) at lengths m and m+2 respectively.

## Reproduction and limits

An in-memory check built both adjacency lists at every odd m from 5 to 101, giving 98 boards. From each anchor, follow each allowed bit string by taking the unique outgoing edge carrying its next bit. Retain an excursion exactly when the final spoke reports 1. Keep parallel choices distinct. Use the balances from zero to the capacity as vertices and add each affordable excursion at price d+2. Redirect every arrival at zero to a separate final vertex to require a positive return. Find the minimum and sum predecessor counts at equal cost. Add two for gate and exit.

Every board matched the price and uniqueness formulas at its minimum capacity and at n−1. Every test one notch below minimum failed. The four ten-core reader comparisons above used the same procedure. A separate balance search using the direct lap rules checked the extra-scale counts for the unequal pairs at every odd m from 5 through 31 and every stated k.

For a physical trial, keep the two anchors, scale and instructions fixed. Exchange only the port sheet. Compare the directed row log against both scoring rules, deliberately testing the false spends above. A scorer that can see a port name or hear a different travel time has an additional observation. Compare [the one-return-light experiment](../observation/ring_observer.md), which identifies hidden partitions under different probe rules. Neither analysis certifies material tolerances, secrecy of a printed assembly, player enjoyment or historical novelty.
