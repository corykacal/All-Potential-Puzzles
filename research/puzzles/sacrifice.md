# Last Light · how much visible progress must a solution give up?

Give each track a light that comes on when its follower enters the final climb. Any track played alone can finish without extinguishing its light. Put **n** tracks on one bar. The family below forces the player to light **all but one**, lose **every lit light**, then finish. No amount of extra travel avoids that loss.

The same two checkpoint marks can add **zero** or **exponentially many** steps depending on when the player clears their record. The small version uses two sliding buttons, a common ruler and two marks to collect.

This is a mathematical design with unbuilt hardware. It extends the [nested tracks](../travel/height_bounds.md) and the [visible setback measured in Ferry](../background/human.md). Synchronized climbing has established [finite graph precedents](https://www.cs.cmu.edu/puzzle/solution12.pdf), and [recursive mechanical puzzles](../background/precedents.md) have long forced reversals. The new work here is the construction and analysis below. Historical priority and perceived difficulty remain open.

## Play the two-track version

Draw the two paths side by side, using the same height scale. Each number is a height. Draw the first climb straight up, move one column right at each turn, then draw the next vertical run. Start both buttons at the bottom left of their own paths.

| Track | Heights at start, turns and finish | Light on |
|---|---|---|
| A | 0, 6, 3, 4, 3, 4, 1, 7 | Last column, height 2 or higher |
| B | 0, 5, 3, 4, 2, 7 | Last column, height 3 or higher |

1. Keep the buttons level with one another. Each beat moves **both** one level up or both one level down. A button can follow its own path forward or backward, independently of the other. It can slide freely along a horizontal turn. It cannot jump a gap or wait while the other changes height.
2. First try to reach height 7. A lit strip goes dark if its button returns to the last low turn. Try to keep a light on once it has lit.
3. For the second game, reach 7 having collected both a circle and a triangle. Collect a shape when both buttons sit at its matching marks. Record sightings with two counters. Keep them even after leaving the marks.

Number columns from 0 on each path. The **circle** marks A's entire turn from column 3 to 4 at height 3, and B's point in column 3 at height 3. The **triangle** marks A's entire turn from column 2 to 3 at height 4, and B's point in column 1 at height 4. Use the marked row and column together. An ordinary ruler and two loose tokens suffice for a cooperative paper trial. The [slot version](#a-flat-tabletop-mechanism) constrains the motion.

## The family

Take n ≥ 2. Height runs from 0 to H = 2n + 3. Write a = n + 1 and b = n + 2 for the two central levels. Expand runs into unit steps, numbering local vertices from 0. Horizontal turns represent a single vertex. A joint position consists of one local index per track, all at equal height.

For track i, numbered from 1 to n, use the following instructions.

1. Ascend from 0 to H − i, then descend to b.
2. Cross between b and a exactly qᵢ times, starting downward. Use q₁ = 5 and qᵢ = 3 for i > 1. This ends at a.
3. Continue down to i, then ascend to H. Light i exactly when the local index is **strictly past** that final trough.

There are 4n + 2 bends in total. The height also grows with n. The exponential claims below use track count or bend count as the size measure. Explicitly listing every unit vertex takes quadratic space.

## Why a large loss is unavoidable

First replace every central zigzag on the descent by a single downward crossing. This gives the [nested family with three runs per track](../travel/height_bounds.md#an-exact-family-with-nested-turns). The entire joint graph is a path. Indeed, between heights 1 and H − 1 the outer track makes three complete passes of the inner puzzle, forward, backward, forward. They meet only at their alternating endpoints. Trimming one level at each end of the inner tracks repeats the argument.

Map each zigzag back onto the single crossing by height. Every real beat maps to a legal edge of the path. The mapping preserves all lights because every inserted tooth lies before its track's final trough. A walk from start to exit must therefore visit the successive vertices of the path in order, with possible backtracking.

At the first outer peak H − 1, all inner tracks have reached their final climbs. At the following outer trough 1, every inner track is back on its initial climb. Track 1 is dark at both positions. Thus any successful walk drops from n − 1 lit to zero. This is sharp. Once all lights are on, the common height can climb straight to H. An optimal plain escape never needs to give up another light after that. In fact **n − 1 is the largest necessary loss possible** for this light rule on any solvable collection of n tracks ending in climbs.

In the notation of [human solving](../background/human.md#turn-the-observation-into-a-search-criterion), take h to be the number of dark lights. Then **R(k) = n − 1 for every extra budget k ≥ 0**.

There is also a cost for repeated losses. On the path, track i makes 3^(i−1) traversals of its portion between levels i − 1 and H − i + 1, alternately forward and backward. Every outer pass triples the inner traversals. Each forward traversal turns that light on once. Each backward one extinguishes it once. The inserted teeth can be crossed without further light changes, as proved below. The minimum total number of individual extinctions is therefore

    L = Σᵢ (3^(i−1) − 1)/2 = (3^n − 1 − 2n)/4.

Even a player allowed to choose a much longer route cannot reduce L. As a physical variation, issue a fixed stock of counters, surrendering one for every extinction. A budget of L suffices and L − 1 is impossible. A rule that locks any lit follower onto its last climb makes escape impossible for every n ≥ 2.

## Many choices inside a compulsory passage

The path before adding the teeth has 4·3^n − 1 edges. This follows from the recursion T = 2 + 3Tᵢₙₙₑᵣ with a three-edge interval at depth zero. It crosses the central band exactly 3^n times, once for each tuple of local runs chosen from first climb, middle descent and final climb. Each of these runs spans the band. No turn of the undecorated tracks occurs at a or b.

Consider one such crossing. Each track has a local path of length rᵢ inside that band, equal to qᵢ for a middle descent and 1 otherwise. All local paths run between the same two levels. Number each from its **lower** end even when the local track normally descends. Equal heights inside this block mean the local offsets have equal parity.

Only the all-lower endpoint can connect to the level below the band. Only the all-upper endpoint can connect to the level above. Every internal turn is trapped between a and b. Thus the decorated graph replaces this single edge by a block with exactly two connections to the rest of the path. Different blocks cannot exchange followers sideways.

The minimum transit time is max rᵢ. A longest path has to cover its full length. Every shorter path can fill the difference in pairs of steps out and back. This construction makes all offsets change together. Every light stays constant inside the block, including a light already on the final climb, since a > i. Joining these transits in path order proves attainability of both loss bounds.

Of the 3^n blocks, 2^n have no middle descent. The others each add two beats to the original edge and the 3^(n−1) blocks using track 1's middle descent add two more. Hence the exact ordinary minimum is

    T = 20·3^(n−1) − 2^(n+1) − 1.

In a five-beat block, each length-three follower needs one backward step relative to the crossing direction. It can place that step second, third or fourth. Length-one followers merely alternate. All other minimum block traversals are unique. For each of the n − 1 shorter tracks, there are 3^(n−2) blocks where it and track 1 both use the middle descent. Independence gives

    E = (n − 1)·3^(n−2)
    Number of shortest index walks = 3^E.

These are different routes of the individual buttons. They produce **one** shortest common up/down word. Observing the ruler alone hides all those choices.

As a separate count, a block contains 2·∏ᵢ((rᵢ+1)/2) equal-parity vertices and ∏ᵢ rᵢ undirected edges. Every vertex can reach the lower endpoint by walking each offset down and spending any surplus even steps bouncing at zero. Replace the two old vertices and one old edge per block and sum over run tuples. The connected graph has

    V = 2·3^n + 10·4^(n−1)
    Undirected edges = 3^(n+1) − 1 + 7·5^(n−1).

## Two marks that cost nothing separately

Use A and B for tracks 1 and 2. When both are on their middle zigzags, read their offsets from the lower ends. A runs from 0 to 5 and B from 0 to 3. Mark **circle at (2,0)** and **triangle at (3,3)**. In all other locations the marks are inactive. These are the same local marks in every block containing both zigzags.

Read a transit from bottom to top, reversing the account for a downward transit. In five beats A must advance throughout. Of the three shortest B walks, the one stepping back second sees the circle, the one stepping back fourth sees the triangle, and the middle one sees neither. Thus either sighting alone is free. To collect both in this crossing, the shortest possible lengths in the two orders are

    lower → circle → triangle → upper     2 + 3 + 2 = 7
    lower → triangle → circle → upper     3 + 3 + 3 = 9

Each segment costs at least the larger absolute displacement. Both coordinates have matching parity, so the shorter can bounce to attain that bound. A seven-beat transit has three choices for A between the marks and no other freedom in A or B. Any additional length-three follower has eight seven-step walks between its ends, by counting paths on 0–1–2–3. Length-one followers still alternate.

The same two marks give two distinct games.

- **Keep the counters until escape.** For n = 2 the only qualifying block must supply both sightings, so the minimum is 53. Leaving the block and returning cannot help, since either external connection returns to the same endpoint. For n ≥ 3 there are M = 3^(n−2) qualifying blocks, so two different blocks can supply the marks at no extra cost. The number of successful T-beat walks is 3^(E−M)·(3^M − 2·2^M + 1), by excluding choices missing either mark.
- **Clear the counters on leaving the band.** Whenever both followers enter their zigzags together, remember the entry side. Returning through that side is always allowed. Crossing to the opposite side requires both marks during this visit. Clear the record on departure. Each qualifying block now costs exactly two extra beats, giving **T + 2·3^(n−2)**. No other block needs a check. The marks and memory rule are constant in size as more tracks are added.

For the second rule the shortest count is 3^(E−D)·8^D, with D = 0 for n = 2 and D = (n−2)·3^(n−3) otherwise. D counts occurrences of a further length-three follower in a qualifying block. Each such follower gains eight choices in place of three. The A and B pair retains three choices. Neither rule changes the required light losses.

## Small checks and a solution card

An independent in-memory breadth-first search expanded the original height words, tried all simultaneous ±1 index changes and kept equal-height successors. It counted all shortest predecessors with integer arithmetic. The two additional searches carried either the persistent pair of bits or the entry side and the current pair of bits. No block decomposition was used for these searches.

| n | Vertices | Edges | Plain beats | Shortest plain walks | Keep marks | Clear marks | Minimum extinctions |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 58 | 61 | 51 | 3 | 53 | 53 | 1 |
| 3 | 214 | 255 | 163 | 729 | 163 | 169 | 5 |
| 4 | 802 | 1,117 | 507 | 7,625,597,484,987 | 507 | 525 | 18 |
| 5 | 3,046 | 5,103 | 1,555 | 3^108 | 1,555 | 1,609 | 58 |

For n = 2, 3, 4 a separate relaxation kept the best light count so far and minimized total extinctions. A loss cap of n − 2 failed in each case. At n = 3 the two marked games have 324 and 1,944 shortest walks respectively. The extra travel in the second game actually permits more shortest routes.

For the two-button puzzle each pair of signs below advances (+) or reverses (−) each **local index**, A first. Choose one middle row. The last line reads the first line's pairs in reverse order without changing their signs.

    Start to (13,9)    ++×5  -+×2  ++  -+×2  ++×4  +-×3  ++  +-  ++  +-×2  --
    Plain to (8,6)     --×3  -+  --
    Both to (8,6)      --  -+  --×2  +-  -+  --
    Finish at (21,15)  --  +-×2  ++  +-  ++  +-×3  ++×4  -+×2  ++  -+×2  ++×5

The marked route visits local indices (11,9) at beat 25 and (10,6) at beat 28. B's light first turns on at beat 11 and goes out at beat 22, before either sighting. A player can test that apparent setback directly.

## A flat tabletop mechanism

Use two fixed slotted panels and a transparent horizontal bar constrained by end guides to translate vertically. Two horizontal slots in the bar each carry one captive button passing through its panel. The buttons can move sideways independently at turns. The common bar sets their height. Close both ends of each panel path so play can be reversed for reset.

One provisional layout uses 12 mm column spacing, 10 mm level spacing and 10 mm margins. A and B then measure 92 × 90 and 68 × 90 mm. Sweep a 4 mm wide round-ended slot along each path. Give the bar one 4 mm wide horizontal slot spanning each panel's column centers. Try 3.2 mm round shanks with retaining heads on opposite sides of the sandwich. The shaped parts can lie flat with through cuts. A clear sheet or a removable overlay can carry the symbols and bright terminal strips. Neither lamps nor electronics are required.

In ideal alignment each button center is within 0.4 mm vertically of the bar line and within 2 mm of some panel centerline. At a midpoint between rows, 2.4 mm is less than half the 10 mm pitch, so each follower must be on a vertical run, unique by column spacing. Between consecutive midpoints it can switch columns only along the turn joining those columns. This is the [band argument](../background/embodiments.md#a-common-rule-and-a-tolerance-bound) applied to a fixed panel. Registered row readings and full-turn markings avoid awarding a sighting for merely moving sideways. Score sightings only at a settled row.

Before transferring the results to hardware, check guide skew, shank tilt, button retention, visibility under the bar, turn clearance, possible lift and resets. Test every intended transition and try forbidden column changes. The sighting counters are player rules. An automatic lock would need separate evidence that it implements the same entry, retreat and reset behavior. For a human comparison, keep the geometry fixed and vary whether the final climbs are emphasized. Record hesitation and backtracking before the first extinction separately from difficulty moving the buttons.
