# Why the frame works

Close each opening by an imaginary straight chord between tip centers. This partitions the frame into cells. The dual graph connects neighboring cells through cuts. The search chooses a spanning tree of cuts, preserving a connected material frame, and fixes the starting sector to remove rotations. It then identifies reflected pairs. The two four-sector runs cover 168,752 cut sets, with 15,942 retained after filtering. The goal is complete separation. The cost counts individual gate crossings, not gestures.

## Lower bound

Close the moving ring by its own chord. For each gate on the unique tree path from start to outside, delete that edge from the tree and take the union of the cells still connected to the start. Its boundary contains only one imaginary gap. The closed ring initially intersects this region once modulo two and a far separated ring has parity zero. Changing that parity requires intersecting the boundary. Real centerlines cannot cross. Every point of a virtual chord is at most 6.4 mm from a tip center. Each physical centerline carries a ball of radius at least 3.5 mm even after flattening, so a real centerline cannot cross a virtual chord either. The two imaginary chords must meet. This argument applies separately to each required opening even if the ring tumbles. It does not force a unique order. exact.py checks these cuts and enumerates parity supports.

## Constructive solution

The supplied route goes through each required opening once. At a pose (a, angle), the ring center is at radius a + L, where L is the ring centerline radius. The opening points inward. Each leg changes only angle or radius. For a frame point at radius R and angular offset b, the squared distance to the ring centerline is affine in the cosine of the ring parameter. Its minimum is at the two extreme cosines, corresponding to the tip pair or the far side. The nearest angular offset minimizes distance since radii are positive. search.py minimizes the remaining radial intervals by clamped projections. This bounds the entire leg using full tube envelopes. Minimum nominal clearance exceeds 1.05 mm. verify.py independently checks critical poses in STEP and checks mesh connectivity, orientation, volume and dimensions. Relay uses five crossings and Switchback nine. Physical flex and manufacturing error are outside the proof.

## Counterexample

Keep the graph but shorten both virtual chords to 9 mm. At an intersection choose the closer endpoint of one chord. Its squared distance to the crossing is at most 20.25. Weight the other chord's endpoints so their average is the crossing. Their weighted mean squared distance to the chosen point is at most 40.5, below 49, so at least one tip pair must overlap. No passage is possible. exact.py checks this inequality with Z3. The graph needs a geometric realization.

## Reading

- https://mht.wtf/proposal-wire-puzzles.pdf
- https://xinyazhang.gitlab.io/puzzletunneldiscovery/
- https://archive.bridgesmathart.org/2023/bridges2023-353.pdf
- https://ipsj.ixsq.nii.ac.jp/record/225311/files/IPSJ-EC23067008.pdf
- https://regina-normal.github.io/docs/links.html
