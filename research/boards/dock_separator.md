# A point separator can include several stops on one trip

The [dock rank argument](dock_rank.md) still works when a shortest trip may visit several distinct docks, touch a dock without changing sides, or choose among many equally short legs. The useful label is the **first actual crossing**. The first dock touched need not serve that purpose.

## The separator hypothesis

Work in a compact length space $X$ with the full physical state as its point. All shortest legs in the argument exist. At an identical point unrestricted concatenation is legal. Every entry $s_i$ has the same positive distance $C$ to every exit $t_j$. For each pair the space of unit-speed shortest paths on $[0,C]$, with uniform convergence, is connected. Assume its total Betti number over a fixed field is finite.

Let $Y\subseteq X$ contain the images of **all** these optimal paths. Suppose $D\subset Y$ is a finite set of actual points, disjoint from the terminals, and

$$
Y\setminus D=A\sqcup B
$$

with both sides relatively open there. All entries lie in $A$ and all exits in $B$. For example, if deleting the docks in a length space separates the entry components from every exit, take their union as $A$. Components of an open subset of a length space are open because sufficiently short paths from a point remain in that subset. One may use just the operating subset for $Y$ if an expensive bypass never occurs on an optimum.

## Why the first crossing is fixed

A unit-speed optimum is an isometric embedding of its time interval. Otherwise replacing a subpath shortens the trip. It hits each dock at most once. Record the dock and direction at every hit for which the sides immediately before and after differ. Ignore all other hits.

This entire list is locally constant. Around each hit choose a disjoint closed time interval with the hit in its interior, avoiding all other docks. The complementary pieces, including interval endpoints, are compact and avoid $D$. Under sufficiently small uniform perturbations they still avoid $D$ and stay on their original sides. This follows from relative openness and compactness of the pieces. Each chosen interval still avoids the other docks by positive distance. If its endpoints are on different sides, the path has to hit its designated dock. If they are on the same side, a genuine crossing would require another visit to return, impossible for a shortest path.

Connectedness now fixes the list for each entry and exit pair. It starts with a crossing from $A$ to $B$. This argument also applies to ordinary shortest motions with pauses through the [continuous length parametrization](../spaces/face_length.md#splitting-continuously-without-picking-a-pause-endpoint).

## Rectangles and products of all shortest legs

For a dock $p$, let $R_p$ consist of the cells $(i,j)$ whose first crossing uses $p$. If $(i,j)$ and $(u,v)$ belong to it, cutting and exchanging the suffixes gives two trips of combined length $2C$. Each costs at least $C$, so both are optimal. Both still cross first at $p$ since the incoming leg approaches from $A$ with no earlier crossing and the outgoing leg leaves into $B$. Thus $(i,v),(u,j)$ also belong to $R_p$. The nonempty $R_p$ partition the array into rectangles.

For any cell of this rectangle cut at time $d(s_i,p)$. Every optimum passes through $p$ then. Conversely **any** shortest leg $s_i\to p$ concatenated with **any** shortest leg $p\to t_j$ has length $C$ and is therefore among those optima. There is no need to select compatible representatives or prescribe the other docks visited. Restriction and concatenation at this fixed time give inverse continuous maps in the uniform topology, as in the [common landing theorem](../universal/universal_realization.md#why-actual-common-landings-force-products).

Over a field, the product formula for homology multiplies total Betti numbers. The leg totals are finite since the product has finite total and each nonempty factor is a retract of it. Within $R_p$ the cell totals therefore have the form $u_{ip}v_{pj}$. Set the two vectors to zero outside the corresponding rows and columns. The entire matrix is a sum of at most $|D|$ outer products. Its ordinary rational rank is at most $|D|$. The same argument works for Poincaré polynomials evaluated at any fixed positive real number, using real rank.

## Two boundaries of the argument

**Just hitting all optima is weaker than separation.** Take two strips $[0,2]\times[0,1]$ and $[1,3]\times[0,1]$ with the sum-of-coordinate-distances length metric. In each strip collapse each end at constant first coordinate to a point, separately. Call the first strip's ends $s,q$ and the second's $p,t$. Glue their sides of second coordinate zero along the shared first-coordinate interval $[1,2]$. Use the induced length metric.

Shortest $s$ to $t$ travel costs three. The first coordinate must increase at unit speed, leaving no length to vary the second coordinate except by choosing a lane at a collapsed end. Starting in a positive lane of the first strip forces a visit to $q$ and then the zero lane to $t$. Starting in the zero lane reaches $p$ and allows any lane of the second strip. These two interval families meet at the all-zero lane trip. Every optimum visits $p$ or $q$, and their space is connected, yet neither point is compulsory. A longer trip can change lanes along the shared side and avoid both.

**A free interval of physical motion breaks the crossing proof.** Travel along $[-1,2]$ with cost equal to the variation of the coordinate after collapsing $[0,1]$ to a point. Let the only dock be $1/2$. Between the endpoints a direct trip costs two, as does one that goes to $3/4$, back to $1/4$, then on to the exit. There is a continuous family of optima shrinking the backtrack to nothing. The genuine crossing count changes from three to one. A physical point can be revisited without cost, and paid length no longer parametrizes the motion. A pause at a fixed state causes no such problem. Collapsing free motion requires a separate argument about the paths and states retained by the quotient.
