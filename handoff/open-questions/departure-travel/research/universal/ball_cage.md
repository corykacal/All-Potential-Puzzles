# Raw travel with two parts that turn freely in space

**Question.** Can loose parts that may turn in every direction keep exact budgets on raw travel, so that each solution has one family of plays and that family has no holes?

**Answer.** Yes. Two moving parts in one frame do it for every finite reversible rule. One part carries a ball in the middle of a large cube-shaped cage, the other is a large cube with a maze inside, and the ball runs in the maze. Turning a cube in a tray always needs extra room, so every play can be untwisted without moving the ball center and hence without changing the distance charged.

Status:

* Theorem 1 (untwisting), Theorem 2 (every budget, contact allowed), Theorem 3 (contact forbidden), Proposition 4 (a part that turns with no restriction at all never works): reviewed. The [second reading](ball_cage_review.md) repaired one step, the front end of the thick stem in Lemma D.
* The collision checks for the two centering moves and for sliding toward wider sections, and the lower bound and sharpness of the price: Lean-accepted in `proofs/BallCage.lean`. The places where the ball can be in the maze, for every graph: Lean-accepted in `proofs/BallMaze.lean`. Neither file states turning, the trays, the continuity or the contraction of path spaces.
* Maze geometry, section formulas and the prices of words with at most three letters: checked by program.

This settles the spatial case left open in [loose_recipe](loose_recipe.md). It does not survive arbitrary shape errors, see the last section.

## What is measured

Let v = (x,y,z) be the center of the ball. It is a material point of the first part. The charge of a play is

    V = total variation of x(t) in the frame of the enclosure, over the whole play.

There is no window, no clipping and no correction. Turns, pauses and motion inside the clearance are all included. Travel of the second part, travel of v in y and z, and turning are not charged. The point v lies inside the maze. It can be read from outside, because it is the midpoint of two visible points on opposite edges of the first part's cage. So x is the mean of two visible coordinates. An outer end of the handle has a different travel, and nothing is claimed for that.

For a set of plays with fixed ends, P_b is the subset with V <= b in the uniform topology. The *true price* of a word is the least V over its plays.

## The device

**Input.** A finite graph G without loops. Parallel edges are allowed. Its vertices 1,...,n are the states and its edges are e = 1,...,m with ends i_e < j_e. A loop is removed by subdividing. For the commands of a puzzle take one edge per state and command, and subdivide every edge once if some command fixes some state.

Put

    eps = 1/20,  L = 12,  w = 3/5,  h = 1+eps,  D = 4(n+m)+40,  k_2 = 200D,  k_1 = 400D,
    level of state s: z = 4s,     lane of edge e: y = 4e,     top = 4m+4.

Products of intervals below are written in the order x, y, z.

**The maze block (second part).** Start from the cube K_2 = [-k_2,k_2]^3 and remove the interiors of

* the pocket x < -2, |y|,|z| < k_2/2, which opens the front,
* a groove for each state s: (-2,h) x (-h, top+h) x (4s-h, 4s+h),
* a tunnel for each edge e and each end s of e: (0,L) x (4e-h,4e+h) x (4s-h,4s+h),
* a back corridor for each e: (L-1,L+3) x (4e-h,4e+h) x (4i_e-h, 4j_e+h),
* a slit for each e: (-2,L) x (4e-w,4e+w) x (4i_e,4j_e).

Add a rod of half-width D from the middle of the back face along +x, of length 4k_2. It is the handle. The pose of the block is a -> u + Qa with Q in SO(3).

The block is connected. Take a point of its material with -2 < x < L+3 that is not in the solid beyond the groove ends. Move it in y, away from the nearest lane axis, to a plane between lanes (4e+h <= y <= 4e+4-h, or beyond the first or last lane). No lane, corridor or slit is met, because each is an interval about the lane axis on every line in direction y. If the point lies at a groove height it is behind the groove. From there go in direction +x to the solid part x > L+3.

**The ball part (first part).** A ball of radius 1 at its origin, a stem along -x, and a cage. The stem has radius 1/4 up to distance 20 from the center and half-width D beyond it. The cage is the frame formed by the points of K_1 = [-k_1,k_1]^3 with at least two coordinates of absolute value at least k_1 - k_2/4, together with an upright crossbar -k_1 <= x <= -k_1+k_2/4, |y| <= k_2/8, |z| <= k_1, which holds the stem. A handle of half-width D and length k_2 points from the crossbar along -x. The pose is a -> v + Ra with R in SO(3).

**The enclosure.** Put

    I_1 = [-eps, L+eps] x [-2eps, top+2eps] x [-eps,eps],
    I_2 = [-eps,eps] x [-eps,eps] x [-4n-1,-3],      T_1 = I_1 + K_1,   T_2 = I_2 + K_2.

The enclosure consists of a shell of thickness k_2/8 around the box T_2, a shell of the same thickness around the box T_1, and a column |y|,|z| <= k_2/2 in direction +x that joins their back walls. Openings are |y|,|z| < k_2/2 in both front walls, a bore |y|,|z| < k_2/4 through the column and both back walls, and sight slots |z| < k_2/4 in the outer shell beside the midpoints of the cage edges parallel to z. The midpoints (-k_1,k_1,0) and (k_1,-k_1,0) of the cage average to v in every pose.

The registered seat of state s is v = 0, u = (0,0,-4s), R = Q = I. A registered play keeps R = Q = I, z = 0, u_x = u_y = 0 and runs the ball along groove, lane, back corridor and lane, with u_z forced by the maze. Its clearance is at least eps everywhere. So near every registered pose both parts can move and turn in all twelve directions at once.

Legal means that interiors do not overlap. Contact is allowed until Theorem 3. Captive poses are the legal poses in M, where M consists of the poses with both turning angles below 1/4 and v+RK_1 inside T_1 and u+QK_2 inside T_2.

## Turning a cube needs room

**Lemma A.** Let n be a unit vector, Q(t) = exp(t n^) the turn by angle t about n, s_i = sqrt(1-n_i^2), and g_i(t) = sum_j |Q(t)_ij|. For 0 <= t <= 1/4, except at finitely many t,

    g_i'(t) >= s_i (cos t - sqrt(2) sin t) >= 0.61 s_i,

and for some i, g_i(t) >= 1 + 0.49 t.

*Proof.* Let j,k be the other two indices. Then Q_ii = cos t + (1-cos t) n_i^2 > 0 has derivative -s_i^2 sin t. Up to sign of its first term Q_ij = sin t (A + B tan(t/2)) with |A| = |n_k|, |B| = |n_i n_j|, and Q_ij' = cos t (A + B tan t). If Q_ij and Q_ij' have the same sign, |Q_ij|' = |Q_ij'| >= |A| cos t - |B| sin t. If they have opposite signs, A and B have opposite signs and |B| tan(t/2) < |A| < |B| tan t, so |Q_ij|' = |A| cos t - |B| sin t. With a = |n_j|+|n_k| >= s_i >= s_i^2 we get

    g_i' >= a cos t - |n_i| a sin t - s_i^2 sin t >= a (cos t - (|n_i|+s_i) sin t) >= s_i (cos t - sqrt(2) sin t).

The last factor is at least 0.61 on [0,1/4]. As s_1^2+s_2^2+s_3^2 = 2, some s_i >= sqrt(2/3). Integrate. QED

**Lemma B.** Let q be a vector with |q| <= D, K = [-k,k]^3 with k >= 200D, and T an axis-parallel box. If v - Q(t)q + Q(t)K lies in T for some t <= 1/4, the same holds for all smaller t.

*Proof.* The extents of this cube in the directions +e_i and -e_i are k g_i(t) + v_i - (Q(t)q)_i and k g_i(t) - v_i + (Q(t)q)_i. The derivative of (Qq)_i is e_i . (n x Qq), at most s_i |q| in absolute value. By Lemma A both extents have derivative at least s_i(0.61k - D) >= 0. QED

The point v is fixed here and sits at the point q of the cube. The lemma says that a cube in a tray may be turned back about any point deep inside it.

**Lemma C.** In M both angles are at most 2D/k (k = k_1 or k_2). More sharply, the first part turns by less than 0.036/D and the block by less than 0.0006/D. M is open and closed in the space of all legal poses. So a play from a registered seat never leaves M.

*Proof.* The two extents in direction i of a cube of half-width k in a tray of size 2k+r_i sum to 2k g_i. Hence g_i - 1 <= r_i/(2k) <= D/(2k), and Lemma A bounds the angle t by 2D/k <= 1/100. For the sharper bound let i, j be two directions in which the tray leaves at most r. As s_i^2 + s_j^2 = 1 + n_l^2 >= 1 for the third index l, one of s_i, s_j is at least 1/sqrt(2). Lemma A gives 0.61 t/sqrt(2) <= r/(2k). The tray of the first part leaves L+2eps = 12.1 in x and 2eps in z, so t <= 12.1/(345D). The tray of the block leaves 2eps in x and y, so t <= 0.1/(172D). In particular the limits of M on the angles are never reached, and M is closed. For openness, let a legal pose be close to a pose in M. Its angles are below 1/4. If a cube left its tray, one of its eight vertices would be just outside the tray. All coordinates of that vertex exceed k/2 + D in absolute value, so no opening is near. The vertex would be an interior point of the shell, and the body is solid near its vertices. That is an overlap. QED

**Lemma D.** In M the only contacts that can occur are those of the two cubes with their trays and of the ball with the maze. A pose with angles below 1/4 and both cubes in their trays is legal if and only if

    q := Q^{-1}(v-u)  lies in  F = { q : the open unit ball about q contains no interior point of the block }.

*Proof.* First, |q| = |v-u| <= D by the size of the trays. So Lemma B applies to the block, and turning it back about the ball center puts q into I_1 - I_2. In particular -2eps <= q_x <= L+2eps.

All unlisted pairs have a positive gap. The cage's inner void has half-width 1.75 k_2 = 350D and its points deviate by less than 4D from the unturned position, while the inner shell ends at 226D and the column and crossbar lie in separate ranges. Rod and handle deviate by at most 12D in openings of half-width 50D and 100D. The thick part of the stem lies in the pocket and the front opening, of half-width 100D, and stays within 8D of the axis. Its flat front end has half-width D, so a turn by 2D/k would not be small enough there when D is large. The sharper bound is. In block coordinates the stem is turned by at most 0.037/D. A point at distance at least 20 along the thick part and at most sqrt(2)D off its axis therefore has x <= q_x - 19.99 + 0.037 sqrt(2) < -7.8, well in front of the maze, which starts at x = -2.

The thin stem needs care. In block coordinates it is turned by at most 2D/k_1 + 2D/k_2 = 0.015. Only its first 14.3 units can lie behind x = -2, so its points are within 1/4 + 0.215 = 0.465 of the axis through q, in directions y and z. Suppose the ball fits at q. By the moves below, q is in one of three places. If q_x <= h, the stem runs forward inside a groove, where |q_z - 4s| <= 0.25. If h < q_x <= L-3, the ball center is in a lane with |q_y - 4e| <= eps and |q_z - 4s| <= 0.25. If q_x > L-3, again |q_y - 4e| <= eps and q_z lies between 4i_e - eps and 4j_e + eps. In each case the stem stays at distance at most 0.515 < w from the lane plane, and at heights covered by the tunnels and the slit of e, until it reaches the groove region and the pocket. Points within 0.9 of the center along the stem are inside the ball. QED

## Theorem 1. Turning contributes nothing

**Theorem 1.** Let N be the set of captive poses with R = Q = I. There is a deformation H_s of M, 0 <= s <= 1, with H_0 = id, H_1(M) = N, H_s = id on N, H_1 H_s = H_1, and **v constant in s**. Consequently, for any restriction on the trajectory t -> v(t), in particular V <= b, the plays in M with that restriction between registered seats deform onto those in N.

*Proof.* Write R = exp(r^), Q = exp(c^) with |r|,|c| < 1/4 and q = Q^{-1}(v-u). Let

    H_s(v,R,u,Q) = ( v, exp((1-s) r^), v - exp((1-s) c^) q, exp((1-s) c^) ).

The ball center v and its block coordinate q do not change. So the ball keeps its exact place in the maze and q stays in F. Lemma B with q = 0 keeps the first cube in its tray, and with the actual q it keeps the second. Here |q| <= D by the size of the maze. By Lemma D all poses are legal. The other claims are read off the formula. Registered seats are in N. QED

The same proof works for any maze in the block that the ball reaches at depth small compared with k_2, provided the stem stays clear of the maze for every legal ball position and every tilt allowed by the trays. It uses nothing else about the special tracks.

## The moves without turning

In N a pose is given by v in I_1 and q = v-u in F with u in I_2. To treat Theorem 3 at the same time, let the ball have radius r in [1,1+eps/2] and move every face of both trays inward by eps-c with c in [eps/2,eps]. So x runs through [-c, L+c] and u_x through [-c,c]. Put

    a = h-r,     rho = sqrt(r^2-w^2),     kap = h-rho.

For the device itself r = 1, c = eps, a = eps, rho = 4/5, kap = 1/4. Always a <= eps, rho >= 4/5, kap <= 1/4.

Let W be the removed open set. Its faces lie in finitely many planes. The ball fits at q if and only if all its points off these planes lie in W. All comparisons below are made for such points.

**(a) Height.** Let q in F with q_x <= L-3. There is a unique state s with |q_z-4s| <= kap, and q_z may move straight to 4s. *Proof.* For -2 < x < L-1 the slices of W at heights in (4s-h,4s+h) are all equal, and so are those at heights in (4s+h,4s+4-h), which consist of slits only. Below the first and above the last level there is nothing. If q_z were farther than kap from every level, some such thin-slice height would be at distance less than h-kap = rho from q_z. The ball's section there has radius more than sqrt(r^2-rho^2) = w, and does not fit into slits of half-width w that are 4 apart. For the move take a ball point (a_1,a_2,a_3) and a new height closer to 4s. If the new point has height within h of 4s, the ball point (a_1,a_2,0) at the old position shows that its horizontal place is free for all those heights. Otherwise the old point is farther out on the same side, at distance at most kap + r < 3-eps, so it lies in the same family of equal slices. This is `centre_height` in Lean. QED

**(b) Forward.** If q in F and q_x <= L-3, then q_x may decrease to any value at least -2eps. For x < L-1 the slices of W at fixed x only grow when x decreases. **(c) Backward.** If q in F and q_x >= h+r, then q_x may increase to any value up to L+2eps. Between x = h and x = L+3 the slices only grow with x. **(d) Width.** If q in F and q_x >= h+r, there is a unique e with |q_y-4e| <= a, and q_y may move straight to 4e. For h < x < L+3 each line of W in direction y is a union of intervals centered at lanes, of half-width at most h, and the intervals of different lanes are disjoint. These are `slide` and `centre_width` in Lean.

Now deform N in four steps. Each step keeps x fixed at all times, moves points on straight lines to a target that does not change along the line, and fixes its image.

1. v_z goes to 0 with q_z fixed, v_y goes to q_y with q_y fixed. Here u = v-q ends at u_z = -q_z and u_y = 0. All intermediate positions are in the boxes, since -a <= q_y <= top+a and 4-kap <= q_z <= 4n+kap. What remains is (x,q_y,q_z,u_x) with q_x = x-u_x.
2. u_x goes to d(x), where d = c for x <= 4, d = -c for x >= 7 and d is linear between. For x <= 4 this lowers q_x, use (b). For x >= 7 it raises q_x, use (c). Between, the whole ball stays in h < x < L-1, where all slices are equal.
3. For x <= 6, q_z moves to the nearest point of [4s - kap f(x), 4s + kap f(x)], with f = 0 for x <= 5, f = 1 for x >= 6, linear between. Use (a).
4. For x >= 4, q_y moves to the nearest point of [4e - a g(x), 4e + a g(x)], with g = 1 at x = 4, g = 0 for x >= 5, linear between. Use (d).

Steps 3 and 4 agree with the identity where their ranges end. Together with Theorem 1 these are all the deformations used. Let N* be the final set. It is two-dimensional. Its sections at fixed x are as follows, with

    X_- = a + c,       X_+ = L - 1 + rho - c.

* **-c <= x <= X_-** (q_x <= a). For each state s the full interval -a <= q_y <= top+a at q_z = 4s.
* **X_- < x <= 4**, q_x = x-c. At q_z = 4s, for each edge e at s, the interval |q_y-4e| <= h - sqrt(r^2-(h-q_x)_+^2). It starts with half-width h and shrinks to a. A slit of another edge passing level s gives the interval |q_y-4e| <= w - sqrt(r^2-(h-q_x)^2) as long as q_x <= kap. This is a dead end that shrinks to one point. Everywhere else the ball meets the back wall of the groove.
* **4 <= x <= 5.** At q_z = 4s, the interval |q_y-4e| <= a g(x).
* **5 <= x <= X_+**. At q_y = 4e, two intervals in q_z. The lower is [4i_e - a, 4i_e + h - sqrt(rho^2-(q_x-L+1)_+^2)], cut to distance kap f(x) from 4i_e when x <= 6. The upper is its mirror image at j_e. In fact at q_y = 4e the ball meets the edges of the slit with its section of radius rho at distance w from the middle plane.
* **X_+ <= x <= L+c.** At q_y = 4e the full interval [4i_e - a, 4j_e + a].

Every section component is an interval, and its ends depend continuously on x on each closed strip. This is the control at each fixed marker position. Components merge only at x = X_-, where the lanes of one state meet, and at x = X_+, where the two lanes of one edge meet. So N* follows the graph G with each edge subdivided once, with some dead ends attached.

## Theorem 2. Every budget

**Theorem 2.** Let p and q be registered seats of states s and s'. With contact allowed, for every b >= 0 the space P_b of plays from p to q with V <= b is homotopy equivalent to the discrete set of reduced walks in G from s to s' whose number d of edges satisfies c_d <= b, where

    c_0 = 0,      c_d = 2d(X_+ - X_-) + 2X_- = (233d+2)/10   for d >= 1.

So each affordable reduced walk has exactly one path component, it is contractible, there are no others, and the least V in it is exactly c_d and is attained.

For a puzzle with partial injections as commands, reduced legal signed words are reduced walks. If no command fixes a state, a word of d letters has price c_d. If all edges were subdivided it has price c_{2d}.

*Proof.* **Reduction to N\*.** Let H be one of the deformations above, from X to X' = H_1(X). It keeps x fixed, is the identity on X', and H_1 H_s = H_1. Then P_b(X;p,q) and P_b(X';H_1p,H_1q) are homotopy equivalent. One map is g -> H_1 g. The other puts the track s -> H_s(p) in front of a play and the reversed track of q behind it. Tracks have x constant and cost nothing. The composite on X is homotopic to the identity by cutting tracks and deformation at stage s. The other composite adds constant pieces only, because H_1 H_s(p) = H_1(p). So it suffices to treat N* and the points p* = (x = 0, q_y = 0, q_z = 4s).

**Cover.** Decompose N* into *level pieces* and *strips*. Level pieces are the intervals at x = X_-, x = 5 and x = X_+, and for the state of p* also the groove interval at x = 0. Strips are the closed bands between consecutive level pieces, or from one to a dead end. They are glued in the pattern of a finite graph Gamma, which is G with subdivided edges and dead ends. Let N~ be the covering pulled back from the universal tree of Gamma. Plays from p* lift. The lifts of the endpoint q* correspond to the reduced walks in G from s to s', as dead ends carry no reduced walks. The lifted endpoint is locally constant on the space of plays. It remains to show that for each lifted end the plays in N~ with V <= b form a contractible or empty set.

**Cheapest paths, chosen continuously.** For m in N~ we define a path C(m) from the lifted start p~ to m, going outward in the tree.

* On the root level piece C(m) is the straight segment. It is constant at m = p~.
* Let S be a strip that leaves a level piece at x = A, where C is already defined. Let J(x) be its section interval and m = (x,j) in S. Follow j' = nearest point of J(x') to j, while x' runs from A to x. This path lies in S, ends at m, and starts at a point m_A in J(A). Put C(m) = C(m_A) followed by it. It depends continuously on m in all of the closed strip, and for x = A it is C(m).
* Let F be the level piece at the far end of S. J at that end is a subinterval of F. For m in F let m' be its nearest point in that subinterval. Put C(m) = C(m') followed by the segment from m' to m. On the subinterval this agrees with the previous definition.

The pieces form a locally finite closed cover, so C is continuous after giving each piece a duration and rescaling to unit time. The duration is |x-A| for a piece in a strip and the length for a segment in a level piece. The variation of x along C(m) is that of the shortest route in the tree: x moves monotonically within each strip and is constant on level pieces. Any path from p~ to m in N~ passes the level pieces on that route in order. So V(C(m)) is the least possible. Between seats the levels of turning are 0, X_+, X_-, X_+, ..., X_+, 0, with d visits to X_+. The total is X_+ + 2(d-1)(X_+ - X_-) + X_+ = c_d. This lower bound and its attainment are `raw_price` and `raw_price_sharp` in Lean, for arbitrary finite samples of the reading.

**Contraction.** For a lifted play g and a stage t in [0,1] replace g on [0,t] by C(g(t)), run on [0,t]. For t near 0 this is near g because C(p~) is constant. V never increases, because C(g(t)) is cheapest. At t = 1 every play has become C(end). So the plays with this end and V <= b form a contractible set if b >= c_d and are empty otherwise. No semicontinuity of V is used. QED

Numerical prices: c_1 = 23.5, c_2 = 46.8, c_3 = 70.1. A registered play of d edges costs 24d. These nominal prices would be wrong at many budgets, as [loose_recipe](loose_recipe.md) shows in general.

## Theorem 3. Contact forbidden

**Theorem 3.** If contact is forbidden, then for every b that is not one of the prices c_d with d >= 1 of an existing walk, P_b has exactly one path component for each reduced walk with c_d <= b, and no others, and every component is weakly contractible. At b = c_d the walks with exactly d edges are missing and the statement holds for the others.

*Proof.* Let a compact family of contact-free plays be given. Its poses have a positive distance t from contact. They stay captive poses with contact allowed after the ball radius is raised by a small t' > 0 and all tray faces are moved inward by t'. This is the device with r = 1+t', c = eps-t', treated above, and its closed captive set contains only contact-free poses of the original. Theorem 2 holds for it with the same labels. So a family with one label contracts inside P_b, and two plays with one label are joined inside P_b. Plays with different labels are not joined, even with contact allowed. The price in the smaller device tends to c_d as t' -> 0, so the label occurs if b > c_d. At b = c_d, d >= 1, it does not. A play of variation c_d starts and ends at x = 0 and is not monotone, and by the shortening lemma of [loose_recipe](loose_recipe.md), Theorem 2, a contact-free play of that kind can be made strictly cheaper with the same label. That contradicts the lower bound. QED

Theorem 2 of that note says that the exception at b = c_d cannot be avoided by any device of this type.

## Proposition 4. A round part without a cage never works

It is tempting to use a round part whose turning is free and costs nothing. This always fails.

**Proposition 4.** Suppose the legal space is Y x SO(3), where the second factor is the orientation of one part, and the price depends only on the path in Y. Then no nonempty P_b has a contractible component, and every nonempty P_b has at least two components for each component in Y.

*Proof.* P_b is the product of the corresponding space for Y with the space of paths in SO(3) between two fixed orientations. The latter is homotopy equivalent to the loop space of SO(3). It has two components, as the fundamental group has two elements. Each component has second homotopy group equal to the third homotopy group of SO(3), which is infinite cyclic. QED

So free turning needs a bound, and the bound has to be one that untwisting respects. The cube in its tray supplies it.

## What was checked by program

`python3 -B lab/test_ball_cage.py` needs numpy and takes about one minute. It rebuilds the maze of three graphs as a union of boxes, for two choices of ball radius and tray slack, and compares balls with boxes directly.

* The block is connected.
* The moves (a) to (d) keep all sampled legal balls legal, and the stated bounds on q hold.
* The section formulas agree with the boxes on a fine grid, at 250 values of x.
* The extents of a cube turned about an inner point grow with the angle, for 20,000 axes.
* The thin stem stays inside the removed region for random tilts at the largest allowed angle.
* A shortest-path search over ball position, block play u_x and winding, on a grid of pitch 1/20 refined near the walls, finds exactly 0, 23.5, 46.8 and 70.1 for walks of 0 to 3 edges on two states joined by two edges. It does not use N*.

## Limits and what is open

* **Shape errors.** The theorem is for exact spheres, planes and right angles. A burr can spoil small raw budgets in other devices ([loose_recipe](loose_recipe.md), Theorem 5). No open set of shapes is claimed here. The slit reading of [loose_distance](loose_distance.md) has one.
* **Common hand motion.** Every edge has its own lane. One signed command is not performed by one controller path for all states, unlike in [free_plate](free_plate.md). The state can be seen from the handle of the block.
* **Meter.** The charged point is the ball center. The travel of a point on the outer handle is not controlled, as untwisting changes it.
* **Size.** The dimensions grow linearly in the number of states and edges, with a large constant. For one command that exchanges two states, D = 56 and the cubes have half-widths 11,200 and 22,400 ball radii. No attempt was made to lower this. Strength, force, assembly and fabrication are not treated.
* **Size of the turns.** Both parts can turn about every axis, but by less than 0.036/D, which is below a twentieth of a degree. Turning is free in the sense that no joint or guide removes it, as in [free_plate](free_plate.md). Proposition 4 shows that some bound is needed.
* **Weakest step.** Lemma D, the list of pairs that never touch. It was checked twice by hand from the dimensions, and on random captive poses at the tray limits for five sizes of graph.

## Sources

The contraction by cheapest prefixes is from [exact_rods](exact_rods.md) and the comb principle of [loose_recipe](loose_recipe.md). Confinement in a tray as a bound on rotation is also used in [free_plate](free_plate.md). The homotopy groups of SO(3) are in Hatcher, [Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 4.2. A short web search for path spaces under a bound on variation and for untwisting of caged bodies found no earlier result. The closest hits treat [paths of bounded curvature](https://arxiv.org/abs/1403.5314) and [caging](https://arxiv.org/abs/2002.02715), which are different questions.
