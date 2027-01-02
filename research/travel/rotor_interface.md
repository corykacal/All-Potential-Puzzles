# Two hands and a hidden revolution

Nine rotary pointers lie in a line. Clamp the right hand at noon. Starting with every pointer at noon, can you advance the left hand by **45 degrees**? Can you reach 90? What if the middle shaft has a tether that allows less than one full turn?

The left hand reaches exactly 45 degrees. Every solution reaching that setting requires the middle shaft to make **at least one complete turn**, even though it ends pointing at noon. A tether allowing less than a turn of excursion rules it out. Yet if you can assemble the mechanism afresh, **every pair of hand positions fits**, including 90 degrees and noon.

The same device has three different minimum memory requirements. To tell a second device which hand movements remain legal, it needs five possible register values if the register updates at whole turns, six values for a fixed tag, or eight for a fixed tag that advances in regular cyclic order at assembly.

For a smaller puzzle with a larger movement penalty, try [one hand at a time](#one-hand-at-a-time). Three shafts suffice. A request for one seventh of a turn needs 31 alternating strokes.

## A nine-pointer challenge

Use turns as angle units, with positive clockwise. Draw nine circular scales in a row, each marked in 120 ticks. Label them

~~~text
x   x1   x2   x3   z   y3   y2   y1   y
→    →    →    →       ←    ←    ←    ←
~~~

On every arrow the **next pointer must stay within eight ticks of twice the preceding angle**, measured around the circle. This holds throughout a move. The two arms must agree on the actual orientation of the same central pointer z. Multiple pointers can turn together. No disconnecting or lifting a pointer over a stop. Whole revolutions count toward travel.

A tabletop way to propose a move is to write a row of **unwrapped** tick readings, so a full positive turn ends at 120, and interpolate all the readings from the previous row. Along any link keep the doubled-angle error in the same interval $[120a-8,120a+8]$ for one integer $a$. Checking the two rows suffices for the straight interpolation. Initially use $a=0$ everywhere.

**One move that reaches the limit** takes the all-zero row to

| x | x1 | x2 | x3 | z | y3 | y2 | y1 | y |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 15 | 22 | 36 | 64 | 120 | 56 | 24 | 8 | 0 |

The four left errors are all −8 and the four right errors all +8. For a second way to play, push only x forward. Working toward z, each next pointer stays at zero until twice its predecessor exceeds 8, then follows that value minus 8. From z back toward y, each next pointer stays at zero until the last exceeds 8 and then follows half the excess. The last slot hits its stop exactly at the displayed row. This is a kinematically legal sequence. Whether friction produces it passively needs a hardware test.

**Why this is sharp.** In real tick readings lifted from the all-zero start, z differs from $16x$ by at most $(8+4+2+1)8=120$ ticks. The same bound holds relative to $16y=0$. Thus $|16x|\le240$, forcing $|x|\le15$. At $x=15$ the two bounds on z touch at $120$. Every error must attain the indicated extreme, fixing the whole final row. Any motion costs at least the sum of its net pointer displacements in absolute value. Both monotone constructions attain that lower bound of **345 ticks, or $23/8$ turns** across the nine pointers. Only pointer travel is charged.

## The proposed mechanical interface

At each link a driver gear turns a collar on the next shaft at twice the driver's rate, in the same direction. A 40-tooth driver, 20-tooth idler and 20-tooth collar give that nominal ratio. A pin on the next shaft moves in an arcuate slot on the collar. Its center can travel 24 degrees either side of the collar's index in the example. Allow for pin width in the actual slot profile. At z put the two driven collars on different levels, each with a pin fixed to the common shaft.

[Abraham's lost-motion drive, particularly Fig. 4](https://patents.google.com/patent/US4889002A/en) documents a pin and arcuate slot between gears. The opposed chains and memory questions here are proposed designs. Assume indexed assembly, rigid shafts, separate layers, no skipped teeth or additional play, and no interference beyond the slot stops. All intermediate gear phases are fixed by their parent angle under the declared integer ratios. The results concern possible motion under the constraints. They do not establish hand force, operation from a particular drive motor or manufacturable tolerances.

This differs from [a rolling die](../puzzles/rolling_mission.md). The shared shaft keeps a continuous orientation, the slack can move inside the device, and the same two external dial positions can permit different future **directions** of travel.

## What actually crosses the station

Write $\mathbb T=\mathbb R/\mathbb Z$ for a dial measured in turns. Allow arbitrary positive integer gains on each arm. A link of gain $a$ imposes

$$
x_{\rm next}=a x_{\rm previous}+e\pmod 1,\qquad |e|\le h<1/2.
$$

Each link can have its own limit $h$. The short signed error $e$ is unique and continuous, even when a pointer passes noon. Let $M,N$ be the products of gains from the left and right hands to z. For each link put $w$ equal to the product of gains **after** it on the way to z, with empty product one. Define

$$
E=\sum_{\rm left}we,\qquad F=\sum_{\rm right}we,\qquad
S=\sum_{\rm both}wh,\qquad W=F-E.
$$

Use real lifts of the two readings $x,y$. Propagating them inward gives real center readings $Mx+E$ and $Ny+F$. These read the same physical angle exactly when

$$
J=Mx-Ny-W\in\mathbb Z.
$$

Thus $|W|\le S$. Every value in that interval occurs as an error difference because the errors range over a box. Along an actual motion with continuous lifts, $J$ is a constant integer. Changing the choice of lifts changes it by a multiple of $g=\gcd(M,N)$. Write $j=J\bmod g$.

### The full space and the visible pairs

Each separate arm has one circle of hand positions and a box of errors. Matching their actual center positions gives exactly **$g$ connected components**, each homeomorphic to a circle times the full error box. Indeed, set

$$
D=(M/g)x-(N/g)y\pmod 1.
$$

The coprime coefficients allow a second angular coordinate $H=ux+vy$ with $(M/g)v+(N/g)u=1$. This integer change of coordinates is invertible on the two-dimensional torus. For every error vector and each $j=0,\ldots,g-1$, take $D=(W+j)/g$ modulo one and choose $H$ freely. This reconstructs both hands and all inner pointers continuously. Different $j$ cannot meet.

A particular component projects to the band of pairs with $D$ within $S/g$ turns of $j/g$. Consequently

* every pair fits somewhere exactly when $2S\ge1$,
* every pair fits in **each** component exactly when $2S\ge g$.

In the hand challenge $M=N=g=16$ and $S=2$. The assembled space has 16 components. Each admits a quarter-turn-wide band of relative hand positions. Their union covers every visible pair.

### The exact path test

From a particular loaded state use the actual signed, unwrapped hand motions $\Delta x(t),\Delta y(t)$ beginning at zero. A continuous pair of hand motions lifts to legal internal motion **if and only if** at every time

$$
\boxed{|W_0+M\Delta x(t)-N\Delta y(t)|\le S.}
$$

Necessity follows from constancy of $J$. Sufficiency must respect the starting internal settings. Scale each real lifted pointer by its remaining gain to the center and add $J$ to the right arm's readings after scaling. The two real center values now coincide. This gives a line of real numbers $p_0,\ldots,p_n$ from $Mx$ to $Ny+J$ whose successive differences have bounds $r_i=w_i h_i$. The assembly is exactly this chain of inequalities on the chosen lifts. The endpoint difference equals $W$.

Put $R_i=\sum_{a=1}^i r_a$, so $R_n=S$. For desired endpoints $L(t),B(t)$ in these scaled coordinates, clip the initial value $p_i(0)$ to

$$
[\max(L-R_i,B-S+R_i),\ \min(L+R_i,B+S-R_i)] .
$$

The interval is nonempty by the path test. Each bound as a function of $i$ changes across link $i$ by at most $r_i$. Minima and maxima preserve these bounds, so clipping retains every link constraint. It is continuous, starts at the actual settings and gives the required endpoints. Undo the scaling and reduce modulo one. This even gives a causal way to select the internal motion, with no need to know future hand positions.

Thus $W$ with the public hand readings is a complete interface for future hand paths. Distinct $W$ values at the same readings have different allowable intervals of left-hand travel with the right hand held fixed. A straight move distinguishes them. No statement here requires every possible hidden realization to follow the chosen internal motion.

### What happens to a space of solutions

Fix the starting load. For **any chosen family of legal hand paths**, clipping gives a continuous selection of full motions, with paths given the uniform topology. Lifting each dial path through its fixed starting reading is continuous. Indeed two uniformly close paths at angular distance less than half a turn stay on the same nearest branch of their difference. The scaled coordinates then vary continuously as well.

Interpolate any lifted motion linearly in the scaled coordinates toward the clipped one with the same hand paths. The starting load stays fixed. Each link bound is convex and the interpolation fixes both hands at every instant. This is a strong deformation retraction onto a copy of the chosen family. In particular the internal choices above one hand path are contractible. The argument allows arbitrary hidden finishes and scores based only on the hands. It need not preserve a hidden travel cap.

**A sharp four-component bound.** Prescribe just the final hand angles and price their two total variations at positive rates $p,q$. Let $u,v$ range over all real displacements to the final readings, allowing integer windings. Minimize

$$
p|u|+q|v|\qquad\text{subject to}\qquad |W_0+Mu-Nv|\le S .
$$

A straight path attains each feasible cost. For one minimizing pair all optimal hand paths are monotone in each real coordinate. They form a convex set under pointwise interpolation in the strip. Different winding pairs cannot be joined through paths with fixed final readings. Thus the shortest motion space has one contractible component per minimizing pair.

At most **four** pairs can minimize. Among displacements with both coordinates nonnegative, two feasible pairs have a feasible coordinatewise minimum. The bounds $Mu\le Nv+S-W_0$ and $Nv\le Mu+S+W_0$ are preserved by that operation. Hence only one pair in this quadrant can minimize. Use the coordinatewise maximum for both nonpositive. In either mixed quadrant reducing either absolute value toward zero preserves the strip, which contains zero. Again at most one pair minimizes.

**Pricing every shaft.** The same bound holds for any additional nonnegative prices on the total angular variations of the internal pointers. For a feasible final displacement pair, clip the initial profile to the final intervals above. The least possible absolute displacement of scaled pointer $i$ is

$$
\max\{0,\ |L_{\rm end}-p_i(0)|-R_i,\ |B_{\rm end}-p_i(0)|-(S-R_i)\}.
$$

Divide by its scaling gain to obtain actual turns. Clipping attains all those separate minima in **one** final pose. Straight interpolation from the original profile attains all the corresponding travel bounds at once. Each term after taking its positive part is nondecreasing as its endpoint moves farther from the start in a fixed direction, since it is zero initially. Thus within a quadrant reducing both absolute hand displacements whenever feasible cannot increase any hidden price. Only the same four candidate winding pairs need consideration. For a fixed pair the feasible lifted paths are convex, and variation is convex under pointwise interpolation. The optimal subset is consequently convex too.

For sharpness use $M=N=1$, two unit-gain links per arm with limits $\pm1/4$, all pointers initially at noon and both final hands at six. Here $S=1$. All four choices $(\pm1/2,\pm1/2)$ minimize at every pricing above. In each case leave the center fixed and move the two intermediate pointers a quarter turn in the directions of their respective hands.

## One hand at a time

Use just a left hand, a right hand and a common central shaft. The left drives its collar seven times as fast, the right five times as fast. Each slot allows a quarter turn either way. Start with everything at noon. Finish with the left hand **one seventh of a turn clockwise from noon** and the right hand back at noon. One stroke moves one hand while the other stays fixed. The central shaft can follow throughout.

Every pair of readings fits. The whole configuration space is connected. One simultaneous sweep works, yet taking turns requires exactly **31 strokes**. You can even require the central pointer to finish at noon at the same cost.

**A tabletop solution.** Mark half-turn ticks of the left collar every $1/14$ turn on the left hand and half-turn ticks of the right collar every $1/10$ turn on the right. Keep unwrapped tick counts. They may differ by at most one. Move the left hand forward one tick, then make 29 alternating two-tick strokes starting with the right, then one last left tick. Each hand has advanced 30 ticks of its own scale. The left has turned $15/7$ revolutions and the right three. Set the center to the average of the two unwrapped collar angles throughout. It turns exactly 15 times.

**An unbounded family.** For $h\ge2$ take $M=2h+1$, $N=2h-1$ and request a left-hand advance of $1/M$ modulo a turn. Both slots still allow $\pm1/4$. Write $U=M\Delta x$ and $V=N\Delta y$. The path test is $|U-V|\le1/2$. Final values are integers $U=1+Ma$ and $V=Nb$, so they must be equal. The common value has the form

$$
B=Nh+MN t,\qquad t\in\mathbb Z.
$$

Indeed $Nh=1+M(h-1)$, and $M,N$ are coprime. Since $h<M/2$, the least absolute value is $Nh$. Hence the shortest total hand travel is $Nh/M+h=2h-1+1/M$ turns.

A one-hand stroke can change its scaled coordinate by at most one, with at most a half in the first and last strokes because the two coordinates start and finish equal. The required total absolute displacement is at least $2Nh$, so at least **$2Nh+1$ strokes** are necessary. The half-step, alternating full steps and final half-step construction attains this bound for every $h$. A coordinated two-hand sweep follows $U=V$ straight to $Nh$. Thus the stroke penalty grows quadratically even when the requested change on the visible dial shrinks.

## The minimum memory of a handoff

The next player sees both hand angles exactly and may request any future motion. The mechanism can arrive already loaded in **any** legal configuration. An encoder may inspect it at handoff. The receiver must accept exactly the hand paths that can be made from that load. The cost is the number of distinguishable register or tag values in addition to the visible angles. There is no extra observation of internal contacts or winding. A known start in one component can make the task easier.

For the nine-pointer game, set both hands to noon. The five possible integer differences $J$ give these answers for the left hand with the right locked.

| $J$ on lifts $x=y=0$ | Allowed signed advance, in sixteenths of a turn |
|---:|---:|
| −2 | [−4, 0] |
| −1 | [−3, 1] |
| 0 | [−2, 2] |
| 1 | [−1, 3] |
| 2 | [0, 4] |

To assemble any row use left errors $J/30$ and right errors $-J/30$ in turns. Even a window showing the central pointer at noon leaves rows −2, 0 and 2 indistinguishable. Asking for a positive quarter turn succeeds only in the last row.

For general arms put $d=\lfloor 2S\rfloor+1$. The following optima are exact.

| Interface contract | $2S<g$ | $2S\ge g$ | Nine-pointer challenge |
|---|---:|---:|---:|
| Register updated at public hand wraps | $d$ | $d$ | **5** |
| Fixed tag readable with the current angles | $\lceil g/\lfloor g/d\rfloor\rceil$ | Impossible | **6** |
| Fixed tag advancing one cyclic step per component at loading | Least divisor of $g$ at least $d$ | Impossible | **8** |

### A reversible register

Use readings in $[0,1)$ and the associated representative $J$. Its possible values are all integers in the interval of radius $S$ around $Mx-Ny$. At most $d$ fit and this many occur for some readings, since $Mx-Ny$ modulo one takes every value. The path test distinguishes every pair. This proves the lower bound.

Store $J\bmod d$. It singles out the correct integer in that interval, whose length is strictly less than $d$. On passing noon positively the left hand updates the register by $-M$ and the right by $+N$, with the inverse updates for negative crossings. These changes account for returning displayed angles to $[0,1)$. In the example the updates are −1 and +1 modulo five. A five-position wheel with reversible indexing can represent this register. It must be initialized to the actual load. For continuous paths the same rule uses the net integer change of the chosen lifts. A literal click-by-click device assumes finitely many crossings.

### A fixed tag

A fixed tag must survive **every** legal motion without changing. A new reader sees only the tag and current angles, with no history. The tag must therefore be constant on each connected component, since the components above are path connected.

When $2S<g$, a component supplies at most one $W$ for given hand readings. Two distinct components can give the same visible readings exactly when their cyclic index distance is at most $2S$. At any such overlap their $W$ values differ. The task is exactly coloring a cycle so that indices at distances 1 through $d-1$ have different colors. This is the [distance coloring problem for cycles](https://doi.org/10.1016/j.akcej.2017.11.007).

Here is a direct construction. A color can occupy at most $a=\lfloor g/d\rfloor$ indices because consecutive occurrences around the cycle must be separated by at least $d$ steps. Conversely label component $j$ with

$$
\left\lfloor\frac{(aj\bmod g)}{a}\right\rfloor.
$$

Any advance of 1 through $d-1$ changes the residue by an amount between $a$ and $g-a$, so the two residues cannot fit in one block of size $a$. This attains $\lceil g/a\rceil$ colors. At $g=16$, $d=5$, use $a=3$ and the six labels 0 through 5.

A more restrictive loading wheel takes one step when the chosen component advances by one, including the wrap from $g-1$ to 0. Its number of positions must divide $g$. The residue tag works exactly when that divisor is at least $d$. For $g=16$ the smallest choice is eight. The wheel is set when assembling a component. Ordinary play cannot switch components.

### When even unlimited fixed labels fail

If $2S\ge g$, take $x=g/(2M)$ and $y=0$. Both $W=g/2$ and $W=-g/2$ are possible in component zero, with $J=0$ and $J=g$. Their allowed left-hand movements differ. A fixed tag must be identical on both. In this regime every **endpoint goal** is reachable from every load, yet no fixed tag preserves all specified motions.

For a concrete test, widen every slot in the nine-pointer game to $\pm4/15$ turns. Now $S=8$. At $x=1/2,y=0$ the two loads just described block opposite directions immediately. An updating register needs 17 states. The underlying assembly still has 16 components.

## A replacement theorem for entire arms

Assume the two hands remain named and the same angular trajectories are requested. Say B can represent A when **every** loaded state of A admits a loaded state of B with identical hand readings and exactly the same set of future hand paths. B may also have additional states. Then

$$
\boxed{\quad B\text{ can represent }A\iff
(M_B,N_B,S_B)=c(M_A,N_A,S_A)\quad
\text{for a positive integer }c.\quad}
$$

Mutual replacement therefore means equality of the triples. The split of the gains and slack between gears can vary freely under this contract.

**Proof.** Straight trajectories test every displacement in the closed strip $|W+M\Delta x-N\Delta y|\le S$. Every point in it is reached by a straight path because the strip contains zero and is convex. Equal path sets require equal strips. Their normals, half widths and offsets must scale by the same positive real factor $c$, including $W_B=cW_A$. This also holds for a strip of zero width. Now take $x=1/M_A$, $y=0$ in real lifts and all errors zero on A. Here $J_A=1$. Matching these angles and $W_B=0$ requires $J_B=c$ to be an integer.

Conversely choose $W_B=cW_A$. It lies in B's error range and gives integer $J_B=cJ_A$ using the same lifts. Hence B can be assembled at the required readings. The strip tests then coincide throughout every future hand motion. This replacement does not promise equal internal work, number of gears, forces or visible positions of additional shafts.

**Try the asymmetric case.** Give A one doubler per arm with limits $\pm1/4$. Give B two doublers per arm with limits $\pm1/6$. Their triples are $(2,2,1/2)$ and $(4,4,1)$. Both admit every visible hand pair. Starting with every pointer at noon they allow exactly the same paths. At $x=1/4,y=0$ with B's errors all zero, either direction of a small left-hand nudge works. Every loading of A there has $W=\pm1/2$ and immediately blocks one direction. B can represent A, while A cannot represent B.

## Checks and a sampling trap

Run `python -B lab/test_rotor_interface.py -v` from the project root. The [nine checks](../../lab/test_rotor_interface.py) enumerate lifted angular positions of each arm and join them only at equal center readings. They compare 32 small gain and slot settings to the interval prediction, check the hand witness and all one-tick updates at 14,400 displayed pairs, and test the broad slots and two replacement examples. Three discretized chains check simultaneous attainment of the individual pointer travel bounds. For $h=2$ through 12 a separate breadth-first search tracks both hands in half-collar ticks and the center in quarters, checking each slot independently. It finds the stated stroke counts. The continuous lower bound comes from the proof above. All tests passed.

A 120-tick grid represents the exact hand solution but reports only **five** fixed tags. At $S=2$, components $j$ and $j+4$ meet at relative angle $(j+2)/16$. With odd $j$ this lies halfway between ticks. The grid misses eight conflicts and finds 56 edges. The five-color sequence 0,1,2,3,4,0,1,3,2,4,0,3,1,2,4,3 works on those sampled readings. At 240 ticks every contact angle occurs. Direct coloring finds 64 edges and needs **six** tags, agreeing with the continuous proof. Keep 120 as a drawing scale if convenient. Treating it as a set of mandatory detents changes the question.

Closed slot stops matter here. With common half-width $h$ on the example, the 5, 6 and 8 memory counts persist for $1/15\le h<1/12$. The exact 45-degree limit and the full-turn equality use $h=1/15$.

The [shared-setting study](../boards/interface_prior.md) and [station interface theorem](../universal/universal_interfaces.md) treat matching maps between stages. Here each arm supplies a circle of actual output angles over a box of pin positions. [Seven or Nine](../boards/interface_play.md) varies latched settings between complete sleeve strokes. Here the hands can move during the entire play, starting from a fixed load. The [passive sensor work](../observation/sensor_bounds.md) separates a fixed label from a scorer's memory. The distinction here arises on a connected motion within one component. The counterexamples concern exact kinematics and declared observations. No physical prototype or human trials were used.
