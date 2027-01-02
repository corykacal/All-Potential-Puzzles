# Hidden parts that move on their own (UNFINISHED working notes)

> **How far this got.** Short working notes, not a finished note. The criterion for loose parts that only block, `two_exits`, the need for feeling, the calm spell, settling and the two fiddling bounds are **Lean-accepted** in `proofs/ShakenBox.lean`. Hardness, the sharpness of the bounds, fair drift, tilting and the Chinese rings value are **draft**.


Status of everything below: **draft**, nothing checked yet.

Setup. Hidden box, pushes m. Loose parts: states fall into classes. Parts may drift anywhere in the class after each push. Look depends on the class.
Push is **sure** at class c if it works from every state of c. **Only block**: whenever m works from a state of c it leads to the same class m(c).
Strict box: classes as states, m works at c only if sure.

1. Worst case, feel, loose parts only block, visible goal, finite: player surely wins from every start iff every class has a route of sure pushes to the goal. At most (classes)*(longest sure route) pushes.
   Proof: candidates X (list of classes). Follow sure route of first candidate w. Blocked: w is out, others unmoved. Works: X -> m(X), not longer, w one step closer. Converse: adversary always blocks unsure pushes.
   Hush: fails. 6 states: classes 1,2 with places l0,l1. a: (1,l0)->g0,(1,l1)->g1,(2,l0)->(1,l0). b: (2,l0)->g0,(2,l1)->g1,(1,l0)->(2,l0). Each class has a sure exit, adversary turns 1 into 2 before a wrong push. So feeling matters once parts are loose, in contrast to calm boxes.
   Smallest failure: 3 states, one push (pin up/down, goal). With 2 states and visible goal, drift is trivial.
   Two exits, one loose part: one exit always open, never gets out.
   Outcome may depend on the loose place: EXPTIME-complete even with reversible pushes and drift an equivalence. Reduction: t -m-> (t,m) ~ (t,m,u), u in T(t,m) -go-> (u,tag) ~ u; undrifted states go to goals.
2. Fair chance. E <= sum_{j=1..D} p^-j, p = least chance to get one step closer; d pushes no traps: d+...+d^D, equality for the staircase.
   Reversible and pushes paired with their reversals (back injective), n nongoal states: E <= d n(n+1)/2, equality for a line; from distance D: d(nD - D(D-1)/2). Proof by level cuts: flow out of top set U is d|U|.
   Chinese rings with k rings are a line of 2^k states: d=k gives k 2^(k-1)(2^k-1), best for k two-place parts.
   Without pairing (two ways down, one way up) exponential although reversible: 3(2^(n+1)-2-n).
   Fair drift with doubly stochastic chances: E <= N sum 1/Q(u_i,u_i+1) along a path from goal back to start. Biased drift (pins that fall) exponential.
   Jiggling: with feel, repeat blocked push r=ceil(ln(2L)/q) times.
3. Tilting: settle map constant on classes gives calm box. Sign patterns: one tilt serves push with needs p_i on channels e_i iff 0 not in conv(p_i e_i) (Gordan). k channels in space: at most k^2-k+2 patterns. Two opposite tilts enough if every push is held by one part. Two parallel channels with opposite needs: no tilt, spin works.
4. blind_strategy: programs as pushes are sure for every class = reading. Shake after every push: only sure pushes count. NJ = push works if SOME place allows it; strict = ALL places; fair: patience reaches NJ.
   Calm spell: a list that wins from everywhere, repeated, wins once 2L-1 pushes in a row are calm.
