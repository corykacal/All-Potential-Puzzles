# two_fit_b: progress (row "n bars for every rule on n switches")

Claim (draft, brute force so far agrees): **for every n >= 4 every rule A on n switches has an exact machine with n bars and no
hidden bar.** So there is no obstruction, the answer to "is there a rule on five switches that no five bars realize" is no.

Machine. Position of bar j = (belief t, lane i, step c). t is a setting with t_j = reading of j, all blocks with t_j=0 below the cut.
i in 0..n-1, c in 0..2n-1. Blocks of one belief are contiguous, lanes in order, steps in order. Mode m = 2n*i + c.
Even c "points" to bar (i + c/2) mod n. Odd c is a gap.
Two bars x,y at p=(t,m), q=(t',m') may stand together iff one of
 (near)   t,t' allowed, |m-m'| <= 1, and t = t', or t,t' differ in the single switch i, both modes in lane i and both c>0;
 (pointing) p points to y, t allowed, and y reads t_y  [if c>0]  or  t+e_y allowed [if c=0]; or the same with x,y exchanged.
Idea: move one bar x at a time while all others point to it. Hypercube has no triangle, so near beliefs are {s} or {s,s+e_i}.
n=3 fails: three bars can point in a ring. With a fourth bar that is impossible since pointing modes are 2 apart.
Checked from scratch by lab program (check.cpp): several rules for n=4,5.
Next: all 402 classes n=4, random n=5, written proof, Lean.
