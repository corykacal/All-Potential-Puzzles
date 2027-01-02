# fork_bound_b progress (pointed cost two, does one extra order always suffice?)

Setting. P finite order, Q = plane (two lists) extending P and keeping every old interval. Look for a third list L extending P with
constants c(x,y) in M(y) (starts of y) on the new arrows of R = Q and L, such that c(x,y)=c(z,y) if z->y new, c(x,y)=c(x,z) if z->y old, x->z new.
Such an L gives three limits for every diagram (also with empty stages, by restriction to up-sets).

Computed so far
* SAT with Q FIXED: on all 213 annealed 20-stage planes of the companion note an L exists (fx.py). So stronger conjecture: every plane Q has a third list L.
* Recipe "total order sigma on starts, rank by sigma-first start, constant = sigma-last start of y not after it" worked on all of them too for some sigma.
* Explicit recipe ("left rule"): constant = last start of y left of x, else first start of y. L must extend P and satisfy the edges E', I, II (lr2.py).
  Worked on 10000 random planes of 8..22 stages and all annealed ones, BUT a hand-made 11-stage plane (cx1.py) gives a cycle. L still exists there.

Lemma F1. If m0 <_Q m are both minimal in P and y >=_P m0 then y is not >=_Q m (else m is in the old interval [m0,y]).
