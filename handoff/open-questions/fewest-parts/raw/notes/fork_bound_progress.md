# fork_bound: working notes (not finished)

Target: an order P with pointed cost r(P)=2 and unpointed cost 4.

## Restated
- r(P): least k such that k linear extensions of P intersect in an order Q with every old interval [a,b]_P unchanged.
- unpointed cost u(P): worst case over diagrams of nonempty complexes of the least dim Q, Q an extension of P to which the diagram extends.
- u(P) <= dim P, r(P) <= u(P). So a candidate needs r(P)=2 and dim P >= 4, and not all minima pairwise bounded above (else Lean theorem gives 3).
- Sufficient test used ("constant test"): each new arrow x->y gets a minimal stage c(x,y) <=_P y with, for x<z<y in Q and x->y new:
  c(x,y)=c(z,y) if z->y new, c(x,y)=c(x,z) if z->y old. Passing implies every diagram extends to Q.

## Written lemma (simple forks never force the fourth limit)
Q planar, interval preserving. Let L list the stages of P greedily, always taking the available stage of greatest first coordinate. In Q∩L
every surviving new x->y has an ancestor w <=_P y, upper-left of x (w1<x1, w2>x2).
 Proof: when x was taken y was not available or had smaller first coordinate; y1>x1, so some w<=_P y was available and not taken, w1<x1. If w2<=x2 then
 w<=_Q x<=_Q y with w<=_P y, so x is in the old interval and x->y is old.
Consequence: if x->y-, x->y+ both survive and y-,y+ <=_P z (y- upper-left of y+) then w+ <=_Q y- <=_P z and w+ <=_P z, so w+ <=_P y-:
both arrivals share the ancestor w+, their images at z meet. So a single fork with disjoint images is always cut by the third order.

## Computed
- SAT for "k orders pass the constant test" reproduces twelve-stage order: dim 3, r=2, constant test fails at 2, passes at 3.
- random and annealed interval-preserving suborders of planes, 12 to 23 stages (about 10,500 random): all have dim P <= 3. Random search is too easy; need dim >= 4 core.
