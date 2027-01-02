"""Referee R4. Dimension four against bridge_atlas.md condition 4, dimensions five and six against D2 Theorem 1,
invariance of (*) under subdivision, and the suspension family of Corollary 4."""
import random, sys, time
from D1_review_R4_compare import *

def product_cx(A, B):
    A, B = ints(A)[0], ints(B)[0]; return ints(staircase(A, B))[0]
def cp2():
    """Kuehnel's nine-vertex complex projective plane (Kuehnel-Banchoff): orbit of two facets."""
    gens = [lambda v: {1:2,2:3,3:1,4:5,5:6,6:4,7:8,8:9,9:7}[v], lambda v: {1:4,4:7,7:1,2:5,5:8,8:2,3:6,6:9,9:3}[v], lambda v: {1:1,2:2,3:3,4:5,5:6,6:4,7:9,9:8,8:7}[v]]
    F = {fs([1,2,4,5,6]), fs([1,2,4,5,9])}
    while True:
        G = F | {fs(g(v) for v in f) for f in F for g in gens}
        if G == F: return list(F)
        F = G
t0 = time.time(); rng = random.Random(7)
def say(*a): print(*a, f"[{time.time()-t0:.0f}s]", flush=True)
if "4" in sys.argv[1:]:
    say("d=4: criterion (*) against bridge_atlas condition 4 (edge-path group of the tip-free part)")
    XX = double_susp_rp2(); C3 = circle(3)
    ex = {
     "boundary of 5-simplex": sphere(4), "4-simplex": simplex(4),
     "cone S3": cone(sphere(3)), "cone RP3": cone(rp3()), "cone L(3,1)": cone(lens(3, 1)), "cone L(5,2)": cone(lens(5, 2)),
     "suspension L(5,2)": suspension(lens(5, 2)),
     "suspension T3": suspension(torus3()), "cone S2xS1": cone(staircase(sphere(2), sphere(1))),
     "double suspension RP2 = RP2*circle": suspension(susp_rp2()[0]), "RP2*circle(5)": rp2_join_circle(5)[0],
     "double suspension T2": suspension(suspension(torus7())),
     "cone on susp RP2": cone(susp_rp2()[0]), "cone on (susp RP2)#(susp RP2)": cone(XX), "susp of (susp RP2)#(susp RP2)": suspension(XX),
     "cone on RP3#RP3": cone(connected_sum(rp3(), rp3())), "cone on RP3#L(3,1)": cone(connected_sum(rp3(), lens(3, 1))),
     "cone on (susp RP2)#RP3": cone(connected_sum(susp_rp2()[0], rp3(), susp_rp2()[1])),
     "cone on (susp RP2)#S3": cone(connected_sum(susp_rp2()[0], sphere(3), susp_rp2()[1])),
     "cone on S2 x arc (shell)": cone(product_cx(sphere(2), arc(2))), "cone on RP2 x arc": cone(product_cx(rp2(), arc(2))),
     "cone on T2 x arc": cone(product_cx(torus7(), arc(2))), "cone on solid torus": cone(product_cx(cone(circle(3)), C3)),
     "(cone RP2) x arc": product_cx(cone(rp2()), arc(1)), "(cone RP2) x circle": product_cx(cone(rp2()), C3),
     "(susp RP2) x circle": product_cx(susp_rp2()[0], C3), "cone on (cone RP2) x circle": None,
     "(cone T2) x arc": product_cx(cone(torus7()), arc(1)), "S2xS2": product_cx(sphere(2), sphere(2)), "T2 x RP2": product_cx(torus7(), rp2()),
    }
    agree = pos = 0
    for name, K in ex.items():
        if K is None: continue
        a = star(K); b = bridge4(K); agree += a[0] is b[0]; pos += a[0] is True
        say(f"   {name:36s} f={fvec(K)} (*): {a[0]}  repo: {b[0]}  {a[1]}"); assert a[0] is b[0] and a[0] is not None
    say(f"   {agree} agree, {pos} positive")
if "sub" in sys.argv[1:]:
    say("invariance under random stellar subdivisions")
    XX = double_susp_rp2(); base = {"cone RP2": cone(rp2()), "susp T2": suspension(torus7()), "cone annulus": cone(annulus()),
      "RP2*circle": rp2_join_circle(3)[0], "double susp T2": suspension(suspension(torus7())), "cone XX": cone(XX),
      "cone RP2 x arc": cone(product_cx(rp2(), arc(1))), "RP2*RP2": join(rp2(), rp2()), "cone susp susp RP2": cone(rp2_join_circle(3)[0])}
    for name, K in base.items():
        v0 = star(K)[0]; n = 0
        for trial in range(3):
            F = K
            for step in range(2):
                f = rng.choice(F); s = fs(rng.sample(sorted(f), rng.randint(2, len(f)))); F = stellar(F, s, max(map(max, F))+1)
            v = star(F)[0]; n += 1; assert v is v0, (name, v, v0)
        say(f"   {name:20s} (*)={v0} unchanged in {n} subdivisions")
if "5" in sys.argv[1:]:
    say("d=5,6: criterion (*) and D2 Theorem 1(a),(b) with T empty, T=L^(l-3) and two random T per face")
    R, s = rp2_join_circle(3)
    ex = [("RP2*RP2 (d=5)", join(rp2(), rp2()), 1), ("cone on RP2*circle", cone(R), 1), ("T2*RP2 (d=5)", join(torus7(), rp2()), 1),
          ("cone CP2_9", cone(cp2()), 1), ("cone S2xS2", cone(product_cx(sphere(2), sphere(2))), 1),
          ("cone S3xS1", cone(product_cx(sphere(3), circle(3))), 1), ("susp^2 L(3,1) = L(3,1)*circle", suspension(suspension(lens(3, 1))), 0),
          ("cone on (RP2*circle)#(RP2*circle)", cone(double_rp2_join_circle()), 1),
          ("cone on (RP2*circle)#S4", cone(connected_sum(R, sphere(4), s)), 1),
          ("cone on (susp RP3)#(susp RP3)", None, 0), ("susp RP2xRP2", suspension(product_cx(rp2(), rp2())), 0),
          ("cone on S2 x D2", cone(product_cx(sphere(2), simplex(2))), 1), ("cone on circle x D3", cone(product_cx(circle(3), simplex(3))), 1),
          ("cone on RP2*RP2 (d=6)", cone(join(rp2(), rp2())), 0), ("RP2*(susp RP2) (d=6)", join(rp2(), susp_rp2()[0]), 0)]
    for name, K, deep in ex:
        if K is None: continue
        a = star(K); b = d2_test(K, rng, 4) if deep else ("-", 0)
        say(f"   {name:36s} facets={len(K)} (*): {a[0]}  D2: {b[0]} ({b[1]} groups)  {a[1]}")
        assert a[0] is not None
        if deep: assert b[0] is a[0], "D2 necessary test and (*) differ"
if "susp" in sys.argv[1:]:
    say("Corollary 4: suspension of a closed 4-manifold, all links except the two poles")
    for name, M, want in [("S4", sphere(4), True), ("CP2_9", cp2(), True), ("S2xS2", product_cx(sphere(2), sphere(2)), True),
                          ("S3xS1", product_cx(sphere(3), circle(3)), False), ("RP2xRP2", product_cx(rp2(), rp2()), True), ("T2xRP2", product_cx(torus7(), rp2()), False)]:
        K = suspension(M); a = star(K); conn, n, rel = regular_group(M); g = finite(n, rel)
        n2 = order_group(M)[1:]; g2 = finite(*n2) if len(M) < 700 else ("-",)
        say(f"   susp {name:8s} facets(M)={len(M)} (*): {a[0]} wanted {want}; pi_1(M minus 1-skeleton): {g[1]}; pi_1(M): {g2}")
        assert a[0] is want and (g2[0] == "-" or g2 == g)
