"""Referee R4. Is L^(l-3) exactly the right skeleton? pi_1(|L| minus |L^(j)|) for j = l-4, l-3, l-2 (order-complex computation)."""
import sys; sys.argv = ['x']
from D1_review_R4_high import *
def skel(L, j): return {t for k in range(1, j+2) for t in faces(L, k)} if j >= 0 else set()
def run(name, L, want):
    l = dim(L); out = []
    for j in (l-4, l-3, l-2):
        conn, n, rel = order_group(L, skel(L, j)); n2, r2 = tietze(n, rel)
        ok, why = (False, f"free rank {abelian(n2, r2)[0]}") if n2 and abelian(n2, r2)[0] else finite(n2, r2)
        out.append(f"j={j}: {'finite' if ok else 'infinite' if ok is False else '?'} ({why})")
    print(f"{name:34s} l={l}  device on the cone: {want:4s} | " + " | ".join(out), flush=True)
run("S2", sphere(2), "yes"); run("RP2", rp2(), "yes"); run("T2", torus7(), "no")
run("S3", sphere(3), "yes"); run("susp RP2", susp_rp2()[0], "yes"); run("(susp RP2)#(susp RP2)", double_susp_rp2(), "no")
run("S4", sphere(4), "yes"); run("RP2*circle", rp2_join_circle(3)[0], "yes"); run("(RP2*circle)#(RP2*circle)", double_rp2_join_circle(), "no")
run("CP2_9", cp2(), "yes"); run("susp susp-sum: susp((sRP2)#(sRP2))", suspension(double_susp_rp2()), "no")
