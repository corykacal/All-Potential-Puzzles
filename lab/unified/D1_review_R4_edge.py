"""Referee R4. Edge cases of criterion (*) in dimensions zero to six: interacting links at an edge, D2's family, products."""
import sys; sys.argv = ['x']
from D1_review_R4_high import *
XX=double_susp_rp2(); R,s=rp2_join_circle(3)
def rep(name,K,want=None):
    a=star(K); say(f"{name:52s} d={dim(K)} facets={len(K)} (*): {a[0]} {a[1]}"); assert want is None or a[0] is want
rep("arc * ((susp RP2)#(susp RP2))  [edge with interacting link]", join(arc(1),XX), False)
rep("arc * (susp RP2)", join(arc(1),susp_rp2()[0]), True)
rep("D2 family: susp^2 CP2_9", suspension(suspension(cp2())), True)
rep("D2 family: susp^2 (S3xS1)", suspension(suspension(product_cx(sphere(3),circle(3)))), False)
rep("susp^2 (S2xS2)", suspension(suspension(product_cx(sphere(2),sphere(2)))), True)
rep("cone circle (dimension-one link, pi_1=Z allowed)", cone(circle(5)), True)
rep("cone on 3 points", cone(points(3)), False)
rep("(cone RP2) x (cone RP2)", product_cx(cone(rp2()),cone(rp2())), True)
rep("(cone RP2) x S2", product_cx(cone(rp2()),sphere(2)), True)
rep("(cone T2) x S2", product_cx(cone(torus7()),sphere(2)), False)
rep("point", [fs([0])], True)
