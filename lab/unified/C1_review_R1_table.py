"""Referee R1. Consistency of  n <= 2(D+m)+1  (NOTE.md) and of the addendum's  n <= D+m-1  with the repository's
positive constructions.  Only constructions whose output contains a closed hyperbolic n-manifold (n>=2) as a homotopy
retract can contradict either bound; the others are listed with the reason why no such retract exists.
Run: python3 -I C1_review_R1_table.py
"""


def note(D, m):
    return 2 * (D + m) + 1


def sharp(D, m):
    return D + m - 1


print("Universal constructions: every finite complex of dimension n, so every closed hyperbolic n-manifold")
print(f"{'source':58s} {'n':>3s} {'D':>3s} {'m':>6s} {'note bound':>10s} {'D+m-1':>7s}")
rows = []
for n in (2, 3, 4, 7, 10, 20, 50):
    h = n + 1
    rows.append(("universal_layers.md, 2h(h-2)+5 readings, h=n+1", n, 3, 2 * h * (h - 2) + 5))
    rows.append(("universal_axes.md, 2h(h-1)+1 readings", n, 3, 2 * h * (h - 1) + 1))
    rows.append(("incidence_limits.md, 1+h^2(h-1) readings", n, 3, 1 + h * h * (h - 1)))
    rows.append(("universal_sublevels.md, chamber Susp|F|, one total score", n, n + 1, 1))
rows.append(("group_axes.md, nine readings (surface groups)", 2, 3, 9))
# filtration.md (rail and gate) also uses one score, but its outer region has one dimension per handle: D = 1 + #handles,
# which is at least n+3 for a closed n-manifold other than a sphere, so it is weaker as a test than universal_sublevels.
for r in rows:
    name, n, D, m = r
    ok = n <= note(D, m) and n <= sharp(D, m)
    print(f"{name:58s} {n:3d} {D:3d} {m:6d} {note(D, m):10d} {sharp(D, m):7d} {'' if ok else '  <-- CONTRADICTION'}")
    assert ok
for n in range(2, 2000):                       # all n, not only the printed ones
    h = n + 1
    assert n <= sharp(3, 2 * h * (h - 2) + 5) <= note(3, 2 * h * (h - 2) + 5)
    assert n <= sharp(n + 1, 1) <= note(n + 1, 1)

print("""
Constructions with a bounded number of meters and unbounded dimension (would contradict if hyperbolic):
  universal_axes.md   products of graphs, T^n          D=3 m=1  retract pi_1 lies in a product of free groups; commuting
                                                                projections force it into one factor, so it is free
  two_meter_sphere.md skeleta of simplices, spheres    D=3 m=2  skeleta of dimension >=2 are simply connected
  projection_surface.md spheres                        D=2 m=4  same
  roof_forests.md     wedges of infinitely many spheres D=3 m=1  pi_1 free
  single_meter.md     classification of components     D=3 m=1  no claim about hyperbolic types
  group_axes.md       every finitely presented group   D=3 m=9  solution space is a 2-complex: H^n(Gamma)->H^n is 0, n>=3""")
print("\nFirst excluded dimension in a 3D housing:")
print("  m        :", *[f"{m:4d}" for m in (0, 1, 2, 3, 5, 9, 11, 19)])
print("  NOTE.md  :", *[f"{note(3, m) + 1:4d}" for m in (0, 1, 2, 3, 5, 9, 11, 19)])
print("  addendum :", *[f"{sharp(3, m) + 1:4d}" for m in (0, 1, 2, 3, 5, 9, 11, 19)])
