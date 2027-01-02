import sys
s=open('rotation_carrier.md').read()
def r(a,b):
    global s
    assert s.count(a)==1,a; s=s.replace(a,b)
r("A closed walk with three different points and axis-parallel steps is collinear and has multiplier 1. So three openings need openings that are used at several places.","With at most three points there is no cycle at all and every multiplier is 1.")
r("loops ABCD and ABFG, slopes $a,b$ at A and B and $c,d,f,g$ at C, D, F, G.","loops ABCD and ABFG. Here $b,d,g$ are the absolute slopes at B, D, G and $a,c,f$ are the reciprocals of those at A, C, F.")
r("against a P with $\\eta=0.3$ and short edges, satisfies them for AC and AB but fails for CE, with difference 1.618 per crossing, and for BD, with 1.307.","against a P with $\\eta=0.3$ and short edges, fails for CE, with difference 1.618 per crossing, and for BD, with 1.307.")
r("They were the worst in every trial so far.","They had the largest excess in the trials so far.")
open('rotation_carrier.md','w').write(s)
# repairs in the original note
p=sys.argv[1]+'/research/travel/two_sliders.md'; s=open(p).read()
r("Status: theorem 1 for the version with maximum 100 is Lean-accepted for all closed routes with rational poses ([TwoSliders.lean](../../proofs/TwoSliders.lean)). Theorem 1 for the irrational version is written. Theorem 2 (one slider on the device with the larger bill) is written.",
"Status: for the version with maximum 100, the strict bound $P-Q<100n$ on all closed routes and the fact that 100 is approached are Lean-accepted, for rational poses ([TwoSliders.lean](../../proofs/TwoSliders.lean)). The rest of theorem 1 (the bound on $Q-P$, the passage to limits of all routes, the limiting bills and the whole irrational version) is reviewed. Theorem 2 (one slider on the device with the larger bill) is reviewed. The [second reading](two_sliders_review.md) lists what was checked.")
r("Here the six segments grow from six different corners of a rectangle.","Here the six segments grow from six different points, the corners of two squares with a common side.")
r("Indeed the corners of the rectangle from which the segments of Q grow have distance","Indeed the six points from which the segments of Q grow (reading 0) have distance")
r("The passage from laps to limits of all routes, the version $r=1$ and theorem 2 are not in Lean.","The bound $Q-P\\le88n$, the passage from laps to limits of all routes, the limiting bills, the version $r=1$ and theorem 2 are not in Lean.")
r("because walking a piece forth and back can lower the bill of P.","because walking a piece forth and back can lower the bill of P. A [device with five openings](rotation_carrier.md) whose own bill carries the irrational balance is a possible half of an example.")
open(p,'w').write(s)
p=sys.argv[1]+'/filing/two_sliders.md'; s=open(p).read()
r("with segments that grow from different corners of a rectangle.","with segments that grow from six different points, the corners of two squares with a common side.")
r("Lean checks a version with optimum exactly 100 on all laps.","Lean checks the strict bound and its approach for a version with optimum exactly 100 on all laps.")
open(p,'w').write(s)
