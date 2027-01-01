"""OpenSCAD stock with rhombic dodecahedral chambers. All lengths are in mm.

The functions return text only. Slabs share coordinates. Plates face print-up.
The caller supplies the bead. No clearance compensation or fasteners are added.
"""
from json import dumps
from sys import float_info


# Vertices at scale B/2. OpenSCAD uses clockwise faces seen from outside.
_POINTS = [
    [2, 0, 0], [-2, 0, 0], [0, 2, 0], [0, -2, 0], [0, 0, 2], [0, 0, -2],
    [1, 1, 1], [1, 1, -1], [1, -1, 1], [1, -1, -1],
    [-1, 1, 1], [-1, 1, -1], [-1, -1, 1], [-1, -1, -1],
]
_FACES = [
    [0, 6, 2, 7], [0, 9, 3, 8], [0, 8, 4, 6], [0, 7, 5, 9],
    [1, 11, 2, 10], [1, 12, 3, 13], [1, 10, 4, 12], [1, 13, 5, 11],
    [2, 6, 4, 10], [2, 11, 5, 7], [3, 12, 4, 8], [3, 9, 5, 13],
]
_AXES = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def scad(cells, *, pitch, B, a, r, wall, slab=None, plate=None):
    """Return solid stock minus every chamber and face-neighbor passage.

    Cells are integer triples. A room at the origin obeys |x|+|y| <= B
    and its other two coordinate permutations. Square tubes have half-width
    a. The bead radius r checks the ideal geometry. With m distinct occupied
    Z levels, slab=0..m selects one of m+1 sections cut at those levels,
    bottom to top. Alternatively plate=0..2m-1 cuts also at midplanes
    and rotates the chosen half so its chamber equators face upward.
    The default emits the whole closed stock.
    """
    if any(type(v) not in (int, float) or not 0 < v <= float_info.max
           for v in (pitch, B, a, r, wall)):
        raise ValueError("All dimensions must be finite positive numbers")
    if not (pitch > 2*B+2*r and B > 2*a+2*r and a > r):
        raise ValueError("Require pitch > 2B + 2r, B > 2a + 2r and a > r")
    grid = set()
    try:
        for p in map(tuple, cells):
            if len(p) != 3 or any(type(x) is not int for x in p):
                raise ValueError("Cells must be integer triples")
            grid.add(p)
    except TypeError as error:
        raise ValueError("Expected an iterable of integer triples") from error
    if not grid:
        raise ValueError("Need at least one cell")
    lo = list(map(min, zip(*grid)))
    hi = list(map(max, zip(*grid)))
    base = top = 1
    levels = sorted({p[2] for p in grid})
    orient = ""
    if plate is not None:
        if slab is not None:
            raise ValueError("Select either an assembly slab or an oriented plate")
        if type(plate) is not int or not 0 <= plate < 2*len(levels):
            raise ValueError(f"Expected plate 0 through {2*len(levels)-1}")
        slab = (plate+1)//2
    if slab is not None:
        if type(slab) is not int or not 0 <= slab <= len(levels):
            raise ValueError(f"Expected slab 0 through {len(levels)}")
        if slab:
            lo[2], base = levels[slab-1], 0
        if slab < len(levels):
            hi[2], top = levels[slab], 0
        grid = {p for p in grid if lo[2] <= p[2] <= hi[2]}
    if plate is not None:
        if 0 < slab < len(levels):
            mid = (lo[2]+hi[2])/2
            if plate % 2:
                hi[2] = mid
            else:
                lo[2] = mid
        orient = ("translate([-low[0],high[1],high[2]]) rotate([180,0,0])"
                  if plate % 2 else "translate(-low)")
    rooms = sorted(grid)
    links = [(p, e) for p in rooms for e in _AXES
             if tuple(x+d for x, d in zip(p, e)) in grid]
    # Trim both tube ends by B/2. Their entire end squares remain strictly
    # inside the rooms (B/2 + a < B), avoiding coincident tube end faces.
    return f"""// Millimetres. {len(rooms)} chambers, {len(links)} links in this section.
// {len(levels)+1} assembly slabs, {2*len(levels)} print plates, both zero-based.
// Output: {f"plate {plate}" if plate is not None else "whole" if slab is None else f"slab {slab}"}.
P = {pitch};
B = {B};
a = {a};
r = {r};
wall = {wall};
assert(P > 2*B+2*r && B > 2*a+2*r && a > r && r > 0 && wall > 0);
low = P*{lo} - (B+wall)*[1, 1, {base}];
high = P*{hi} + (B+wall)*[1, 1, {top}];
rooms = {dumps(rooms)};
links = {dumps(links)};
module chamber() {{
    scale([B/2, B/2, B/2])
        polyhedron(points={_POINTS}, faces={_FACES}, convexity=1);
}}
{orient}
difference() {{
    translate(low) cube(high-low);
    for (p = rooms) translate(P*p) chamber();
    for (link = links) let (p = link[0], e = link[1])
        translate(P*(p + e/2))
            cube([2*a, 2*a, 2*a] + (P-B-2*a)*e, center=true);
}}
"""


def example(*, slab=None):
    """Five-pad tournament. Pads are comments in grid units, never extra cuts."""
    if __package__:
        from .test_tilt_three import compile_three
    else:
        from test_tilt_three import compile_three
    rows = [[(i+1) % 5, (i+2) % 5] for i in range(5)]
    cells, pads, _ = compile_three(rows)
    return f"// Pads at P times {dumps(pads)}\n" + scad(
        cells, pitch=10, B=4, a=1.25, r=0.5, wall=1, slab=slab)
