"""Orthogonal slider puzzles with interval-shaped forbidden contacts.

Each crosspoint takes one table of forbidden pairs. Coordinates are integer
detents. In travel mode a tick is 1/q detent, with contact half-width p/q.
The output is a kinematic layout, not a meshed housing.
"""
import argparse
from fractions import Fraction
from heapq import heappop, heappush
import json
from math import prod
from pathlib import Path

DEMO = dict(sizes=[5,5,5,5], rows=2, start=[1,4,3,0], goal=[2,1,2,1],
            crossings=[[r,c,[[int(t[0]),int(t[1])] for t in pairs.split()]]
                      for r,c,pairs in [
                          (0,0,"02 14 20 23 24 30 34 42"),
                          (0,1,"00 03 22 23 24 31 43"),
                          (1,0,"03 04 11 21 22 23 31 42"),
                          (1,1,"00 01 10 12 13 23 31 41")]])


def validate(data):
    dims = data["sizes"]
    rows = data["rows"]
    if (not isinstance(dims,list) or any(type(n)!=int or n<1 for n in dims)
            or type(rows)!=int or not 0<rows<len(dims)):
        raise ValueError("Expected positive sizes with both orientations.")
    for name in ("start","goal"):
        point = data[name]
        if len(point)!=len(dims) or any(type(x)!=int or not 0<=x<n for x,n in zip(point,dims)):
            raise ValueError("Invalid endpoint.")
    seen = set()
    for row,col,pairs in data["crossings"]:
        if not (type(row)==type(col)==int and 0<=row<rows and 0<=col<len(dims)-rows):
            raise ValueError("Crossing outside the array.")
        if (row,col) in seen:
            raise ValueError("Merge duplicate crossings.")
        seen.add((row,col))
        for i,j in pairs:
            if not (type(i)==type(j)==int and 0<=i<dims[row] and 0<=j<dims[col+rows]):
                raise ValueError("Forbidden address outside travel.")
        if len(set(map(tuple,pairs)))!=len(pairs):
            raise ValueError("Duplicate forbidden address.")
    return dims, rows


def layout(data):
    """Bump centres at zero displacement. Positive axes right and down."""
    dims, rows = validate(data)
    stride = 2*max(dims)+2
    tiles = []
    for r,c,pairs in data["crossings"]:
        x,y=c*stride,r*stride
        tiles.append(dict(row=r,column=c,upper_probe=[x,y],
                          lower_studs=[[x-i,y+j] for i,j in pairs]))
    return dict(row_count=rows,travel=[n-1 for n in dims],stride=stride,
                stud_side="3/4",probe_side="3/4",unit="detent pitch",fields=tiles)


def solve(data, travel=None, limit=250_000):
    """Shortest paths in the registered graph or exact contact-coordinate grid."""
    dims, rows = validate(data)
    width = Fraction("3/4" if travel is None else travel)
    p,q = width.numerator,width.denominator
    if not q<2*p<2*q:
        raise ValueError("Use an overlap half-width strictly between 1/2 and 1.")
    if prod(dims)>limit or (travel is not None and prod(3*n-2 for n in dims)>limit):
        raise ValueError("Grid limit exceeded. No shortest path certified.")
    grid = []
    for n in dims:
        levels = set(range(0,n*q,q))
        if travel is not None:
            levels |= {i*q+e for i in range(n-1) for e in (q-p,p)}
        grid.append(sorted(levels))
    steps = []
    for levels in grid:
        steps.append({u:levels[max(i-1,0):i]+levels[i+1:i+2] for i,u in enumerate(levels)})
    forbidden = []
    for r,c,pairs in data["crossings"]:
        for i,j in pairs:
            forbidden.append((r,rows+c,i*q,j*q))

    def free(a):
        return not any(abs(a[r]-i)<p and abs(a[c]-j)<p for r,c,i,j in forbidden)

    start,goal = (tuple(x*q for x in data[name]) for name in ("start","goal"))
    if not free(start) or not free(goal):
        raise ValueError("Endpoints must be legal.")
    dist, count, parent = {start:0},{start:1},{}
    queue = [(0,start)]
    while queue:
        d,a = heappop(queue)
        if d!=dist[a]:
            continue
        for i,here in enumerate(a):
            for there in steps[i][here]:
                b = a[:i]+(there,)+a[i+1:]
                nd = d+abs(there-here)
                if b in dist and nd > dist[b]:
                    continue
                if b not in dist and not free(b):
                    continue
                if b in dist and nd==dist[b]:
                    count[b] += count[a]
                else:
                    dist[b],count[b],parent[b] = nd,count[a],a
                    heappush(queue,(nd,b))
    result = dict(metric="unit moves" if travel is None else "summed travel",
                  reachable=len(dist), ticks_per_unit=q if travel is not None else 1,
                  distance=None, grid_paths=0, path=[])
    if goal in dist:
        path = [goal]
        while path[-1]!=start:
            path.append(parent[path[-1]])
        path.reverse()
        if travel is None:
            path = [[x//q for x in a] for a in path]
        result.update(distance=str(Fraction(dist[goal],q)), grid_paths=count[goal], path=path)
    return result


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("instance",nargs="?",type=Path,help="JSON input. Defaults to Crossbar 78.")
    mode=cli.add_mutually_exclusive_group()
    mode.add_argument("--layout",action="store_true",help="Emit field positions at zero travel")
    mode.add_argument("--input",action="store_true",help="Print reproducible input")
    mode.add_argument("--travel",metavar="RATIO",help="Exact summed travel at contact half-width p/q")
    mode.add_argument("--omit",type=int,help="Remove a zero-based crossing and solve again")
    args=cli.parse_args()
    try:
        data=json.loads(args.instance.read_text(encoding="utf-8")) if args.instance else DEMO
        validate(data)
        if args.omit is not None:
            if not 0<=args.omit<len(data["crossings"]):
                raise ValueError("Unknown crossing.")
            data=dict(data,crossings=[c for i,c in enumerate(data["crossings"]) if i!=args.omit])
        obj=data if args.input else layout(data) if args.layout else solve(data,args.travel)
        print(json.dumps(obj))
    except (OSError,ValueError,KeyError,TypeError,ZeroDivisionError) as exc:
        cli.error(str(exc))


if __name__=="__main__":
    main()
