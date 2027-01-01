"""Moving contact geometry for one-, two- and three-way triangular selectors.

Each signed input names a bar. Positive requires high, negative requires low.
Ports expressed in mm. Kinematic contacts only, no guides or mesh export.
"""
import argparse
import json
from pathlib import Path

# For a tip of side 1, these footprints give strict lateral overlap exactly
# when the corresponding barycentric coordinate exceeds 1/4.
PADS = (
    ((-1,-1),(6,-1),(-1,6)),
    ((2.5,-1),(9,-1),(9,9),(2.5,9)),
    ((-1,2.5),(9,2.5),(9,9),(-1,9)),
)
SEATS = ((0,0),(8,0),(0,8))
EXAMPLE = {"bars":4, "plates":[[1,2,-3],[1,-2,3],[-1,2,4],[-2,3,-4]],
           "route":[0,8,9,13,15,7,3]}


def validate(data):
    n = data["bars"]
    plates = data["plates"]
    if type(n) is not int or n < 1 or not isinstance(plates, list):
        raise ValueError("Expected a positive bar count and a list of plates.")
    for tests in plates:
        if (not isinstance(tests,list) or not 1<=len(tests)<=3 or
                any(type(i) is not int or not 1<=abs(i)<=n for i in tests) or
                len(set(map(abs,tests))) != len(tests)):
            raise ValueError("Use 1 to 3 different signed bar numbers per plate.")
    return n, plates


def geometry(data):
    n, plates = validate(data)
    pads, selectors = [], []
    for col, tests in enumerate(plates):
        x = 16*col
        tips = []
        for k, lit in enumerate(tests):
            y = 16*(abs(lit)-1)
            tips.append(dict(center=[x,y], side=1, z=[0.5,15] if lit>0 else [-15,-0.5]))
            pads.append(dict(bar=abs(lit),plate=col+1,xy=[[x+u,y+v] for u,v in PADS[k]],
                             z_at_low=[1,20] if lit>0 else [-44,-25]))
        selectors.append(dict(plate=col+1, translation_hull=SEATS[:len(tests)],
                              spine_x=[x-1,x+1],spine_y=[-1,16*(n-1)+1],
                              spine_z=[-0.5,0.5],tips=tips))
    return dict(units="mm",bar_count=n,bar_pitch=16,plate_pitch=16,stroke=24,
                carrier_z_at_low=[[20,21],[-45,-44]],carrier_local_y=[-1,9],
                selectors=selectors,pads=pads)


def true_corners(word, tests):
    return {k for k,lit in enumerate(tests)
            if bool(word & (1<<(abs(lit)-1))) == (lit>0)}


def lift(data):
    """Connect the indicated registered positions with explicit straight strokes."""
    n,plates = validate(data)
    route = data["route"]
    if (not isinstance(route,list) or not route or any(
            type(w)!=int or w<0 or w.bit_length()>n for w in route)):
        raise ValueError("Provide a nonempty list of nonnegative in-range states.")
    choices = [true_corners(route[0],row) for row in plates]
    if not all(choices):
        raise ValueError("Illegal first position.")
    pos = list(map(min,choices))
    result = dict(first=route[0],initial_xy=[SEATS[k] for k in pos],moves=[])
    for a,b in zip(route,route[1:]):
        if (a^b).bit_count()!=1:
            raise ValueError("A stroke moves exactly one bar.")
        for i,row in enumerate(plates):
            fixed = true_corners(a,row) & true_corners(b,row)
            if not fixed:
                raise ValueError("The indicated stroke would hit a pad.")
            if pos[i] not in fixed:
                pos[i]=min(fixed)
                result["moves"].append(dict(plate=i+1,xy=SEATS[pos[i]]))
        result["moves"].append(dict(bar=(a^b).bit_length(),height=24 if b>a else 0))
    return result


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("instance",nargs="?",type=Path)
    p.add_argument("--mode",choices=("input","layout","moves"),default="layout")
    args=p.parse_args()
    try:
        data=json.loads(args.instance.read_text(encoding="utf8")) if args.instance else EXAMPLE
        validate(data)
        print(json.dumps(data if args.mode=="input" else
                         geometry(data) if args.mode=="layout" else lift(data),indent=2))
    except (TypeError,KeyError,OSError,ValueError) as e:
        p.error(str(e))


if __name__=="__main__":
    main()
