"""Generate a cam and slider layout, or lift a known slider sequence.

Each shaft selects one of three signed slider conditions. Positive means
right, negative means left. This is a kinematic description in millimeters.
"""
import argparse
import json
from pathlib import Path

DEMO = {"sliders":4, "shafts":[[1,2,-3],[1,-2,3],[-1,2,4],[-2,3,-4]],
        "path":[0,8,9,13,15,7,3]}


def validate(data):
    n = data["sliders"]
    shafts = data["shafts"]
    if type(n)!=int or not 1<=n<=256 or not isinstance(shafts,list):
        raise ValueError("Choose 1 to 256 sliders and a list of shafts.")
    for triple in shafts:
        if (not isinstance(triple,list) or len(triple)!=3
                or any(type(lit)!=int or not 1<=abs(lit)<=n for lit in triple)
                or len(set(map(abs,triple)))!=3):
            raise ValueError("Each shaft needs three different signed slider IDs.")
    return n,shafts


def geometry(data):
    n, shafts=validate(data)
    cams, pads = [], []
    for col, literals in enumerate(shafts):
        x = col*64
        lobes=[]
        for k,lit in enumerate(literals):
            y=8*(abs(lit)-1)
            false_at=0 if lit>0 else 24
            pads.append(dict(slider=abs(lit),shaft=col+1,
                             center_at_zero=[x-false_at,y,-3.75],size=[34,4,4.5]))
            lobes.append(dict(y=y,down_degrees=k*120))
        cams.append(dict(shaft=col+1,x=x,z=0,lobes=lobes))
    return dict(units="mm",slider_count=n,slider_pitch=8,stroke=24,
                base_top=-6,shaft_radius=0.5,lobe_center_radius=4,
                lobe_tube_radius=0.5,shafts=cams,pads=pads)


def witnesses(state,triple):
    return {j for j,lit in enumerate(triple)
            if bool((state>>(abs(lit)-1))&1)==(lit>0)}


def lift(data):
    """A deterministic sequence of short shaft turns and full slider strokes."""
    n, shafts=validate(data)
    path=data["path"]
    if (not isinstance(path,list) or not path or
            any(type(v)!=int or not 0<=v<1<<n for v in path)):
        raise ValueError("Provide a nonempty path of in-range slider states.")
    if any(not witnesses(path[0],t) for t in shafts):
        raise ValueError("The start has no safe detent on some shaft.")
    pos=[min(witnesses(path[0],t)) for t in shafts]
    result=dict(initial_mm=[24*((path[0]>>i)&1) for i in range(n)],
                initial_degrees=[120*j for j in pos],moves=[])
    for a,b in zip(path,path[1:]):
        bit=a^b
        if bit.bit_count()!=1:
            raise ValueError("Each step must change one slider.")
        for k,t in enumerate(shafts):
            common=witnesses(a,t)&witnesses(b,t)
            if not common:
                raise ValueError("A shaft has no unchanged true condition for the stroke.")
            if pos[k] not in common:
                to=min(common)
                turn=120 if (to-pos[k])%3==1 else -120
                result["moves"].append(dict(shaft=k+1,turn_degrees=turn))
                pos[k]=to
        result["moves"].append(dict(slider=bit.bit_length(),shift_mm=24 if b&bit else -24))
    return result


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input",nargs="?",type=Path,help="JSON with sliders, shafts and optional path")
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument("--moves",action="store_true")
    mode.add_argument("--example",action="store_true")
    args=parser.parse_args()
    try:
        data=json.loads(args.input.read_text(encoding="utf-8")) if args.input else DEMO
        print(json.dumps(data if args.example else lift(data) if args.moves else geometry(data),indent=2))
    except (OSError,ValueError,KeyError,TypeError) as exc:
        parser.error(str(exc))
