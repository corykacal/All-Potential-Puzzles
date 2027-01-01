"""Exchange. One clamped handle, six scored bars, three different puzzles.

Outputs ideal guided contact geometry, demonstrations and an independent
finite route table. All changes other than bar numbers 1..6 are unscored.
"""
import argparse
from collections import deque
from itertools import combinations
import json

if __package__:
    from . import triangle_selector as selector
    from .face_lift import split_rules, route_with_aux
else:
    import triangle_selector as selector
    from face_lift import split_rules, route_with_aux

MODES = {"bridge":0, "shell":12, "open":24}
A,B = (1,2,3),(4,5,6)
START,GOAL=7,56
# Each demo uses all six visible toggles exactly once.
DEMOS={"bridge":(1,2,4,3,5,6), "shell":(4,1,5,2,6,3), "open":(4,5,6,1,2,3)}


def build():
    # Bar addresses 7,8 share one crosshead. Tip heights distinguish the two bands.
    # 9 and 10 are conditional flags for multiple active vertices on each side.
    rules=[list(range(1,7)),[8,-1,-2,-3,-4,-5,-6]]
    for source,other,flag in [(A,B,9),(B,A,10)]:
        rules.extend([-i,-j,flag] for i,j in combinations(source,2))
        rules.extend([-flag,7,-i] for i in other)
    return split_rules(10,rules)


def layout():
    model=selector.geometry(build()[0])
    model["coupled_rows"]=[7,8]
    model["clamp_heights"]=MODES
    model["visible_rows"]=list(range(1,7))
    for plate in model["selectors"]:
        for tip in plate["tips"]:
            row=1+tip["center"][1]//16
            if row in (7,8):
                tip["z"][1]=11 if row==7 else 17
    return model


def allowed(v,mode):
    if mode not in MODES or not 1<=v<=63:
        return False
    if mode=="bridge":
        return not (v&7 and v&56 and v.bit_count()>2)
    return mode=="open" or v!=63


def audit(mode):
    if mode not in MODES:
        raise ValueError("Unknown clamp.")
    states={v for v in range(1,64) if allowed(v,mode)}
    dist,ways,todo={START:0},{START:1},deque([START])
    while todo:
        u=todo.popleft()
        for i in range(6):
            v=u^(1<<i)
            if v not in states:
                continue
            if v not in dist:
                dist[v],ways[v]=dist[u]+1,0
                todo.append(v)
            if dist[v]==dist[u]+1:
                ways[v]+=ways[u]
    return dict(states=len(states),reachable=len(dist),distance=dist[GOAL],shortest=ways[GOAL])


def lift(mode,toggles):
    """Produce a continuous-stroke witness. The clamp is a fixed boundary condition."""
    board,chains=build()
    # Logical values of two tests of one physical height at thresholds 10 and 16.
    mode_bits=(64 if MODES[mode]>=10 else 0) | (128 if MODES[mode]>=16 else 0)
    v=START
    def flags(w):
        return ((256 if (w&7).bit_count()>=2 else 0) |
                (512 if (w&56).bit_count()>=2 else 0))
    state=v|mode_bits|flags(v)
    words=[state]
    for i in toggles:
        if type(i)!=int or not 1<=i<=6:
            raise ValueError("Toggle a bar numbered 1 through 6.")
        w=v^(1<<(i-1))
        if not allowed(w,mode):
            raise ValueError("Illegal visible transition.")
        # Raise a flag before the second one in its group. Clear after dropping it.
        changed=flags(v)^flags(w)
        if changed & flags(w):
            state ^= changed
            words.append(state)
        state ^= v^w
        words.append(state)
        if changed & flags(v):
            state ^= changed
            words.append(state)
        v=w
    board["route"]=route_with_aux(board,chains,words)
    program=selector.lift(board)
    first=program.pop("first")
    heights=[24*((first>>i)&1) for i in range(board["bars"])]
    heights[6:8]=[MODES[mode]]*2
    program.update(clamp=mode,initial_mm=heights,final_visible=v,
                   score=sum(1 for event in program["moves"] if event.get("bar",7)<=6))
    return program


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",nargs="?",default="audit",choices=["layout","audit",*MODES])
    parser.add_argument("--toggles",type=int,nargs="+",help="Replace the demonstration in a clamped mode")
    args=parser.parse_args()
    try:
        if args.toggles and args.mode not in MODES:
            parser.error("Select bridge, shell or open to supply toggles.")
        result=(layout() if args.mode=="layout" else
                {m:audit(m) for m in MODES} if args.mode=="audit" else
                lift(args.mode,args.toggles or DEMOS[args.mode]))
        print(json.dumps(result,indent=2))
    except ValueError as exc:
        parser.error(str(exc))
