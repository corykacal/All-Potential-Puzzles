"""Handoff. Synthesize and audit a shared four-slider cam and gate puzzle.

No files are written. The mechanism uses the upper rotor contacts from Cam
Bank plus a vertical sliding rail in a separate column. See research/departure/handoff.md.
"""
import argparse
from collections import deque
from itertools import product
import json

if __package__:
    from .cam_bank import DEMO, geometry, lift
else:
    from cam_bank import DEMO, geometry, lift

GATES = {2:[(0,1),(1,3)], 4:[(1,1),(1,3)]}
NAMES = ("A","B","C","D","G2","G4")
START, GOAL = (0,0), (3,4)


def design():
    out = geometry(DEMO)
    extra=[]
    probes=[]
    for row, addresses in GATES.items():
        y = (row-1)*out["slider_pitch"]
        probes.append(dict(row=row,center_at_zero=[256,y-2,-2.5],size=[18,0.75,3]))
        for bit,stop in addresses:
            extra.append(dict(slider=row,center_at_zero=[256-24*bit,y-2+stop,-4],size=[18,0.75,4]))
    out["gate_rail"]=dict(axis="y",travel=4,probes=probes,studs=extra)
    return out


def violations(word, stop):
    failed=set()
    for name,triple in zip(NAMES,DEMO["shafts"]):
        if not any(bool(word & (1<<(abs(lit)-1)))==(lit>0) for lit in triple):
            failed.add(name)
    for row,addresses in GATES.items():
        if ((word>>(row-1))&1,stop) in addresses:
            failed.add("G"+str(row))
    return failed


def search(omit=()):
    allowed={(v,j) for v,j in product(range(16),range(5)) if not violations(v,j).difference(omit)}
    todo=deque([START])
    d,ways,via={START:0},{START:1},{}
    while todo:
        u=todo.popleft()
        x,y=u
        for v in [(x^k,y) for k in (1,2,4,8)]+[(x,y-1),(x,y+1)]:
            if v not in allowed:
                continue
            if v not in d:
                todo.append(v)
                d[v],ways[v],via[v]=d[u]+1,0,u
            if d[v]==d[u]+1:
                ways[v]+=ways[u]
    route=[GOAL]
    while route[-1]!=START:
        route.append(via[route[-1]])
    return dict(distance=d[GOAL],shortest=ways[GOAL],legal=len(allowed),
                reachable=len(d),route=list(reversed(route)))


def moves():
    route=search()["route"]
    words=[route[0][0]]+[v for (u,_),(v,_) in zip(route,route[1:]) if u!=v]
    program=lift(dict(DEMO,path=words))
    changes=iter(program["moves"])
    schedule=[]
    for (a,i),(b,j) in zip(route,route[1:]):
        if a==b:
            schedule.append(dict(rail_mm=j-i))
        else:
            for event in changes:
                schedule.append(event)
                if "slider" in event:
                    break
    return dict(program,initial_rail_mm=0,moves=schedule)


def audit():
    baseline=search()
    singles={name:search([name])["distance"] for name in NAMES}
    return dict(baseline=baseline,without_one=singles,without_cams=search(NAMES[:4])["distance"],
                without_gates=search(NAMES[4:])["distance"],without_both=search(NAMES)["distance"])


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",nargs="?",default="audit",choices=("audit","layout","moves"))
    args=parser.parse_args()
    print(json.dumps({"audit":audit,"layout":design,"moves":moves}[args.mode](),indent=2))
