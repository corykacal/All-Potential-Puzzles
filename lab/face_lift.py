"""Compile nonempty faces into a physical bank of translating plates.

Pass either the 1-based edges of a graph or a list of forbidden groups.
Optional route is a list of active sets, one toggle apart. The compiler
adds the required auxiliary strokes and lifts the result to physical moves.
"""
import argparse
from itertools import combinations
import json
from pathlib import Path

if __package__:
    from . import triangle_selector as triangle
else:
    import triangle_selector as triangle


EXAMPLE = {"vertices":5, "edges":[[1,2],[2,3],[3,1],[3,4],[4,5]],
           "route":[[1],[1,3],[3],[3,4],[4],[4,5],[5]]}


def subset(ids,n):
    if (not isinstance(ids,list) or not ids or
            any(type(i)!=int or i<1 or i>n for i in ids) or len(set(ids))!=len(ids)):
        raise ValueError("Use nonempty subsets of distinct 1-based vertex numbers.")
    return tuple(sorted(ids))


def split_rules(n,rules):
    """Replace each long choice by consecutive choices linked by fresh bars."""
    plates, chains = [], []
    last=n
    for row in rules:
        if not row or len(set(map(abs,row)))!=len(row) or any(not 1<=abs(i)<=n for i in row):
            raise ValueError("Each test uses distinct principal bars.")
        if len(row)<=3:
            plates.append(list(row))
            continue
        groups = [row[:2]] + [[i] for i in row[2:-2]] + [row[-2:]]
        aux = list(range(last+1,last+len(groups)))
        last += len(aux)
        for k,g in enumerate(groups):
            before=[-aux[k-1]] if k else []
            after=[aux[k]] if k<len(aux) else []
            plates.append(before+list(g)+after)
        chains.append((groups,aux))
    return dict(bars=last,plates=plates),chains


def joint(groups, a, b):
    """Pick a cut at a group with a literal true at both ends of a stroke."""
    for k,g in enumerate(groups):
        if triangle.true_corners(a,g)&triangle.true_corners(b,g):
            return k
    raise ValueError("No unchanged witness for this step.")


def route_with_aux(program,chains,words):
    if not words:
        raise ValueError("Supply a nonempty route.")
    cuts = [joint(groups,words[0],words[0]) for groups,_ in chains]
    state = words[0]
    for cut,(_,aux) in zip(cuts,chains):
        for bar in aux[:cut]:
            state |= 1 << (bar-1)
    out=[state]
    if any(not triangle.true_corners(state,p) for p in program["plates"]):
        raise ValueError("Illegal start.")
    for a,b in zip(words,words[1:]):
        if (a^b).bit_count()!=1:
            raise ValueError("A visible step must add or remove exactly one vertex.")
        for i,(groups,aux) in enumerate(chains):
            k=cuts[i]
            # Keep the installed cut if it still covers this stroke.
            if triangle.true_corners(b,groups[k]):
                continue
            new=joint(groups,a,b)
            # Clear from left to right. Set from right to left.
            changed=aux[new:k] if new<k else reversed(aux[k:new])
            for bar in changed:
                state ^= 1<<(bar-1)
                out.append(state)
            cuts[i]=new
        state^=a^b
        if any(not triangle.true_corners(state,p) for p in program["plates"]):
            raise ValueError("Route visits an illegal face.")
        out.append(state)
    return out


def compile_bank(data, *, fill=False):
    if not isinstance(data,dict) or set(data)-{"vertices","edges","forbidden","route"}:
        raise ValueError("Unknown instance fields.")
    n=data["vertices"]
    if type(n)!=int or not 1<=n<=128:
        raise ValueError("This program supports 1 to 128 visible bars.")
    if ("edges" in data)==("forbidden" in data):
        raise ValueError("Supply either edges or forbidden groups.")
    if "edges" in data:
        edges={subset(edge,n) for edge in data["edges"]}
        if any(len(edge)!=2 for edge in edges):
            raise ValueError("Use simple graph edges.")
        bad=[pair for pair in combinations(range(1,n+1),2) if pair not in edges]
        if not fill:
            for triple in combinations(range(1,n+1),3):
                if all(pair in edges for pair in combinations(triple,2)):
                    bad.append(triple)
                    if len(bad)>8192:
                        raise ValueError("More than 8192 forbidden groups. No layout generated.")
    else:
        if fill:
            raise ValueError("Clique filling is only defined for edges.")
        bad=sorted({subset(group,n) for group in data["forbidden"]})
        if any(len(group)<2 for group in bad):
            raise ValueError("All single vertices must be legal.")
    if len(bad)>8192:
        raise ValueError("More than 8192 forbidden groups. No layout generated.")
    rules=[list(range(1,n+1))]+[[-v for v in group] for group in bad]
    board,chains=split_rules(n,rules)
    board["visible"]=n
    if "route" in data:
        words=[sum(1<<(i-1) for i in subset(face,n)) for face in data["route"]]
        board["route"]=route_with_aux(board,chains,words)
    return board


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("instance",nargs="?",type=Path)
    p.add_argument("--fill",action="store_true",help="For graph input allow all cliques, including triangles")
    p.add_argument("--mode",choices=("input","bank","layout","moves"),default="bank")
    args=p.parse_args()
    try:
        data=json.loads(args.instance.read_text(encoding="utf8")) if args.instance else EXAMPLE
        bank=compile_bank(data,fill=args.fill)
        if args.mode=="moves" and "route" not in bank:
            raise ValueError("Generating moves needs a supplied route.")
        result=(data if args.mode=="input" else bank if args.mode=="bank" else
                triangle.geometry(bank) if args.mode=="layout" else triangle.lift(bank))
        print(json.dumps(result,indent=2))
    except (TypeError,KeyError,OSError,ValueError) as e:
        p.error(str(e))


if __name__=="__main__":
    main()
