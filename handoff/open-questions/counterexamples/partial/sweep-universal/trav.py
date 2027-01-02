def travel(w,ivs):
    """least travel 0->samples->0 over interval endpoints, dynamic program"""
    pts=sorted({0}|{x for iv in ivs for x in iv}); cost={0:0}
    for a in w:
        lo,hi=ivs[a]; cost={p:min(c+abs(p-q) for q,c in cost.items()) for p in pts if lo<=p<=hi}
    return min(c+p for p,c in cost.items())
