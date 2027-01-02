import sys; from sat import theta,P,Q,R,S
def text(v,H):
    h=max(max(e) for e in H)+1; k=len(next(iter(H.values())))
    return f"{v} {h} {k}\n{len(H)}\n"+"\n".join(f"{a} {b} "+" ".join(map(str,r)) for (a,b),r in H.items())
if __name__=='__main__':
    v=int(sys.argv[1]); rows={'S':(S,P,Q,R),'P':(P,Q,R,S)}[sys.argv[2]]
    print(text(v,theta(rows,(1,2,2,2))[0]))
