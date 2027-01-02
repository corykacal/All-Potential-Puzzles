from climb3 import *
def fine(D,dx=4,da=15,clr=.8):
    p,L,w,S,pl,B=D; n=len(p); sh=Ship(p,L,[w]*n,pl,S); b=Bottle(*B); k=-dx*round((S+max(L)+8)/dx)
    xs,A,wall,hit=tables(sh,b,dx,da,k,B[3]-S,clr=clr); U=[len(A)//2]*n
    fin=[k for k,x in enumerate(xs) if x>=6 and not wall[range(n),k,U].any()]
    if not fin: return None,None
    r=solve(wall,hit,0,U,(fin[0],fin[-1]),U); return r,label(r['route'],xs,A,"abcdef")
if __name__=="__main__":
    import sys
    for D in [([18,44,86,106],[56,50,52,56],5,124,[1,1,0,1],(24,11,60,192,8,[(120,22,42)])),([16,32,78],[46,32,46],6,92,[0,0,1],(20,13,50,168,20,[(96,22,28)])),([10,34,58,76],[52,32,24,52],6,92,[0,0,1,0],(20,13,56,184,20,[(108,10,20)]))]:
        r,l=fine(D); print(r and (r['shortest'],r['states']),l)
