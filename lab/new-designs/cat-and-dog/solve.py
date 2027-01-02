"""Measures the rule. The table of who may stand over whom comes from the drawn outlines, not from a list."""
import os,subprocess,sys
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H)
from sketch_it import OUT,P,B,G
from shapely import affinity
exe=os.path.join(H,"work","solve"); os.makedirs(H+"/work",exist_ok=True)
subprocess.run(["g++","-O2","-o",exe,H+"/solve.cpp"],check=True)
def table(f,block=True):
    t=""
    for u in "abcdABCD":
        for v in "abcdABCD":
            for d in range(-f+1,f): t+="1" if block and affinity.translate(OUT[u],d*P/f,B+G).intersection(OUT[v]).area>1 else "0"
    return t
def run(f,rungs,push,rnd,starts,block=True): 
    return subprocess.run([exe,str(f),rungs,str(push),str(rnd),table(f,block),*starts],capture_output=True,text=True,check=True).stdout
if __name__=="__main__":
    t=table(1)
    for i,u in enumerate("abcdABCD"): print(u,"over: blocked by","".join(v for j,v in enumerate("abcdABCD") if t[i*8+j]=="1") or "nobody")
    S=sys.argv[1:] or ["abCD./ABcd.","aBcD./AbCd.","aBCd./AbcD.","Abcd./aBCD."]
    R=os.environ.get("RG","10101")
    print("\nONE SLICE AT A TIME\n"+run(1,R,0,3,S[:1])+run(1,R,0,0,S))
    print("PUSHING A ROW COUNTS AS ONE\n"+run(1,R,1,1,S[:1])+run(1,R,1,0,S))
    print("SAME TRAY, ALL SLICES WITHOUT LEGS, HEADS AND TAILS\n"+run(1,R,0,0,S,False)+"pushes:\n"+run(1,R,1,0,S,False))
    print("FOUR PASSAGES, TWO PASSAGES\n"+run(1,"11011",0,0,S)+run(1,"10001",0,0,S))
    print("FIVE PASSAGES INSTEAD OF THREE\n"+run(1,"11111",0,0,S))
    print("SLICES MAY STOP HALF WAY BETWEEN PLACES\n"+run(2,R,0,0,S)+"pushes:\n"+run(2,R,1,0,S))
