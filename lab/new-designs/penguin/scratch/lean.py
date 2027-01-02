import sys; sys.path.insert(0,".."); from body import *
import ast
for l in open("ranked.txt"):
    t=ast.literal_eval(l); s=read(t[-1]); x=explore(s,moves,goal); E=x["_edges"]; far=x["_far"]
    cur=s
    gl=[u for u in E if goal(u)]; gx=[weight(u)[1] for u in gl]; gy=[weight(u)[2] for u in gl]
    notg=[u for u in E if not goal(u)]; low=min(weight(u)[2] for u in notg)
    print(t[:6],len(gl),"goal lean max %.1f mm  y %.1f..%.1f | lowest other y %.1f"%(max(map(abs,gx)),min(gy),max(gy),low),t[-1],flush=True)
