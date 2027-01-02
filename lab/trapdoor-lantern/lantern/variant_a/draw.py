import json,os,math
import matplotlib;matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle as R,Circle,Polygon
D=os.path.dirname(os.path.abspath(__file__));L=json.load(open(D+"/best_layout.json"));K,S,H=L["K"],L["S"],L["H"]
WC,BC,NC,FR="#d9a441","#3b6ea5","#ffffff","#8a8f98"
fig,ax=plt.subplots(1,3,figsize=(17,8.2),gridspec_kw=dict(width_ratios=[1,1,1]))
a_=L["analysis"];wv=[0,0,0]
for m in a_["moves"]:
    if m[0]=="W":wv[int(m[1])-1]=int(m.split(">")[1])
def unroll(ax,w,drop,title):
    for i,l in enumerate(L["wl"]):
        y=(H-1-l)*8+1;ax.add_patch(R((-30,y),360,6) if False else R((-30,y),360,6,fc=WC,ec="k",lw=.8))
        for c in range(K):
            if L["wheels"][i]["notch"][c]:
                th=((c+w[i])%K)*60;ax.add_patch(R((th-8.1,y-.3),16.2,6.6,fc=NC,ec="k",lw=.8))
        ax.text(334,y+3,f"wheel {i+1}",va="center",fontsize=9)
    for j,b in enumerate(L["bars"]):
        x=b["at"]*60;top=72-.5+(S-1-drop)*8
        ax.add_patch(R((x-5,top-108),10,108,fc=BC,ec="k",lw=.8,alpha=.35))
        for o in b["teeth"]:ax.add_patch(R((x-7.3,(H-1-o-drop)*8+1),14.6,6,fc=BC,ec="k",lw=.9))
        ax.text(x,max(top,76)+2,f"bar {j+1}",ha="center",fontsize=9)
    xs=[-30]
    for b in L["bars"]:xs+=[b["at"]*60-6,b["at"]*60+6]
    xs+=[330]
    for k in range(0,len(xs),2):ax.add_patch(R((xs[k],72),xs[k+1]-xs[k],3,fc=FR,ec="k"));ax.add_patch(R((xs[k],-40),xs[k+1]-xs[k],40,fc=FR,ec="k",alpha=.6))
    ax.set_xlim(-34,372);ax.set_ylim(-44,104);ax.set_xticks(range(0,360,60));ax.set_xlabel("angle round the core, degrees (unrolled)");ax.set_ylabel("height above cavity floor, mm");ax.set_title(title,fontsize=11)
unroll(ax[0],[0,0,0],0,"Start: all three pegs up, cap cannot twist")
unroll(ax[1],wv,S-1,f"Win: all pegs flush at once, cap twists off\n(shortest {a_['hand']} hand moves, {a_['click']} clicks)")
a=ax[2];a.set_aspect("equal")
a.add_patch(Circle((0,0),46,fc="#eceef1",ec="k"));a.add_patch(Circle((0,0),32,fc=WC,ec="k"))
def rect(r0,r1,w,th,**k):
    t=math.radians(th);u=(math.cos(t),math.sin(t));v=(-u[1],u[0]);a.add_patch(Polygon([(r*u[0]+s*v[0],r*u[1]+s*v[1]) for r,s in((r0,-w/2),(r1,-w/2),(r1,w/2),(r0,w/2))],**k))
for c in range(K):
    if L["wheels"][1]["notch"][c]:rect(26.5,33,8.8,c*60+90,fc="#eceef1",ec="k")
for b in L["bars"]:
    th=b["at"]*60+90;rect(33,41,10,th,fc=BC,ec="k");L["wl"][1] in b["teeth"] and rect(27.2,33,8,th,fc=BC,ec="k",alpha=.55)
    for s in(-1,1):
        t=math.radians(th);cx,cy=-math.sin(t)*s*8,math.cos(t)*s*8
        u=(math.cos(t),math.sin(t));v=(-u[1],u[0]);a.add_patch(Polygon([(r*u[0]+(s*7.4+q)*v[0],r*u[1]+(s*7.4+q)*v[1]) for r,q in((33,-2),(43,-2),(43,2),(33,2))],fc=FR,ec="k"))
a.add_patch(Circle((0,0),8,fc="#fff3c4",ec="k"));a.set_xlim(-50,50);a.set_ylim(-52,54)
a.set_title("Plan through wheel 2 at the start, mm\nrim R32, notch 8.8 x 5.5, bar 10 x 8, posts beside each bar",fontsize=11);a.set_xlabel("three open windows: push the rim with a finger")
fig.tight_layout();fig.savefig(D+"/schematic.png",dpi=90)
